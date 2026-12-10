import Lean
import AspergillusV2.Types.Values
import AspergillusV2.TypeDoctrine

/-!
  Pure, deterministic static analysis of test-suite `.olean` environments
  (`AspergillusV2.TestDoctrine`), enforcing `INV-TEST-01..07` and Lean `INV-LIFT-01`:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`,
    zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, ...) in any `structure` or
    `inductive` field, parameter, or index.
  - Zero `!`, `getD`, `headD`, `getLastD`, `panic*`, or arbitrary hardcoded fuel constants:
    every graph walk terminates structurally on visited-set cardinality over `constMap`.
  - Compatible with `Lean.importModules ... (loadExts := false)`: never reads extension
    `getState`; uses `env.constants`, `env.header`, and `.olean` module entries only.
-/

namespace AspergillusV2.TestDoctrine

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.TypeDoctrine

/-! ### Closed Domain Types (Zero Raw Primitives) -/

/-- Closed classification of test-suite doctrine violations (`INV-TEST-01..07`, `INV-LIFT-01`). -/
inductive TestFindingKind where
  | testBypassesHarness
  | pureLogicInRuntimeTest
  | duplicateViolationWitness
  | subsumedByKernelProof
  | untestedBoundaryConstructor
  deriving Repr, BEq, DecidableEq

namespace TestFindingKind

/-- Stable machine-readable identifier for each `TestFindingKind`. -/
def code : TestFindingKind → String
  | .testBypassesHarness         => "testBypassesHarness"
  | .pureLogicInRuntimeTest      => "pureLogicInRuntimeTest"
  | .duplicateViolationWitness   => "duplicateViolationWitness"
  | .subsumedByKernelProof       => "subsumedByKernelProof"
  | .untestedBoundaryConstructor => "untestedBoundaryConstructor"

/-- Exhaustive list of all `TestFindingKind` constructors. -/
def all : List TestFindingKind :=
  [ .testBypassesHarness,
    .pureLogicInRuntimeTest,
    .duplicateViolationWitness,
    .subsumedByKernelProof,
    .untestedBoundaryConstructor ]

theorem mem_all (k : TestFindingKind) : k ∈ all := by
  cases k <;> simp [all]

theorem all_nodup : all.Nodup := by decide

theorem code_injective (a b : TestFindingKind) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

end TestFindingKind

/-- One structured finding emitted by `AspergillusV2.TestDoctrine` (zero raw primitives). -/
structure TestFinding where
  kind     : TestFindingKind
  declName : NonEmptyText
  subject  : NonEmptyText
  detail   : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Map a `TestFinding` into `TypeDoctrine.ViolationKind` using caller-supplied
    `TypeDoctrine.ViolationTag` values (decoupled from `TypeDoctrine.lean`). -/
def TestFinding.toViolationWithTags
    (bypassTag pureRuntimeTag dupWitnessTag subsumedTag boundaryTag : TypeDoctrine.ViolationTag)
    (f : TestFinding) : TypeDoctrine.ViolationKind :=
  let tag :=
    match f.kind with
    | .testBypassesHarness         => bypassTag
    | .pureLogicInRuntimeTest      => pureRuntimeTag
    | .duplicateViolationWitness   => dupWitnessTag
    | .subsumedByKernelProof       => subsumedTag
    | .untestedBoundaryConstructor => boundaryTag
  { tag := tag, target := f.declName, detail := f.detail }

/-- Reflexive total preorder on `TestFinding` for deterministic sorting by
    `(declName, kind, subject, detail)`. -/
def findingLe (a b : TestFinding) : Bool :=
  a.declName.raw < b.declName.raw ||
  (a.declName.raw == b.declName.raw &&
    (a.kind.code < b.kind.code ||
      (a.kind.code == b.kind.code &&
        (a.subject.raw < b.subject.raw ||
          (a.subject.raw == b.subject.raw && a.detail.raw ≤ b.detail.raw)))))

/-- Sort findings deterministically by `(declName, kind, subject, detail)`. -/
def sortFindings (xs : List TestFinding) : List TestFinding :=
  xs.mergeSort findingLe

/-! ### Internal Environment, Naming, and Structural-Walk Helpers -/

private def toNonEmpty (fallback s : String) (h : fallback ≠ "" := by decide) : NonEmptyText :=
  match NonEmptyText.parse s with
  | .ok ne   => ne
  | .error _ => NonEmptyText.ofLiteral fallback h

private def mkFinding (kind : TestFindingKind) (declName subject detail : String) : TestFinding :=
  { kind     := kind
    declName := toNonEmpty "<decl>" declName
    subject  := toNonEmpty "<subject>" subject
    detail   := toNonEmpty "<detail>" detail }

private def envConstMap (env : Environment) : Std.HashMap Name ConstantInfo :=
  if env.constants.map₂.isEmpty then env.constants.map₁
  else env.constants.map₂.foldl (fun m n c => m.insert n c) env.constants.map₁

private def toModuleSet (mods : List NonEmptyText) : Std.HashSet String :=
  mods.foldl (fun s m => s.insert m.raw) {}

private def isInModSet (env : Environment) (mods : Std.HashSet String) (nm : Name) : Bool :=
  match TypeDoctrine.moduleNameOf env nm with
  | some mn => mods.contains mn.toString
  | none    => false

private def isInSysroot (env : Environment) (sysrootModules : Std.HashSet Name) (nm : Name) : Bool :=
  match TypeDoctrine.moduleNameOf env nm with
  | some mn => sysrootModules.contains mn
  | none    => false

private def userDeclName (nm : Name) : Name :=
  match privateToUserName? nm with
  | some u => u
  | none   => nm

private def lastNameComponent : Name → String
  | .str _ s => s
  | _        => ""

private def isNumberedAuxSuffix (pre s : String) : Bool :=
  let rest := s.toList.drop pre.length
  s.startsWith pre && !rest.isEmpty && rest.all fun c => c.isDigit || c == '_'

private def auxExactComponents : List String :=
  [ "eq_def", "injEq", "inj", "sizeOf_spec", "congr_simp", "induct", "fun_cases",
    "below", "ibelow", "brecOn", "binductionOn", "rec", "recOn", "casesOn",
    "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx", "ctorElim",
    "ctorElimType", "mutual", "unary", "redArg", "boxed" ]

private def isAuxComponent (c : String) : Bool :=
  c.startsWith "_" || c.endsWith "ctorIdx" ||
  isNumberedAuxSuffix "eq_" c || isNumberedAuxSuffix "proof_" c ||
  isNumberedAuxSuffix "match_" c || isNumberedAuxSuffix "sizeOf_" c ||
  isNumberedAuxSuffix "brecOn_" c || isNumberedAuxSuffix "below_" c ||
  isNumberedAuxSuffix "binductionOn_" c || isNumberedAuxSuffix "ibelow_" c ||
  auxExactComponents.contains c

private def hasAuxComponent : Name → Bool
  | .anonymous => false
  | .num _ _   => true
  | .str p s   => isAuxComponent s || hasAuxComponent p

private def isMatchAuxDecl (env : Environment) (nm : Name) : Bool :=
  match env.getModuleIdxFor? nm with
  | some modIdx =>
    (Lean.Meta.Match.Extension.extension.getModuleEntries env modIdx).any (·.name == nm)
  | none => false

private def isSafeRecAux (env : Environment) (nm : Name) : Bool :=
  match nm with
  | .str parent "_unsafe_rec" =>
    match env.find? parent with
    | some (.defnInfo pdv) => pdv.safety == .safe
    | _ => false
  | _ => false

/-- True iff `nm` is a compiler-, equation-compiler-, matcher-, projection-, or recursor-generated
    auxiliary declaration (preserving user-written `private def`/`private theorem` declarations). -/
def isInternalTestDecl (env : Environment) (nm : Name) : Bool :=
  let u := userDeclName nm
  u.hasMacroScopes ||
  hasAuxComponent u ||
  env.isProjectionFn nm ||
  isMatchAuxDecl env nm ||
  Lean.isAuxRecursor env nm ||
  isSafeRecAux env nm

private def collectMatchAuxSet (env : Environment) (modSet : Std.HashSet String) : Std.HashSet Name :=
  env.header.moduleNames.toList.zipIdx.foldl (init := {}) fun s (mn, idx) =>
    if modSet.contains mn.toString then
      (Lean.Meta.Match.Extension.extension.getModuleEntries env idx).foldl (init := s) fun s2 e =>
        s2.insert e.name
    else s

private def collectInstanceSet (env : Environment) (modSet : Std.HashSet String) : Std.HashSet Name :=
  env.header.moduleNames.toList.zipIdx.foldl (init := {}) fun s (mn, idx) =>
    if modSet.contains mn.toString then
      (Lean.Meta.instanceExtension.ext.getModuleEntries env idx).foldl (init := s) fun s2 se =>
        let e := match se with | .global x => x | .scoped _ x => x
        match e.globalName? with
        | some nm => s2.insert nm
        | none    => s2
    else s

private def isInternalFast (env : Environment) (matchAuxSet : Std.HashSet Name) (nm : Name) : Bool :=
  let u := userDeclName nm
  u.hasMacroScopes ||
  hasAuxComponent u ||
  env.isProjectionFn nm ||
  matchAuxSet.contains nm ||
  Lean.isAuxRecursor env nm ||
  isSafeRecAux env nm

private def isInstanceFast (instSet : Std.HashSet Name) (nm : Name) : Bool :=
  (lastNameComponent (userDeclName nm)).startsWith "inst" || instSet.contains nm

/-- Fold strictly over constants declared by modules in `modSet` (excluding `excludeSet` and
    `sysrootModules`), reading `env.header.moduleData` directly in `O(|target decls|)`. -/
private def foldModuleConstants {β : Type} (env : Environment)
    (modSet : Std.HashSet String)
    (excludeSet : Std.HashSet String := {})
    (sysrootModules : Std.HashSet Name := {})
    (init : β) (f : β → Name → ConstantInfo → β) : β :=
  (env.header.moduleNames.zip env.header.moduleData).foldl (init := init) fun acc (mn, md) =>
    if modSet.contains mn.toString && !excludeSet.contains mn.toString && !sysrootModules.contains mn then
      (md.constNames.zip md.constants).foldl (init := acc) fun a (nm, ci) => f a nm ci
    else acc

private def usedConstList (ci : ConstantInfo) : List Name :=
  ci.getUsedConstantsAsSet.foldl (init := []) fun acc c => c :: acc

/-- Value expression of `dv` together with the values of its compiler-generated safe auxiliary
    helpers (`nm._unary`, `nm._f`, `nm.match_1`, ...). -/
private def definitionBodies (env : Environment) (matchAuxSet : Std.HashSet Name)
    (nm : Name) (dv : DefinitionVal) : List Expr :=
  dv.value :: (dv.value.getUsedConstants.toList.filterMap fun c =>
    if c.getPrefix == nm && isInternalFast env matchAuxSet c then
      match env.find? c with
      | some (.defnInfo hv) => if hv.safety == .safe then some hv.value else none
      | _ => none
    else none)

private def peelMData : Expr → Expr
  | .mdata _ inner => peelMData inner
  | e              => e

private def returnTypeOf : Expr → Expr
  | .mdata _ inner    => returnTypeOf inner
  | .forallE _ _ b _  => returnTypeOf b
  | e                 => e

private def hasForallBinder : Expr → Bool
  | .mdata _ inner  => hasForallBinder inner
  | .forallE ..     => true
  | _               => false

private def collectParamDomains : Expr → List Expr
  | .mdata _ inner    => collectParamDomains inner
  | .forallE _ d b _  => d :: collectParamDomains b
  | _                 => []

/-! ### Well-Founded Visited-Cardinality Termination (Zero `partial`, Zero Fuel) -/

/-- Expanding a fresh constant `cur ∈ m` not yet in duplicate-free `visited ⊆ m` strictly reduces
    the remaining unvisited constant cardinality `m.size - visited.length`. -/
theorem visitedCardMeasure_lt (m : Std.HashMap Name ConstantInfo) (visited : List Name) (cur : Name)
    (hnd : visited.Nodup) (hsub : ∀ n ∈ visited, n ∈ m) (hmem : cur ∈ m) (hnot : cur ∉ visited) :
    m.size - (cur :: visited).length < m.size - visited.length := by
  have nodupSubLen : ∀ (xs ys : List Name), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
    intro xs
    induction xs with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x rest ih =>
      intro ys hnd' hsub'
      have hx : x ∈ ys := hsub' x List.mem_cons_self
      have hrest := List.nodup_cons.mp hnd'
      have hsubRest : ∀ z ∈ rest, z ∈ ys.erase x := fun z hz =>
        (List.mem_erase_of_ne (fun heq => hrest.1 (by subst heq; exact hz))).mpr
          (hsub' z (List.mem_cons_of_mem _ hz))
      have hle := ih (ys.erase x) hrest.2 hsubRest
      have herase : (ys.erase x).length + 1 = ys.length := by
        rw [List.length_erase_of_mem hx]
        have hpos : 0 < ys.length := List.length_pos_of_mem hx
        omega
      simp only [List.length_cons]
      omega
  have hnd' : (cur :: visited).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hsubKeys : ∀ n ∈ cur :: visited, n ∈ m.keys := fun n hn =>
    Std.HashMap.mem_keys.mpr (match List.mem_cons.mp hn with
      | .inl heq => heq ▸ hmem
      | .inr htl => hsub n htl)
  have hle : (cur :: visited).length ≤ m.size := by
    have h1 := nodupSubLen (cur :: visited) m.keys hnd' hsubKeys
    rwa [Std.HashMap.length_keys] at h1
  simp only [List.length_cons] at hle ⊢
  omega

/-- Visit-once transitive callee traversal over `constMap`, expanding a constant `cur` iff
    `shouldExpand cur ci` holds (and recording every reached constant in the returned `HashSet`).
    Terminates structurally on `(constMap.size - visited.length, worklist.length)` with zero
    `partial` and zero arbitrary fuel. -/
private def collectTransitiveCalleesGo
    (constMap : Std.HashMap Name ConstantInfo)
    (shouldExpand : Name → ConstantInfo → Bool)
    (visited : List Name) (hnd : visited.Nodup) (hsub : ∀ n ∈ visited, n ∈ constMap)
    (seen : Std.HashSet Name) (hsync : ∀ n ∈ visited, n ∈ seen)
    (worklist : List Name) : Std.HashSet Name :=
  match worklist with
  | [] => seen
  | cur :: rest =>
    if hseen : cur ∈ seen then
      collectTransitiveCalleesGo constMap shouldExpand visited hnd hsub seen hsync rest
    else
      have hnotVisited : cur ∉ visited := fun hv => hseen (hsync cur hv)
      let seen' := seen.insert cur
      have hsyncBase : ∀ n ∈ visited, n ∈ seen' := fun n hn =>
        Std.HashSet.mem_insert.mpr (.inr (hsync n hn))
      match hfind : constMap[cur]? with
      | none =>
        collectTransitiveCalleesGo constMap shouldExpand visited hnd hsub seen' hsyncBase rest
      | some ci =>
        have hmem : cur ∈ constMap := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
        have hnd' : (cur :: visited).Nodup := List.nodup_cons.mpr ⟨hnotVisited, hnd⟩
        have hsub' : ∀ n ∈ cur :: visited, n ∈ constMap := fun n hn =>
          match List.mem_cons.mp hn with
          | .inl heq => heq ▸ hmem
          | .inr htl => hsub n htl
        have hsync' : ∀ n ∈ cur :: visited, n ∈ seen' := fun n hn =>
          match List.mem_cons.mp hn with
          | .inl heq => Std.HashSet.mem_insert.mpr (.inl (by rw [heq]; exact beq_self_eq_true cur))
          | .inr htl => hsyncBase n htl
        let next := if shouldExpand cur ci then usedConstList ci else []
        collectTransitiveCalleesGo constMap shouldExpand (cur :: visited) hnd' hsub' seen' hsync' (next ++ rest)
termination_by (constMap.size - visited.length, worklist.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (visitedCardMeasure_lt constMap visited _ hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ (Nat.lt_succ_self _)

/-- Compute all constants reachable from `seeds` in `constMap` (including `seeds` themselves),
    expanding only constants satisfying `shouldExpand`. -/
private def collectTransitiveCallees
    (constMap : Std.HashMap Name ConstantInfo)
    (shouldExpand : Name → ConstantInfo → Bool)
    (seeds : List Name) : Std.HashSet Name :=
  collectTransitiveCalleesGo constMap shouldExpand [] List.nodup_nil (fun _ h => nomatch h)
    {} (fun _ h => nomatch h) seeds

/-! ### IO Return-Type & Type-Alias Resolution Helpers -/

private def isDirectIOMonadConst (nm : Name) : Bool :=
  nm == ``IO || nm == ``BaseIO || nm == ``EIO || nm == ``EST

/-- Unfold type aliases at the head of `e` (terminating on `constMap.size - unfolded.length`). -/
private def unfoldTypeHeadGo (constMap : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ constMap) (e : Expr) : Expr :=
  let e' := peelMData e
  match e'.getAppFn with
  | .const nm lvls =>
    match hfind : constMap[nm]? with
    | some (.defnInfo dv) =>
      if hnot : nm ∉ unfolded then
        have hmem : nm ∈ constMap := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
        have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
        have hsub' : ∀ n ∈ nm :: unfolded, n ∈ constMap := fun n hn =>
          match List.mem_cons.mp hn with
          | .inl heq => heq ▸ hmem
          | .inr htl => hsub n htl
        let body := dv.value.instantiateLevelParams dv.levelParams lvls
        let reduced := e'.getAppArgs.foldl (init := body) fun fn arg =>
          match peelMData fn with
          | .lam _ _ b _ => b.instantiate1 arg
          | other        => .app other arg
        unfoldTypeHeadGo constMap (nm :: unfolded) hnd' hsub' reduced
      else e'
    | _ => e'
  | _ => e'
termination_by constMap.size - unfolded.length
decreasing_by
  simp_wf
  exact visitedCardMeasure_lt constMap unfolded nm hnd hsub ‹_› ‹_›

private def unfoldTypeHead (constMap : Std.HashMap Name ConstantInfo) (e : Expr) : Expr :=
  unfoldTypeHeadGo constMap [] List.nodup_nil (fun _ h => nomatch h) e

/-- Computable structural AST size of `Expr` (used for computable well-founded recursion,
    avoiding noncomputable `Expr._sizeOf_inst`). -/
private def exprSize : Expr → Nat
  | .app f a         => 1 + exprSize f + exprSize a
  | .lam _ d b _     => 1 + exprSize d + exprSize b
  | .forallE _ d b _ => 1 + exprSize d + exprSize b
  | .letE _ t v b _  => 1 + exprSize t + exprSize v + exprSize b
  | .mdata _ b       => 1 + exprSize b
  | .proj _ _ b      => 1 + exprSize b
  | _                => 1

/-- Determine whether `e` (after stripping outer `forallE` binders and unfolding type aliases)
    returns `IO _`, `BaseIO _`, `EIO _ _`, `EST _ _ _`, or `ExceptT _ M _` where `M` itself is
    one of those IO monads. Terminates structurally on `(constMap.size - unfolded.length, exprSize e)`. -/
private def isRuntimeIOTestTypeGo (constMap : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ constMap) (e : Expr) : Bool :=
  let ret := peelMData (returnTypeOf e)
  match ret.getAppFn with
  | .const nm lvls =>
    if isDirectIOMonadConst nm then true
    else if nm == ``ExceptT then
      match ret.getAppArgs.toList with
      | [_, mExpr, _] =>
        if _hlt : exprSize mExpr < exprSize e then
          isRuntimeIOTestTypeGo constMap unfolded hnd hsub mExpr
        else
          let u := unfoldTypeHead constMap mExpr
          match u.getAppFn with
          | .const mn _ => isDirectIOMonadConst mn
          | _           => false
      | [_, mExpr] =>
        if _hlt : exprSize mExpr < exprSize e then
          isRuntimeIOTestTypeGo constMap unfolded hnd hsub mExpr
        else
          let u := unfoldTypeHead constMap mExpr
          match u.getAppFn with
          | .const mn _ => isDirectIOMonadConst mn
          | _           => false
      | _ => false
    else
      match hfind : constMap[nm]? with
      | some (.defnInfo dv) =>
        if hnot : nm ∉ unfolded then
          have hmem : nm ∈ constMap := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
          have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
          have hsub' : ∀ n ∈ nm :: unfolded, n ∈ constMap := fun n hn =>
            match List.mem_cons.mp hn with
            | .inl heq => heq ▸ hmem
            | .inr htl => hsub n htl
          let body := dv.value.instantiateLevelParams dv.levelParams lvls
          let reduced := ret.getAppArgs.foldl (init := body) fun fn arg =>
            match peelMData fn with
            | .lam _ _ b _ => b.instantiate1 arg
            | other        => .app other arg
          isRuntimeIOTestTypeGo constMap (nm :: unfolded) hnd' hsub' reduced
        else false
      | _ => false
  | _ => false
termination_by (constMap.size - unfolded.length, exprSize e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (visitedCardMeasure_lt constMap unfolded nm hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ ‹_›

private def isRuntimeIOTestType (constMap : Std.HashMap Name ConstantInfo) (e : Expr) : Bool :=
  isRuntimeIOTestTypeGo constMap [] List.nodup_nil (fun _ h => nomatch h) e

/-- True iff any parameter domain of `ty` is itself an IO-returning callback/action (so the
    declaration is a higher-order IO runner/combinator rather than a pure-logic assertion). -/
private def hasIOParam (constMap : Std.HashMap Name ConstantInfo) (ty : Expr) : Bool :=
  (collectParamDomains ty).any (isRuntimeIOTestType constMap)

/-! ### Detector 1: `checkTestHarnessConfinement` (`testBypassesHarness`) -/

/-- Direct subprocess-spawning primitives forbidden in test modules outside `harnessModules`. -/
def isDirectSubprocessConst (nm : Name) : Bool :=
  let s := nm.toString
  s == "IO.Process.output" ||
  s == "IO.Process.spawn" ||
  s == "IO.Process.run" ||
  s.startsWith "IO.Process.Child."

/-- True iff `ty` is a pure (non-IO) capability-bundle constructor returning a type declared inside
    `harnessSet` (e.g., `mkHarnessOps : AspergillusV2Shell.TestHarness.HarnessOps`), allowing a
    test driver to wire `IO.Process.*` into an `IO.Process`-free shared test harness exactly once
    at the capability-injection boundary while still refusing every direct subprocess call from
    runtime test actions. -/
private def isHarnessCapabilityAdapter (env : Environment)
    (constMap : Std.HashMap Name ConstantInfo)
    (harnessSet : Std.HashSet String) (ty : Expr) : Bool :=
  if harnessSet.isEmpty || isRuntimeIOTestType constMap ty then false
  else
    match (unfoldTypeHead constMap (returnTypeOf ty)).getAppFn with
    | .const tyName _ => isInModSet env harnessSet tyName
    | _               => false

/-- Enforce test harness confinement (`INV-TEST-03`): every non-internal `defnInfo` in
    `testModules` outside `harnessModules` must route subprocess execution through `harnessModules`
    rather than calling `IO.Process.output`, `IO.Process.spawn`, `IO.Process.run`, or
    `IO.Process.Child.*` directly (except a pure capability-bundle adapter returning a type
    declared in `harnessModules`). -/
def checkTestHarnessConfinement
    (env : Environment)
    (sysrootModules : Std.HashSet Name)
    (testModules : List NonEmptyText)
    (harnessModules : List NonEmptyText) : List TestFinding :=
  match testModules with
  | [] => []
  | _ :: _ =>
    let constMap := envConstMap env
    let testSet := toModuleSet testModules
    let harnessSet := toModuleSet harnessModules
    let matchAuxSet := collectMatchAuxSet env testSet
    let step (acc : List TestFinding) (nm : Name) (ci : ConstantInfo) : List TestFinding :=
      if isInternalFast env matchAuxSet nm then acc
      else
        match ci with
        | .defnInfo dv =>
          if isHarnessCapabilityAdapter env constMap harnessSet dv.type then acc
          else
            let directUsed : NameSet :=
              (definitionBodies env matchAuxSet nm dv).foldl (init := dv.type.getUsedConstantsAsSet) fun s body =>
                body.getUsedConstantsAsSet.foldl (fun s2 c => s2.insert c) s
            let hits : List Name :=
              directUsed.foldl (init := []) fun hs c =>
                if isDirectSubprocessConst c then c :: hs else hs
            let sortedHits := (hits.map (·.toString)).mergeSort (· ≤ ·) |>.eraseDups
            let uName := (userDeclName nm).toString
            let findings := sortedHits.map fun prim =>
              mkFinding .testBypassesHarness uName prim
                s!"test declaration '{uName}' directly calls '{prim}' outside harnessModules"
            findings ++ acc
        | _ => acc
    sortFindings (foldModuleConstants env testSet harnessSet sysrootModules [] step)

/-! ### Detector 2: `checkPureLogicInRuntimeTest` (`pureLogicInRuntimeTest`) -/

/-- True iff `nm` represents a real runtime boundary (shell/exe target, harness module, subprocess,
    filesystem, environment variable, path, or `.olean` `importModules` boundary). -/
def isRuntimeBoundaryConst (env : Environment)
    (shellAndExeSet harnessSet : Std.HashSet String) (nm : Name) : Bool :=
  isInModSet env shellAndExeSet nm ||
  isInModSet env harnessSet nm ||
  let s := nm.toString
  s == "IO.Process" || s.startsWith "IO.Process." ||
  s == "IO.FS" || s.startsWith "IO.FS." ||
  s == "IO.getEnv" ||
  s == "System.FilePath" || s.startsWith "System.FilePath." ||
  s == "Lean.importModules"

/-- Enforce `INV-TEST-01`: detect pure-logic assertions disguised as runtime `IO`/`BaseIO`/`EIO`/
    `ExceptT _ IO` tests. A non-internal `defnInfo` in `testModules` (outside `harnessModules`)
    returning an IO monad that transitively reaches at least one constant in `pureModules` while
    reaching zero constants in `shellAndExeModules`, `harnessModules`, `IO.Process.*`, `IO.FS.*`,
    `IO.getEnv`, `System.FilePath`, or `Lean.importModules` is flagged as `pureLogicInRuntimeTest`. -/
def checkPureLogicInRuntimeTest
    (env : Environment)
    (sysrootModules : Std.HashSet Name)
    (testModules : List NonEmptyText)
    (pureModules : List NonEmptyText)
    (shellAndExeModules : List NonEmptyText)
    (harnessModules : List NonEmptyText) : List TestFinding :=
  match testModules with
  | [] => []
  | _ :: _ =>
    let constMap := envConstMap env
    let testSet := toModuleSet testModules
    let pureSet := toModuleSet pureModules
    let shellAndExeSet := toModuleSet shellAndExeModules
    let harnessSet := toModuleSet harnessModules
    let matchAuxSet := collectMatchAuxSet env testSet
    let shouldExpand (cur : Name) (ci : ConstantInfo) : Bool :=
      match ci with
      | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => false
      | _ =>
        isInModSet env testSet cur &&
        !isInModSet env harnessSet cur &&
        !isInModSet env pureSet cur &&
        !isInModSet env shellAndExeSet cur &&
        !isInSysroot env sysrootModules cur
    let step (acc : List TestFinding) (nm : Name) (ci : ConstantInfo) : List TestFinding :=
      if isInternalFast env matchAuxSet nm then acc
      else
        match ci with
        | .defnInfo dv =>
          if !isRuntimeIOTestType constMap dv.type || hasIOParam constMap dv.type then acc
          else
            let reached := collectTransitiveCallees constMap shouldExpand [nm]
            let (pureHits, touchesBoundary) :=
              reached.fold (init := (([] : List String), false)) fun (ps, bnd) c =>
                let ps' := if isInModSet env pureSet c then c.toString :: ps else ps
                let bnd' := bnd || isRuntimeBoundaryConst env shellAndExeSet harnessSet c
                (ps', bnd')
            if touchesBoundary then acc
            else
              match (pureHits.mergeSort (· ≤ ·)) with
              | [] => acc
              | firstPure :: _ =>
                let uName := (userDeclName nm).toString
                mkFinding .pureLogicInRuntimeTest uName firstPure
                  s!"runtime IO test '{uName}' reaches pure constant '{firstPure}' with zero shell, harness, process, filesystem, env, path, or importModules boundary" :: acc
        | _ => acc
    sortFindings (foldModuleConstants env testSet harnessSet sysrootModules [] step)

/-! ### Detector 3: `checkDuplicateViolationWitnesses` (`duplicateViolationWitness`) -/

private def extractStringLiterals : Expr → List String
  | .lit (.strVal s) => [s]
  | .app f a         => extractStringLiterals f ++ extractStringLiterals a
  | .lam _ d b _     => extractStringLiterals d ++ extractStringLiterals b
  | .forallE _ d b _ => extractStringLiterals d ++ extractStringLiterals b
  | .letE _ t v b _  => extractStringLiterals t ++ extractStringLiterals v ++ extractStringLiterals b
  | .mdata _ b       => extractStringLiterals b
  | .proj _ _ b      => extractStringLiterals b
  | _                => []

/-- All known `ViolationTag` code names, combining the compiled `ViolationTag.all` with any
    constructors present on `AspergillusV2.TypeDoctrine.ViolationTag` in `env`. -/
private def knownViolationTagCodes (env : Environment) : Std.HashSet String :=
  let base : Std.HashSet String :=
    TypeDoctrine.ViolationTag.all.foldl (fun s t => s.insert t.code) {}
  match env.find? ``TypeDoctrine.ViolationTag with
  | some (.inductInfo iv) =>
    iv.ctors.foldl (fun s ctor => s.insert (lastNameComponent ctor)) base
  | _ => base

private def isViolationTagCtor (knownTags : Std.HashSet String) (nm : Name) : Bool :=
  nm.getPrefix == ``TypeDoctrine.ViolationTag && knownTags.contains (lastNameComponent nm)

private def isSubprocessOrHarnessConst (env : Environment)
    (harnessSet : Std.HashSet String) (nm : Name) : Bool :=
  isInModSet env harnessSet nm ||
  let s := nm.toString
  s == "IO.Process" || s.startsWith "IO.Process."

/-- Direct `ViolationTag` witnesses (constructor references or exact `ViolationTag.code` string
    literals) appearing in `dv` and its compiler-generated auxiliary helpers. -/
private def directWitnessTagsOf (env : Environment) (matchAuxSet : Std.HashSet Name)
    (knownTags : Std.HashSet String) (nm : Name) (dv : DefinitionVal) : List String :=
  let bodies := definitionBodies env matchAuxSet nm dv
  let ctorTags :=
    bodies.foldl (init := ({} : Std.HashSet String)) fun s body =>
      body.getUsedConstantsAsSet.foldl (init := s) fun s2 c =>
        if isViolationTagCtor knownTags c then s2.insert (lastNameComponent c) else s2
  let litTags :=
    bodies.foldl (init := ctorTags) fun s body =>
      (extractStringLiterals body).foldl (init := s) fun s2 lit =>
        if knownTags.contains lit then s2.insert lit else s2
  (litTags.fold (init := []) fun acc t => t :: acc).mergeSort (· ≤ ·)

private def hasViolationTagParam (constMap : Std.HashMap Name ConstantInfo) (ty : Expr) : Bool :=
  (collectParamDomains ty).any fun dom =>
    (unfoldTypeHead constMap dom).getAppFn.isConstOf ``TypeDoctrine.ViolationTag

private def matchesCanonicalDecl (target : TypeDoctrine.OptionalModuleName) (nm : Name) : Bool :=
  match target with
  | .none => false
  | .some canon =>
    let u := userDeclName nm
    u.toString == canon.raw || lastNameComponent u == canon.raw

/-- Enforce single-authority `ViolationTag` witness discipline: inspects subprocess-spawning
    declarations in `testModules` (transitively reaching `harnessModules` or `IO.Process.*`)
    outside `canonicalCounterexampleDecl` and its helper chain, and flags any `ViolationTag`
    constructor reference or `ViolationTag.code` string literal that is already covered by
    `canonicalCounterexampleDecl` or asserted by more than one distinct subprocess test function. -/
def checkDuplicateViolationWitnesses
    (env : Environment)
    (testModules : List NonEmptyText)
    (harnessModules : List NonEmptyText := [])
    (canonicalCounterexampleDecl : TypeDoctrine.OptionalModuleName := .none) :
    List TestFinding :=
  match testModules with
  | [] => []
  | _ :: _ =>
    let constMap := envConstMap env
    let testSet := toModuleSet testModules
    let harnessSet := toModuleSet harnessModules
    let matchAuxSet := collectMatchAuxSet env testSet
    let knownTags := knownViolationTagCodes env
    let shouldExpandTest (cur : Name) (ci : ConstantInfo) : Bool :=
      match ci with
      | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => false
      | _ => isInModSet env testSet cur && !isInModSet env harnessSet cur
    let testDecls : List (Name × DefinitionVal) :=
      foldModuleConstants env testSet harnessSet {} [] fun acc nm ci =>
        if isInternalFast env matchAuxSet nm then acc
        else
          match ci with
          | .defnInfo dv => (nm, dv) :: acc
          | _            => acc
    let canonDecls := testDecls.filter fun (nm, _) => matchesCanonicalDecl canonicalCounterexampleDecl nm
    let canonSeeds := canonDecls.map (·.1)
    let canonChain : Std.HashSet Name :=
      if canonSeeds.isEmpty then {}
      else collectTransitiveCallees constMap shouldExpandTest canonSeeds
    let canonCoversAll : Bool :=
      canonDecls.any fun (_, dv) => hasViolationTagParam constMap dv.type
    let canonCoveredTags : Std.HashSet String :=
      if canonCoversAll then knownTags
      else
        testDecls.foldl (init := {}) fun s (nm, dv) =>
          if canonChain.contains nm then
            (directWitnessTagsOf env matchAuxSet knownTags nm dv).foldl (fun s2 t => s2.insert t) s
          else s
    let spawnsSubprocess (nm : Name) : Bool :=
      let reached := collectTransitiveCallees constMap shouldExpandTest [nm]
      reached.fold (init := false) fun hit c =>
        hit || isSubprocessOrHarnessConst env harnessSet c
    let subprocessSet : Std.HashSet Name :=
      testDecls.foldl (init := {}) fun s (nm, _) =>
        if !canonChain.contains nm && spawnsSubprocess nm then s.insert nm else s
    let shouldExpandPureTestHelper (root : Name) (cur : Name) (ci : ConstantInfo) : Bool :=
      match ci with
      | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => false
      | _ =>
        isInModSet env testSet cur &&
        !isInModSet env harnessSet cur &&
        !canonChain.contains cur &&
        (cur == root || !subprocessSet.contains cur)
    let witnessedPerDecl : List (Name × List String) :=
      testDecls.filterMap fun (nm, dv) =>
        if !subprocessSet.contains nm then none
        else
          let helperClosure := collectTransitiveCallees constMap (shouldExpandPureTestHelper nm) [nm]
          let tagSet : Std.HashSet String :=
            helperClosure.fold (init := ({} : Std.HashSet String)) fun s c =>
              if c == nm then
                (directWitnessTagsOf env matchAuxSet knownTags nm dv).foldl (fun s2 t => s2.insert t) s
              else if isInModSet env testSet c && !isInModSet env harnessSet c &&
                      !canonChain.contains c && !subprocessSet.contains c && !isInternalFast env matchAuxSet c then
                match constMap[c]? with
                | some (.defnInfo hdv) =>
                  (directWitnessTagsOf env matchAuxSet knownTags c hdv).foldl (fun s2 t => s2.insert t) s
                | _ => s
              else s
          let tags := (tagSet.fold (init := []) fun acc t => t :: acc).mergeSort (· ≤ ·)
          if tags.isEmpty then none else some (nm, tags)
    let tagCounts : Std.HashMap String Nat :=
      witnessedPerDecl.foldl (init := {}) fun m (_, tags) =>
        tags.foldl (init := m) fun m2 t =>
          let prev := match m2[t]? with | some n => n | none => 0
          m2.insert t (prev + 1)
    let findings : List TestFinding :=
      witnessedPerDecl.flatMap fun (nm, tags) =>
        let uName := (userDeclName nm).toString
        tags.filterMap fun t =>
          if canonCoveredTags.contains t then
            some (mkFinding .duplicateViolationWitness uName t
              s!"subprocess test '{uName}' witnesses ViolationTag '{t}' already covered by canonical counterexample table")
          else
            let cnt := match tagCounts[t]? with | some n => n | none => 0
            if cnt > 1 then
              some (mkFinding .duplicateViolationWitness uName t
                s!"subprocess test '{uName}' witnesses ViolationTag '{t}' duplicated across {cnt} separate subprocess test functions")
            else none
    sortFindings findings

/-! ### Detector 4: `checkSubsumedByKernelProof` (`subsumedByKernelProof` — Lean `INV-LIFT-01`) -/

private def propHeadConsts : List Name :=
  [ ``Eq, ``Ne, ``Not, ``And, ``Or, ``Iff, ``Exists, ``True, ``False,
    ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Membership.mem ]

/-- True iff `e` denotes a proposition (`Prop`) type rather than a data/type quantifier domain.
    Terminates structurally on `constMap.size - unfolded.length`. -/
private def isPropDomainGo (constMap : Std.HashMap Name ConstantInfo) (unfolded : List Name)
    (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ constMap) (e : Expr) : Bool :=
  let ret := peelMData (returnTypeOf e)
  match ret with
  | .sort _ => false
  | _ =>
    match ret.getAppFn with
    | .const nm lvls =>
      if propHeadConsts.contains nm then true
      else
        match hfind : constMap[nm]? with
        | some (.defnInfo dv) =>
          match peelMData (returnTypeOf dv.type) with
          | .sort .zero => true
          | _ =>
            if hnot : nm ∉ unfolded then
              have hmem : nm ∈ constMap := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
              have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
              have hsub' : ∀ n ∈ nm :: unfolded, n ∈ constMap := fun n hn =>
                match List.mem_cons.mp hn with
                | .inl heq => heq ▸ hmem
                | .inr htl => hsub n htl
              let body := dv.value.instantiateLevelParams dv.levelParams lvls
              let reduced := ret.getAppArgs.foldl (init := body) fun fn arg =>
                match peelMData fn with
                | .lam _ _ b _ => b.instantiate1 arg
                | other        => .app other arg
              isPropDomainGo constMap (nm :: unfolded) hnd' hsub' reduced
            else false
        | some ci =>
          match peelMData (returnTypeOf ci.type) with
          | .sort .zero => true
          | _           => false
        | none => false
    | _ => false
termination_by constMap.size - unfolded.length
decreasing_by
  simp_wf
  exact visitedCardMeasure_lt constMap unfolded nm hnd hsub ‹_› ‹_›

private def isPropDomain (constMap : Std.HashMap Name ConstantInfo) (e : Expr) : Bool :=
  isPropDomainGo constMap [] List.nodup_nil (fun _ h => nomatch h) e

/-- True iff `ty` has at least one leading `forallE` binder whose domain is NOT a `Prop`. -/
private def hasNonPropForallBinder (constMap : Std.HashMap Name ConstantInfo) : Expr → Bool
  | .mdata _ inner   => hasNonPropForallBinder constMap inner
  | .forallE _ d b _ => !isPropDomain constMap d || hasNonPropForallBinder constMap b
  | _                => false

private def stripForalls : Expr → Expr
  | .mdata _ inner   => stripForalls inner
  | .forallE _ _ b _ => stripForalls b
  | e                => e

private def isBoolOrExceptUnitType (constMap : Std.HashMap Name ConstantInfo) (ty : Expr) : Bool :=
  let u := unfoldTypeHead constMap ty
  match u.getAppFn, u.getAppArgs.toList with
  | .const nm _, args =>
    if nm == ``Bool then true
    else if nm == ``Except then
      match args with
      | [_, r] => (unfoldTypeHead constMap r).getAppFn.isConstOf ``Unit
      | _      => false
    else false
  | _, _ => false

private def isIOOrBoundaryConst (nm : Name) : Bool :=
  isDirectIOMonadConst nm ||
  let s := nm.toString
  s == "IO" || s.startsWith "IO." ||
  s == "BaseIO" || s.startsWith "BaseIO." ||
  s == "EIO" || s.startsWith "EIO." ||
  s == "EST" || s.startsWith "EST." ||
  s == "System.FilePath" || s.startsWith "System.FilePath." ||
  s == "Lean.importModules"

/-- Structural extraction of applied head function/predicate constants from a proposition or
    boolean test expression (peeling `Eq`, `Ne`, `Not`, `And`, `Or`, `Iff`, `BEq.beq`, `bne`,
    `decide`, order comparisons, and `ite`/`dite`/`cond` conditions). Pure structural recursion. -/
private def extractTestedHeads : Expr → List Name
  | .mdata _ inner => extractTestedHeads inner
  | .app (.const nm _) a =>
    if nm == ``Not || nm == ``Bool.not then extractTestedHeads a
    else [nm]
  | .app (.app (.const nm _) a) b =>
    if nm == ``And || nm == ``Or || nm == ``Iff || nm == ``Bool.and || nm == ``Bool.or then
      extractTestedHeads a ++ extractTestedHeads b
    else if nm == ``Decidable.decide then
      extractTestedHeads a
    else [nm]
  | .app (.app (.app (.const nm _) _) a) b =>
    if nm == ``Eq || nm == ``Ne then
      extractTestedHeads a ++ extractTestedHeads b
    else [nm]
  | .app (.app (.app (.app (.const nm _) _) c) a) b =>
    if nm == ``BEq.beq || nm == ``bne ||
       nm == ``LE.le || nm == ``LT.lt || nm == ``GE.ge || nm == ``GT.gt then
      extractTestedHeads a ++ extractTestedHeads b
    else if nm == ``cond then
      extractTestedHeads c
    else [nm]
  | .app (.app (.app (.app (.app (.const nm _) _) c) _) _) _ =>
    if nm == ``ite || nm == ``dite then extractTestedHeads c
    else [nm]
  | e@(.app _ _) =>
    match e.getAppFn with
    | .const nm _ => [nm]
    | _           => []
  | _ => []

/-- True iff `f` is a non-internal, non-instance local pure function or predicate (taking at least
    one argument and not returning an IO monad) defined in `allLocalSet`. -/
private def isCharacterizableLocalPureFn (env : Environment)
    (constMap : Std.HashMap Name ConstantInfo) (allLocalSet : Std.HashSet String)
    (matchAuxSet instSet : Std.HashSet Name) (f : Name) : Bool :=
  isInModSet env allLocalSet f &&
  !isInternalFast env matchAuxSet f &&
  !isInstanceFast instSet f &&
  match constMap[f]? with
  | some (.defnInfo fv) => hasForallBinder fv.type && !isRuntimeIOTestType constMap fv.type
  | _                   => false

/-- Enforce Lean `INV-LIFT-01`: detect pure ground test declarations in `testModules` (0 universal
    binders, zero I/O boundary) testing a local pure function/predicate `f` that is already
    universally characterized by a kernel `thmInfo` in `allLocalModules`. -/
def checkSubsumedByKernelProof
    (env : Environment)
    (testModules : List NonEmptyText)
    (allLocalModules : List NonEmptyText) : List TestFinding :=
  match testModules with
  | [] => []
  | _ :: _ =>
    let constMap := envConstMap env
    let testSet := toModuleSet testModules
    let allLocalSet := toModuleSet allLocalModules
    let scopeSet : Std.HashSet String := allLocalSet.fold (fun s m => s.insert m) testSet
    let matchAuxSet := collectMatchAuxSet env scopeSet
    let instSet := collectInstanceSet env scopeSet
    -- 1. Collect all universally quantified kernel theorems in `allLocalModules`, mapping each
    --    characterized local pure function/predicate `f` to its canonical theorem name.
    let characterized : Std.HashMap Name Name :=
      foldModuleConstants env allLocalSet {} {} {} fun acc nm ci =>
        if isInternalFast env matchAuxSet nm || isInstanceFast instSet nm then
          acc
        else
          match ci with
          | .thmInfo tv =>
            if !hasNonPropForallBinder constMap tv.type then acc
            else
              let concl := stripForalls tv.type
              let heads := (extractTestedHeads concl).filter
                (isCharacterizableLocalPureFn env constMap allLocalSet matchAuxSet instSet)
              heads.foldl (init := acc) fun m f =>
                let thmUser := userDeclName nm
                match m[f]? with
                | none => m.insert f thmUser
                | some prev =>
                  if thmUser.toString < prev.toString then m.insert f thmUser else m
          | _ => acc
    if characterized.isEmpty then []
    else
      let shouldExpandTest (cur : Name) (ci : ConstantInfo) : Bool :=
        match ci with
        | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => false
        | _ => isInModSet env testSet cur
      let hasNoIOBoundary (nm : Name) (ci : ConstantInfo) : Bool :=
        let directIO :=
          ci.getUsedConstantsAsSet.foldl (init := false) fun hit c => hit || isIOOrBoundaryConst c
        if directIO then false
        else
          let reached := collectTransitiveCallees constMap shouldExpandTest [nm]
          !reached.fold (init := false) fun hit c => hit || isIOOrBoundaryConst c
      -- 2. Scan pure ground (0-binder) test declarations in `testModules`.
      let step (acc : List TestFinding) (nm : Name) (ci : ConstantInfo) : List TestFinding :=
        if isInternalFast env matchAuxSet nm || isInstanceFast instSet nm then
          acc
        else if hasForallBinder ci.type then
          acc
        else
          let testedHeads : List Name :=
            match ci with
            | .thmInfo tv =>
              if hasNoIOBoundary nm ci then extractTestedHeads tv.type else []
            | .defnInfo dv =>
              if isRuntimeIOTestType constMap dv.type || !hasNoIOBoundary nm ci then []
              else if isPropDomain constMap dv.type then extractTestedHeads dv.type
              else if isBoolOrExceptUnitType constMap dv.type then
                (definitionBodies env matchAuxSet nm dv).flatMap extractTestedHeads
              else []
            | _ => []
          let matched : List (Name × Name) :=
            testedHeads.filterMap fun f =>
              match characterized[f]? with
              | some thmNm => some (f, thmNm)
              | none       => none
          let dedupMatched : List (String × String) :=
            (matched.map fun (f, thmNm) => ((userDeclName f).toString, thmNm.toString))
              |>.mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))
              |>.eraseDups
          let uName := (userDeclName nm).toString
          let findings := dedupMatched.map fun (fnStr, thmStr) =>
            mkFinding .subsumedByKernelProof uName fnStr
              s!"ground test '{uName}' tests '{fnStr}', which is already universally proved by kernel theorem '{thmStr}' (INV-LIFT-01)"
          findings ++ acc
      sortFindings (foldModuleConstants env testSet {} {} [] step)

/-! ### Detector 5: `checkBoundaryExhaustiveness` (`untestedBoundaryConstructor`) -/

private def isPrivateDecl (nm : Name) : Bool :=
  (privateToUserName? nm).isSome

private def hasInstancePrefix (instSet : Std.HashSet Name) : Name → Bool
  | .anonymous    => false
  | nm@(.str p _) => instSet.contains nm || hasInstancePrefix instSet p
  | nm@(.num p _) => instSet.contains nm || hasInstancePrefix instSet p

private def boundaryStandardTypeclassHeads : List Name :=
  [ ``Repr, ``ToString, ``BEq, ``DecidableEq, ``Decidable, ``Inhabited, ``Hashable,
    ``Ord, ``LT, ``LE, ``Append, ``EmptyCollection, ``LawfulBEq ]

private def hasStandardTypeclassReturnHead (constMap : Std.HashMap Name ConstantInfo) (ty : Expr) : Bool :=
  match (unfoldTypeHead constMap (returnTypeOf ty)).getAppFn with
  | .const nm _ => boundaryStandardTypeclassHeads.contains nm
  | _           => false

private def isTypeLevelInductive (iv : InductiveVal) : Bool :=
  match peelMData (returnTypeOf iv.type) with
  | .sort .zero => false
  | .sort _     => true
  | _           => false

private def hasAtLeastTwoCtors (iv : InductiveVal) : Bool :=
  match iv.ctors with
  | _ :: _ :: _ => true
  | _           => false

private def matchesExplicitBoundaryEnum (explicitEnums : List NonEmptyText) (nm : Name) : Bool :=
  let u := userDeclName nm
  let fullStr := u.toString
  let lastStr := lastNameComponent u
  explicitEnums.any fun e =>
    fullStr == e.raw || lastStr == e.raw || fullStr.endsWith ("." ++ e.raw)

/-- Enforce scoped boundary exhaustiveness: every local `Type`-level `inductive` type `T` (defined
    in `allLocalModules`, with `≥ 2` constructors) that is either explicitly listed in
    `explicitBoundaryEnums` or appears directly as a parameter type head of a non-private,
    non-instance `defnInfo` in `boundarySourceModules` (authorized `ExternalTool` modules and
    declared `emitterLibs`) must have every constructor `ctor ∈ indVal.ctors` transitively
    referenced by `testModules`. -/
def checkBoundaryExhaustiveness
    (env : Environment)
    (testModules : List NonEmptyText)
    (allLocalModules : List NonEmptyText)
    (boundarySourceModules : List NonEmptyText)
    (explicitBoundaryEnums : List NonEmptyText := []) : List TestFinding :=
  match testModules with
  | [] => []
  | _ :: _ =>
    match boundarySourceModules, explicitBoundaryEnums with
    | [], [] => []
    | _, _ =>
      let constMap := envConstMap env
      let testSet := toModuleSet testModules
      let allLocalSet := toModuleSet allLocalModules
      let boundarySourceSet := toModuleSet boundarySourceModules
      let scopeSet : Std.HashSet String :=
        boundarySourceSet.fold (fun s m => s.insert m)
          (allLocalSet.fold (fun s m => s.insert m) testSet)
      let matchAuxSet := collectMatchAuxSet env scopeSet
      let instSet := collectInstanceSet env scopeSet
      -- 1. Collect all local `Type`-level inductives in `allLocalModules` with `≥ 2` constructors.
      let localInds : Std.HashMap Name InductiveVal :=
        foldModuleConstants env allLocalSet {} {} {} fun acc nm ci =>
          if isInternalFast env matchAuxSet nm then acc
          else
            match ci with
            | .inductInfo iv =>
              if isTypeLevelInductive iv && hasAtLeastTwoCtors iv then
                acc.insert nm iv
              else acc
            | _ => acc
      if localInds.isEmpty then []
      else
        -- 2a. Explicit boundary enums listed in `explicitBoundaryEnums`.
        let explicitMatched : Std.HashSet Name :=
          if explicitBoundaryEnums.isEmpty then {}
          else
            localInds.fold (init := {}) fun acc indNm _ =>
              if matchesExplicitBoundaryEnum explicitBoundaryEnums indNm then
                acc.insert indNm
              else acc
        -- 2b. Structural boundary enums appearing directly as parameter type heads of
        --     non-private, non-instance, non-internal `defnInfo` in `boundarySourceModules`.
        let boundaryInds : Std.HashSet Name :=
          foldModuleConstants env boundarySourceSet {} {} explicitMatched fun acc nm ci =>
            if isPrivateDecl nm || isInternalFast env matchAuxSet nm || hasInstancePrefix instSet nm then
              acc
            else
              match ci with
              | .defnInfo dv =>
                if hasStandardTypeclassReturnHead constMap dv.type then acc
                else
                  (collectParamDomains dv.type).foldl (init := acc) fun s dom =>
                    match (unfoldTypeHead constMap dom).getAppFn with
                    | .const tyName _ =>
                      if localInds.contains tyName then s.insert tyName else s
                    | _ => s
              | _ => acc
        if boundaryInds.isEmpty then []
        else
          -- 3. Collect all constants transitively referenced by all non-internal declarations
          --    in `testModules` (single fast pass over `testModules` + their local test callees).
          let testSeeds : List Name :=
            foldModuleConstants env testSet {} {} [] fun acc nm ci =>
              if isInternalFast env matchAuxSet nm then acc
              else
                match ci with
                | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => acc
                | _ => nm :: acc
          let shouldExpandTest (cur : Name) (ci : ConstantInfo) : Bool :=
            match ci with
            | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => false
            | _ => isInModSet env testSet cur
          let testRefs : Std.HashSet Name :=
            collectTransitiveCallees constMap shouldExpandTest testSeeds
          -- 4. Emit `untestedBoundaryConstructor` for every constructor not referenced in `testRefs`.
          let findings : List TestFinding :=
            boundaryInds.fold (init := []) fun acc indNm =>
              match localInds[indNm]? with
              | none => acc
              | some iv =>
                let indStr := (userDeclName indNm).toString
                iv.ctors.foldl (init := acc) fun acc2 ctor =>
                  if testRefs.contains ctor then acc2
                  else
                    let ctorStr := (userDeclName ctor).toString
                    mkFinding .untestedBoundaryConstructor indStr ctorStr
                      s!"boundary inductive '{indStr}' constructor '{ctorStr}' is never referenced in testModules" :: acc2
          sortFindings findings

/-! ### Combined Deterministic Entrypoint -/

/-- Run all five test-doctrine detectors (`INV-TEST-01..07`, Lean `INV-LIFT-01`, and scoped
    boundary exhaustiveness) over `testModules` in `env` and return findings sorted
    deterministically by `(declName, kind, subject, detail)`. -/
def checkTestDoctrine
    (env : Environment)
    (sysrootModules : Std.HashSet Name)
    (testModules : List NonEmptyText)
    (pureModules : List NonEmptyText)
    (shellAndExeModules : List NonEmptyText)
    (harnessModules : List NonEmptyText)
    (allLocalModules : List NonEmptyText)
    (canonicalCounterexampleDecl : TypeDoctrine.OptionalModuleName := .none)
    (boundarySourceModules : List NonEmptyText := [])
    (explicitBoundaryEnums : List NonEmptyText := []) :
    List TestFinding :=
  match testModules with
  | [] => []
  | _ :: _ =>
    let f1 := checkTestHarnessConfinement env sysrootModules testModules harnessModules
    let f2 := checkPureLogicInRuntimeTest env sysrootModules testModules pureModules shellAndExeModules harnessModules
    let f3 := checkDuplicateViolationWitnesses env testModules harnessModules canonicalCounterexampleDecl
    let f4 := checkSubsumedByKernelProof env testModules allLocalModules
    let f5 := checkBoundaryExhaustiveness env testModules allLocalModules boundarySourceModules explicitBoundaryEnums
    sortFindings (f1 ++ f2 ++ f3 ++ f4 ++ f5)

/-! ### Kernel-Checked Theorems (Standard Axioms Only) -/

@[simp] theorem toViolationWithTags_testBypassesHarness
    (b p d s e : TypeDoctrine.ViolationTag) (declName subject detail : NonEmptyText) :
    (TestFinding.toViolationWithTags b p d s e ⟨.testBypassesHarness, declName, subject, detail⟩).tag = b :=
  rfl

@[simp] theorem toViolationWithTags_pureLogicInRuntimeTest
    (b p d s e : TypeDoctrine.ViolationTag) (declName subject detail : NonEmptyText) :
    (TestFinding.toViolationWithTags b p d s e ⟨.pureLogicInRuntimeTest, declName, subject, detail⟩).tag = p :=
  rfl

@[simp] theorem toViolationWithTags_duplicateViolationWitness
    (b p d s e : TypeDoctrine.ViolationTag) (declName subject detail : NonEmptyText) :
    (TestFinding.toViolationWithTags b p d s e ⟨.duplicateViolationWitness, declName, subject, detail⟩).tag = d :=
  rfl

@[simp] theorem toViolationWithTags_subsumedByKernelProof
    (b p d s e : TypeDoctrine.ViolationTag) (declName subject detail : NonEmptyText) :
    (TestFinding.toViolationWithTags b p d s e ⟨.subsumedByKernelProof, declName, subject, detail⟩).tag = s :=
  rfl

@[simp] theorem toViolationWithTags_untestedBoundaryConstructor
    (b p d s e : TypeDoctrine.ViolationTag) (declName subject detail : NonEmptyText) :
    (TestFinding.toViolationWithTags b p d s e ⟨.untestedBoundaryConstructor, declName, subject, detail⟩).tag = e :=
  rfl

@[simp] theorem toViolationWithTags_target
    (b p d s e : TypeDoctrine.ViolationTag) (f : TestFinding) :
    (f.toViolationWithTags b p d s e).target = f.declName :=
  rfl

@[simp] theorem toViolationWithTags_detail
    (b p d s e : TypeDoctrine.ViolationTag) (f : TestFinding) :
    (f.toViolationWithTags b p d s e).detail = f.detail :=
  rfl

/-- Soundness of tag projection: every `TestFinding` maps exclusively to one of the five supplied
    `TypeDoctrine.ViolationTag`s. -/
theorem toViolationWithTags_tag_mem
    (b p d s e : TypeDoctrine.ViolationTag) (f : TestFinding) :
    (f.toViolationWithTags b p d s e).tag ∈ [b, p, d, s, e] := by
  cases f with
  | mk kind declName subject detail =>
    cases kind <;> simp [TestFinding.toViolationWithTags]

@[simp] theorem sortFindings_nil : sortFindings [] = [] := by
  simp [sortFindings]

theorem sortFindings_perm (xs : List TestFinding) : (sortFindings xs).Perm xs :=
  List.mergeSort_perm xs findingLe

@[simp] theorem mem_sortFindings (f : TestFinding) (xs : List TestFinding) :
    f ∈ sortFindings xs ↔ f ∈ xs :=
  List.mem_mergeSort

@[simp] theorem length_sortFindings (xs : List TestFinding) :
    (sortFindings xs).length = xs.length :=
  List.length_mergeSort xs

@[simp] theorem checkTestHarnessConfinement_nil
    (env : Environment) (sysrootModules : Std.HashSet Name) (harnessModules : List NonEmptyText) :
    checkTestHarnessConfinement env sysrootModules [] harnessModules = [] :=
  rfl

@[simp] theorem checkPureLogicInRuntimeTest_nil
    (env : Environment) (sysrootModules : Std.HashSet Name)
    (pureModules shellAndExeModules harnessModules : List NonEmptyText) :
    checkPureLogicInRuntimeTest env sysrootModules [] pureModules shellAndExeModules harnessModules = [] :=
  rfl

@[simp] theorem checkDuplicateViolationWitnesses_nil
    (env : Environment) (harnessModules : List NonEmptyText)
    (canonicalCounterexampleDecl : TypeDoctrine.OptionalModuleName) :
    checkDuplicateViolationWitnesses env [] harnessModules canonicalCounterexampleDecl = [] :=
  rfl

@[simp] theorem checkSubsumedByKernelProof_nil
    (env : Environment) (allLocalModules : List NonEmptyText) :
    checkSubsumedByKernelProof env [] allLocalModules = [] :=
  rfl

@[simp] theorem checkBoundaryExhaustiveness_nil
    (env : Environment)
    (allLocalModules boundarySourceModules explicitBoundaryEnums : List NonEmptyText) :
    checkBoundaryExhaustiveness env [] allLocalModules boundarySourceModules explicitBoundaryEnums = [] :=
  rfl

@[simp] theorem checkBoundaryExhaustiveness_nil_boundaries
    (env : Environment) (m : NonEmptyText) (ms allLocalModules : List NonEmptyText) :
    checkBoundaryExhaustiveness env (m :: ms) allLocalModules [] [] = [] :=
  rfl

@[simp] theorem checkTestDoctrine_nil
    (env : Environment) (sysrootModules : Std.HashSet Name)
    (pureModules shellAndExeModules harnessModules allLocalModules : List NonEmptyText)
    (canonicalCounterexampleDecl : TypeDoctrine.OptionalModuleName)
    (boundarySourceModules explicitBoundaryEnums : List NonEmptyText) :
    checkTestDoctrine env sysrootModules [] pureModules shellAndExeModules harnessModules
      allLocalModules canonicalCounterexampleDecl boundarySourceModules explicitBoundaryEnums = [] :=
  rfl

/-- Completeness and soundness of the combined entrypoint: when `testModules` is non-empty,
    a finding `f` is emitted by `checkTestDoctrine` if and only if at least one of the five
    detectors emits `f`. -/
theorem mem_checkTestDoctrine_cons
    (env : Environment) (sysrootModules : Std.HashSet Name)
    (m : NonEmptyText) (ms pureModules shellAndExeModules harnessModules allLocalModules : List NonEmptyText)
    (canonicalCounterexampleDecl : TypeDoctrine.OptionalModuleName)
    (boundarySourceModules explicitBoundaryEnums : List NonEmptyText) (f : TestFinding) :
    f ∈ checkTestDoctrine env sysrootModules (m :: ms) pureModules shellAndExeModules harnessModules
      allLocalModules canonicalCounterexampleDecl boundarySourceModules explicitBoundaryEnums ↔
      f ∈ checkTestHarnessConfinement env sysrootModules (m :: ms) harnessModules ∨
      f ∈ checkPureLogicInRuntimeTest env sysrootModules (m :: ms) pureModules shellAndExeModules harnessModules ∨
      f ∈ checkDuplicateViolationWitnesses env (m :: ms) harnessModules canonicalCounterexampleDecl ∨
      f ∈ checkSubsumedByKernelProof env (m :: ms) allLocalModules ∨
      f ∈ checkBoundaryExhaustiveness env (m :: ms) allLocalModules boundarySourceModules explicitBoundaryEnums := by
  simp [checkTestDoctrine, List.mem_append]

/-- Exact finding-count conservation: `checkTestDoctrine` neither drops nor duplicates findings
    produced by the five detectors. -/
theorem length_checkTestDoctrine_cons
    (env : Environment) (sysrootModules : Std.HashSet Name)
    (m : NonEmptyText) (ms pureModules shellAndExeModules harnessModules allLocalModules : List NonEmptyText)
    (canonicalCounterexampleDecl : TypeDoctrine.OptionalModuleName)
    (boundarySourceModules explicitBoundaryEnums : List NonEmptyText) :
    (checkTestDoctrine env sysrootModules (m :: ms) pureModules shellAndExeModules harnessModules
      allLocalModules canonicalCounterexampleDecl boundarySourceModules explicitBoundaryEnums).length =
      (checkTestHarnessConfinement env sysrootModules (m :: ms) harnessModules).length +
      (checkPureLogicInRuntimeTest env sysrootModules (m :: ms) pureModules shellAndExeModules harnessModules).length +
      (checkDuplicateViolationWitnesses env (m :: ms) harnessModules canonicalCounterexampleDecl).length +
      (checkSubsumedByKernelProof env (m :: ms) allLocalModules).length +
      (checkBoundaryExhaustiveness env (m :: ms) allLocalModules boundarySourceModules explicitBoundaryEnums).length := by
  simp [checkTestDoctrine, List.length_append, Nat.add_assoc]

end AspergillusV2.TestDoctrine
