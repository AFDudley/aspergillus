import Lean
import AspergillusV2.Types.Values
import AspergillusV2.KernelEnv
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
open AspergillusV2.KernelEnv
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

private def mkFinding (kind : TestFindingKind) (declName subject detail : String) : TestFinding :=
  { kind     := kind
    declName := NonEmptyText.ofOr "<decl>" declName
    subject  := NonEmptyText.ofOr "<subject>" subject
    detail   := NonEmptyText.ofOr "<detail>" detail }

private def toModuleSet (mods : List NonEmptyText) : Std.HashSet String :=
  mods.foldl (fun s m => s.insert m.raw) {}

private def isInSysroot (env : Environment) (sysrootModules : Std.HashSet Name) (nm : Name) : Bool :=
  match moduleNameOf env nm with
  | some mn => sysrootModules.contains mn
  | none    => false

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

/-- True iff `nm` is a compiler-, equation-compiler-, matcher-, projection-, or recursor-generated
    auxiliary declaration (preserving user-written `private def`/`private theorem` declarations). -/
def isInternalTestDecl (env : Environment) (nm : Name) : Bool :=
  let u := userName nm
  u.hasMacroScopes ||
  hasAuxComponent u ||
  env.isProjectionFn nm ||
  isMatchAuxDecl env nm ||
  Lean.isAuxRecursor env nm ||
  isCompilerSafeRecAux env nm

private def isInternalFast (env : Environment) (matchAuxSet : Std.HashSet Name) (nm : Name) : Bool :=
  let u := userName nm
  u.hasMacroScopes ||
  hasAuxComponent u ||
  env.isProjectionFn nm ||
  matchAuxSet.contains nm ||
  Lean.isAuxRecursor env nm ||
  isCompilerSafeRecAux env nm

private def isInstanceFast (instSet : Std.HashSet Name) (nm : Name) : Bool :=
  (lastNameComponent (userName nm)).startsWith "inst" || instSet.contains nm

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

/-- Compute all constants reachable from `seeds` in `constMap` (including `seeds` themselves),
    expanding only constants satisfying `shouldExpand`. -/
private def collectTransitiveCallees
    (constMap : Std.HashMap Name ConstantInfo)
    (shouldExpand : Name → ConstantInfo → Bool)
    (seeds : List Name) : Std.HashSet Name :=
  collectReachable constMap (fun cur ci => if shouldExpand cur ci then usedConstants ci else []) seeds

/-! ### IO Return-Type & Type-Alias Resolution Helpers -/

private def isDirectIOMonadConst (nm : Name) : Bool :=
  nm == ``IO || nm == ``BaseIO || nm == ``EIO || nm == ``EST

/-- Determine whether `e` (after stripping outer `forallE` binders and unfolding type aliases)
    returns `IO _`, `BaseIO _`, `EIO _ _`, `EST _ _ _`, or `ExceptT _ M _` where `M` itself is
    one of those IO monads. -/
private def isRuntimeIOTestType (constMap : Std.HashMap Name ConstantInfo) (e : Expr) : Bool :=
  unfoldTypeAliasHead constMap (fun x => peelMData (returnTypeOf x))
    (fun ret =>
      match ret.getAppFn with
      | .const nm _ =>
        if isDirectIOMonadConst nm then .stop true
        else if nm == ``ExceptT then
          match ret.getAppArgs.toList with
          | [_, mExpr, _] | [_, mExpr] => .descend mExpr
          | _ => .stop false
        else .unfold
      | _ => .stop false)
    (fun _ => false) e
    (onDescendStuck := fun mExpr =>
      match (unfoldTypeHead constMap mExpr).getAppFn with
      | .const mn _ => isDirectIOMonadConst mn
      | _           => false)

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
    | .const tyName _ => isInModuleSet env harnessSet tyName
    | _               => false

/-- Enforce test harness confinement (`INV-TEST-03`): every non-internal `defnInfo` in
    `testModules` outside `harnessModules` must route subprocess execution through `harnessModules`
    rather than calling `IO.Process.output`, `IO.Process.spawn`, `IO.Process.run`, or
    `IO.Process.Child.*` directly (except a pure capability-bundle adapter returning a type
    declared in `harnessModules`).
    Enforces: INV-TEST-03 -/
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
            let uName := (userName nm).toString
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
  isInModuleSet env shellAndExeSet nm ||
  isInModuleSet env harnessSet nm ||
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
    `IO.getEnv`, `System.FilePath`, or `Lean.importModules` is flagged as `pureLogicInRuntimeTest`.
    Enforces: INV-TEST-01 -/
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
        isInModuleSet env testSet cur &&
        !isInModuleSet env harnessSet cur &&
        !isInModuleSet env pureSet cur &&
        !isInModuleSet env shellAndExeSet cur &&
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
                let ps' := if isInModuleSet env pureSet c then c.toString :: ps else ps
                let bnd' := bnd || isRuntimeBoundaryConst env shellAndExeSet harnessSet c
                (ps', bnd')
            if touchesBoundary then acc
            else
              match (pureHits.mergeSort (· ≤ ·)) with
              | [] => acc
              | firstPure :: _ =>
                let uName := (userName nm).toString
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
  isInModuleSet env harnessSet nm ||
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
    let u := userName nm
    u.toString == canon.raw || lastNameComponent u == canon.raw

/-- Enforce single-authority `ViolationTag` witness discipline: inspects subprocess-spawning
    declarations in `testModules` (transitively reaching `harnessModules` or `IO.Process.*`)
    outside `canonicalCounterexampleDecl` and its helper chain, and flags any `ViolationTag`
    constructor reference or `ViolationTag.code` string literal that is already covered by
    `canonicalCounterexampleDecl` or asserted by more than one distinct subprocess test function.
    Enforces: INV-LOGIC-04 -/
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
      | _ => isInModuleSet env testSet cur && !isInModuleSet env harnessSet cur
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
        isInModuleSet env testSet cur &&
        !isInModuleSet env harnessSet cur &&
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
              else if isInModuleSet env testSet c && !isInModuleSet env harnessSet c &&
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
        let uName := (userName nm).toString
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

/-- True iff `e` denotes a proposition (`Prop`) type rather than a data/type quantifier domain. -/
private def isPropDomain (constMap : Std.HashMap Name ConstantInfo) (e : Expr) : Bool :=
  unfoldTypeAliasHead constMap (fun x => peelMData (returnTypeOf x))
    (fun ret =>
      match ret with
      | .sort _ => .stop false
      | _ =>
        match ret.getAppFn with
        | .const nm _ =>
          if propHeadConsts.contains nm then .stop true
          else
            match constMap[nm]? with
            | some (.defnInfo dv) =>
              match peelMData (returnTypeOf dv.type) with
              | .sort .zero => .stop true
              | _           => .unfold
            | some ci =>
              match peelMData (returnTypeOf ci.type) with
              | .sort .zero => .stop true
              | _           => .stop false
            | none => .stop false
        | _ => .stop false)
    (fun _ => false) e

/-- True iff `ty` has at least one leading `forallE` binder whose domain is NOT a `Prop`. -/
private def hasNonPropForallBinder (constMap : Std.HashMap Name ConstantInfo) : Expr → Bool
  | .mdata _ inner   => hasNonPropForallBinder constMap inner
  | .forallE _ d b _ => !isPropDomain constMap d || hasNonPropForallBinder constMap b
  | _                => false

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
  isInModuleSet env allLocalSet f &&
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
              let concl := returnTypeOf tv.type
              let heads := (extractTestedHeads concl).filter
                (isCharacterizableLocalPureFn env constMap allLocalSet matchAuxSet instSet)
              heads.foldl (init := acc) fun m f =>
                let thmUser := userName nm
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
        | _ => isInModuleSet env testSet cur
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
            (matched.map fun (f, thmNm) => ((userName f).toString, thmNm.toString))
              |>.mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))
              |>.eraseDups
          let uName := (userName nm).toString
          let findings := dedupMatched.map fun (fnStr, thmStr) =>
            mkFinding .subsumedByKernelProof uName fnStr
              s!"ground test '{uName}' tests '{fnStr}', which is already universally proved by kernel theorem '{thmStr}' (INV-LIFT-01)"
          findings ++ acc
      sortFindings (foldModuleConstants env testSet {} {} [] step)

/-! ### Detector 5: `checkBoundaryExhaustiveness` (`untestedBoundaryConstructor`) -/

private def isPrivateDecl (nm : Name) : Bool :=
  (privateToUserName? nm).isSome

private def hasStandardTypeclassReturnHead (constMap : Std.HashMap Name ConstantInfo) (ty : Expr) : Bool :=
  match (unfoldTypeHead constMap (returnTypeOf ty)).getAppFn with
  | .const nm _ => nm == ``Decidable || standardTypeclassHeads.contains nm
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
  let u := userName nm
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
            if isPrivateDecl nm || isInternalFast env matchAuxSet nm || hasNamePrefixIn instSet nm then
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
            | _ => isInModuleSet env testSet cur
          let testRefs : Std.HashSet Name :=
            collectTransitiveCallees constMap shouldExpandTest testSeeds
          -- 4. Emit `untestedBoundaryConstructor` for every constructor not referenced in `testRefs`.
          let findings : List TestFinding :=
            boundaryInds.fold (init := []) fun acc indNm =>
              match localInds[indNm]? with
              | none => acc
              | some iv =>
                let indStr := (userName indNm).toString
                iv.ctors.foldl (init := acc) fun acc2 ctor =>
                  if testRefs.contains ctor then acc2
                  else
                    let ctorStr := (userName ctor).toString
                    mkFinding .untestedBoundaryConstructor indStr ctorStr
                      s!"boundary inductive '{indStr}' constructor '{ctorStr}' is never referenced in testModules" :: acc2
          sortFindings findings

/-! ### Combined Deterministic Entrypoint -/

/-- Run all five test-doctrine detectors (`INV-TEST-01..07`, Lean `INV-LIFT-01`, and scoped
    boundary exhaustiveness) over `testModules` in `env` and return findings sorted
    deterministically by `(declName, kind, subject, detail)`.
    Enforces: INV-TEST-02 -/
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

section
variable (b p d s e : TypeDoctrine.ViolationTag) (declName subject detail : NonEmptyText) (f : TestFinding)

@[simp] theorem toViolationWithTags_testBypassesHarness :
    (TestFinding.toViolationWithTags b p d s e ⟨.testBypassesHarness, declName, subject, detail⟩).tag = b :=
  rfl

@[simp] theorem toViolationWithTags_pureLogicInRuntimeTest :
    (TestFinding.toViolationWithTags b p d s e ⟨.pureLogicInRuntimeTest, declName, subject, detail⟩).tag = p :=
  rfl

@[simp] theorem toViolationWithTags_duplicateViolationWitness :
    (TestFinding.toViolationWithTags b p d s e ⟨.duplicateViolationWitness, declName, subject, detail⟩).tag = d :=
  rfl

@[simp] theorem toViolationWithTags_subsumedByKernelProof :
    (TestFinding.toViolationWithTags b p d s e ⟨.subsumedByKernelProof, declName, subject, detail⟩).tag = s :=
  rfl

@[simp] theorem toViolationWithTags_untestedBoundaryConstructor :
    (TestFinding.toViolationWithTags b p d s e ⟨.untestedBoundaryConstructor, declName, subject, detail⟩).tag = e :=
  rfl

@[simp] theorem toViolationWithTags_target :
    (f.toViolationWithTags b p d s e).target = f.declName :=
  rfl

@[simp] theorem toViolationWithTags_detail :
    (f.toViolationWithTags b p d s e).detail = f.detail :=
  rfl

/-- Soundness of tag projection: every `TestFinding` maps exclusively to one of the five supplied
    `TypeDoctrine.ViolationTag`s. -/
theorem toViolationWithTags_tag_mem :
    (f.toViolationWithTags b p d s e).tag ∈ [b, p, d, s, e] := by
  cases f with
  | mk kind _ _ _ => cases kind <;> simp [TestFinding.toViolationWithTags]

end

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

section
variable (env : Environment) (sysrootModules : Std.HashSet Name)
  (m : NonEmptyText) (ms pureModules shellAndExeModules harnessModules allLocalModules : List NonEmptyText)
  (canonicalCounterexampleDecl : TypeDoctrine.OptionalModuleName)
  (boundarySourceModules explicitBoundaryEnums : List NonEmptyText)

@[simp] theorem checkTestHarnessConfinement_nil :
    checkTestHarnessConfinement env sysrootModules [] harnessModules = [] := rfl

@[simp] theorem checkPureLogicInRuntimeTest_nil :
    checkPureLogicInRuntimeTest env sysrootModules [] pureModules shellAndExeModules harnessModules = [] := rfl

@[simp] theorem checkDuplicateViolationWitnesses_nil :
    checkDuplicateViolationWitnesses env [] harnessModules canonicalCounterexampleDecl = [] := rfl

@[simp] theorem checkSubsumedByKernelProof_nil :
    checkSubsumedByKernelProof env [] allLocalModules = [] := rfl

@[simp] theorem checkBoundaryExhaustiveness_nil :
    checkBoundaryExhaustiveness env [] allLocalModules boundarySourceModules explicitBoundaryEnums = [] := rfl

@[simp] theorem checkBoundaryExhaustiveness_nil_boundaries :
    checkBoundaryExhaustiveness env (m :: ms) allLocalModules [] [] = [] := rfl

@[simp] theorem checkTestDoctrine_nil :
    checkTestDoctrine env sysrootModules [] pureModules shellAndExeModules harnessModules
      allLocalModules canonicalCounterexampleDecl boundarySourceModules explicitBoundaryEnums = [] := rfl

/-- Completeness and soundness of the combined entrypoint: when `testModules` is non-empty,
    a finding `f` is emitted by `checkTestDoctrine` if and only if at least one of the five
    detectors emits `f`. -/
theorem mem_checkTestDoctrine_cons (f : TestFinding) :
    f ∈ checkTestDoctrine env sysrootModules (m :: ms) pureModules shellAndExeModules harnessModules
      allLocalModules canonicalCounterexampleDecl boundarySourceModules explicitBoundaryEnums ↔
      f ∈ checkTestHarnessConfinement env sysrootModules (m :: ms) harnessModules ∨
      f ∈ checkPureLogicInRuntimeTest env sysrootModules (m :: ms) pureModules shellAndExeModules harnessModules ∨
      f ∈ checkDuplicateViolationWitnesses env (m :: ms) harnessModules canonicalCounterexampleDecl ∨
      f ∈ checkSubsumedByKernelProof env (m :: ms) allLocalModules ∨
      f ∈ checkBoundaryExhaustiveness env (m :: ms) allLocalModules boundarySourceModules explicitBoundaryEnums := by
  simp [checkTestDoctrine, List.mem_append]

/-- Exact finding-count conservation: `checkTestDoctrine` neither drops nor duplicates findings
    produced by the five detectors.
    Enforces: INV-LOGIC-03 -/
theorem length_checkTestDoctrine_cons :
    (checkTestDoctrine env sysrootModules (m :: ms) pureModules shellAndExeModules harnessModules
      allLocalModules canonicalCounterexampleDecl boundarySourceModules explicitBoundaryEnums).length =
      (checkTestHarnessConfinement env sysrootModules (m :: ms) harnessModules).length +
      (checkPureLogicInRuntimeTest env sysrootModules (m :: ms) pureModules shellAndExeModules harnessModules).length +
      (checkDuplicateViolationWitnesses env (m :: ms) harnessModules canonicalCounterexampleDecl).length +
      (checkSubsumedByKernelProof env (m :: ms) allLocalModules).length +
      (checkBoundaryExhaustiveness env (m :: ms) allLocalModules boundarySourceModules explicitBoundaryEnums).length := by
  simp [checkTestDoctrine, List.length_append, Nat.add_assoc]

end

end AspergillusV2.TestDoctrine
