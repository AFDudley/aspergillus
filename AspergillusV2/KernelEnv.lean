import Lean

/-!
  Single authoritative pure `Lean.Environment` / `Lean.Expr` inspection core
  (`AspergillusV2.KernelEnv`).

  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`,
    zero arbitrary fuel, zero `!`/`getD`/`headD`/`panic*`, standard axioms only.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, ...) in any `structure`
    or `inductive` field.
  - Strictly `loadExts := false`-safe: inspects only `env.constants`, `env.header`,
    `env.getModuleIdxFor?`, and `.olean` module entries (`getModuleEntries`).
-/

namespace AspergillusV2.KernelEnv

open Lean

/-! ### Expression Peeling & Binder Extraction -/

def peelMData : Expr → Expr
  | .mdata _ inner => peelMData inner
  | e              => e

def stripLams : Expr → Expr
  | .lam _ _ b _ => stripLams b
  | .mdata _ b   => stripLams b
  | e            => e

def returnTypeOf : Expr → Expr
  | .mdata _ inner   => returnTypeOf inner
  | .forallE _ _ b _ => returnTypeOf b
  | e                => e

def peelForallParams (e : Expr) : List Expr × Expr :=
  let rec go (acc : List Expr) : Expr → List Expr × Expr
    | .forallE _ dom body _ => go (dom :: acc) body
    | .mdata _ inner        => go acc inner
    | ret                   => (acc.reverse, ret)
  go [] e

def collectParamDomains : Expr → List Expr
  | .mdata _ inner   => collectParamDomains inner
  | .forallE _ d b _ => d :: collectParamDomains b
  | _                => []

def hasForallBinder : Expr → Bool
  | .mdata _ inner => hasForallBinder inner
  | .forallE ..    => true
  | _              => false

/-- True iff `e` (peeling `.mdata`) is a `Sort _` (`Prop` or `Type u`). -/
def isSortExpr : Expr → Bool
  | .sort _        => true
  | .mdata _ inner => isSortExpr inner
  | _              => false

/-- True iff `nm` is a direct IO/ST effect monad head (`IO`, `BaseIO`, `EIO`, `EST`). -/
def isDirectIOMonadConst (nm : Name) : Bool :=
  nm == ``IO || nm == ``BaseIO || nm == ``EIO || nm == ``EST

/-- True iff `s` starts with `pre` followed by one or more digits or underscores. -/
def isNumberedAuxSuffix (pre s : String) : Bool :=
  let rest := s.toList.drop pre.length
  s.startsWith pre && !rest.isEmpty && rest.all fun c => c.isDigit || c == '_'

/-- Canonical exact compiler/equation-compiler auxiliary name components. -/
def auxDeclExactComponents : List String :=
  ["eq_def", "injEq", "inj", "sizeOf_spec", "congr_simp", "induct", "fun_cases", "below", "ibelow",
   "brecOn", "binductionOn", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx",
   "toCtorIdx", "ctorElim", "ctorElimType", "mutual", "unary", "redArg", "boxed"]

/-- True iff `c` is a compiler- or equation-compiler-generated auxiliary name component. -/
def isAuxComponent (c : String) : Bool :=
  c.startsWith "_" || c.endsWith "ctorIdx" ||
  isNumberedAuxSuffix "eq_" c || isNumberedAuxSuffix "proof_" c ||
  isNumberedAuxSuffix "match_" c || isNumberedAuxSuffix "sizeOf_" c ||
  isNumberedAuxSuffix "brecOn_" c || isNumberedAuxSuffix "below_" c ||
  isNumberedAuxSuffix "binductionOn_" c || isNumberedAuxSuffix "ibelow_" c ||
  auxDeclExactComponents.contains c

/-- True iff any component of `nm` is numeric or an auxiliary compiler component. -/
def hasAuxComponent : Name → Bool
  | .anonymous => false
  | .num _ _   => true
  | .str p s   => isAuxComponent s || hasAuxComponent p

/-- Computable structural AST size of `Expr` (avoids noncomputable `Expr._sizeOf_inst`). -/
def exprSize : Expr → Nat
  | .app f a         => 1 + exprSize f + exprSize a
  | .lam _ d b _     => 1 + exprSize d + exprSize b
  | .forallE _ d b _ => 1 + exprSize d + exprSize b
  | .letE _ t v b _  => 1 + exprSize t + exprSize v + exprSize b
  | .mdata _ b       => 1 + exprSize b
  | .proj _ _ b      => 1 + exprSize b
  | _                => 1

/-- Instantiate `dv.value` with `lvls` and beta-reduce leading lambdas against `args`. -/
def betaReduceDefnApp (dv : DefinitionVal) (lvls : List Level) (args : Array Expr) : Expr :=
  let body := dv.value.instantiateLevelParams dv.levelParams lvls
  args.foldl (init := body) fun fn arg =>
    match peelMData fn with
    | .lam _ _ b _ => b.instantiate1 arg
    | other        => .app other arg

/-! ### Environment Constant Maps, Module Attribution, and Naming -/

/-- Constant table of `env` as a single `Std.HashMap`. For imported environments (`map₂` empty),
    returns `env.constants.map₁` in `O(1)` time with zero allocation. -/
def envConstMap (env : Environment) : Std.HashMap Name ConstantInfo :=
  if env.constants.map₂.isEmpty then env.constants.map₁
  else env.constants.map₂.foldl (fun m n c => m.insert n c) env.constants.map₁

/-- Number of constants in `env` (imported and local). -/
def constantCount (env : Environment) : Nat :=
  env.constants.map₂.foldl (fun n _ _ => n + 1) env.constants.map₁.size

/-- Fold over every constant of `env` (imported and local) without materialising a list. -/
def foldConstants {β : Type} (env : Environment) (init : β) (f : β → Name → ConstantInfo → β) : β :=
  env.constants.fold f init

/-- Constants referenced by the type or value of `ci`. -/
def usedConstants (ci : ConstantInfo) : List Name :=
  ci.getUsedConstantsAsSet.foldl (init := []) fun acc c => c :: acc

/-- Name of the module that defines `n` in `env`, if it is an imported constant. -/
def moduleNameOf (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx =>
    if h : idx.toNat < env.header.moduleNames.size then
      some env.header.moduleNames[idx.toNat]
    else none
  | none => none

/-- True iff `n` is defined in one of the modules named in `mods`. -/
def isInModuleSet (env : Environment) (mods : Std.HashSet String) (n : Name) : Bool :=
  match moduleNameOf env n with
  | some mn => mods.contains mn.toString
  | none    => false

/-- True iff `nm` is declared in one of the verified sysroot modules in `sysrootModules`. -/
def isInSysrootModule (env : Environment) (sysrootModules : Std.HashSet Name) (nm : Name) : Bool :=
  match moduleNameOf env nm with
  | some mn => sysrootModules.contains mn
  | none    => false

/-- Strip Lean's `_private.<mod>.0.` wrapper from a private declaration name, if present. -/
def userName (nm : Name) : Name :=
  match privateToUserName? nm with
  | some u => u
  | none   => nm

/-- True iff `nm` is a compiler-internal auxiliary (`Lean.Name.isInternal`) nested directly
    under an existing kernel constant in `constMap`. -/
def isCompilerParentInternalAux (constMap : Std.HashMap Name ConstantInfo) (nm : Name) : Bool :=
  match nm with
  | .str parent _ => constMap.contains parent && (userName nm).isInternal
  | _             => false

/-- Last string component of `nm`, or `""` if anonymous or numeric. -/
def lastNameComponent : Name → String
  | .str _ s => s
  | _        => ""

/-! ### `loadExts := false`-Safe Compiler, Matcher, and Instance Metadata -/

/-- Lean emits `<f>._unsafe_rec` with `safety = .partial` for every well-founded recursive
    total `def f` (`safety = .safe`). It is a legitimate compiler-generated aux iff its parent
    `<f>` is a `.safe` `.defnInfo` (never when `<f>` is an `.opaqueInfo` from a `partial def`). -/
def isCompilerSafeRecAux (env : Environment) (nm : Name) : Bool :=
  match nm with
  | .str parent "_unsafe_rec" =>
    match env.find? parent with
    | some (.defnInfo pdv) => pdv.safety == .safe
    | _                    => false
  | _ => false

/-- `loadExts := false`-safe lookup of `MatcherInfo` for `nm` from the declaring module's
    `.olean` `Match.Extension` entries. -/
def matcherInfoOf (env : Environment) (nm : Name) : Option Lean.Meta.MatcherInfo :=
  (env.getModuleIdxFor? nm).bind fun modIdx =>
    ((Lean.Meta.Match.Extension.extension.getModuleEntries env modIdx).find? (·.name == nm)).map (·.info)

/-- `loadExts := false`-safe check whether `nm` is registered in `Match.Extension` of its
    declaring module. -/
def isMatchAuxDecl (env : Environment) (nm : Name) : Bool :=
  (matcherInfoOf env nm).isSome

/-- Collect all matcher declaration names registered in `.olean` module entries of modules in
    `modSet` (`loadExts := false`-safe). -/
def collectMatchAuxSet (env : Environment) (modSet : Std.HashSet String) : Std.HashSet Name :=
  env.header.moduleNames.toList.zipIdx.foldl (init := {}) fun s (mn, idx) =>
    if modSet.contains mn.toString then
      (Lean.Meta.Match.Extension.extension.getModuleEntries env idx).foldl (init := s) fun s2 e =>
        s2.insert e.name
    else s

/-- Collect all typeclass instance names registered in `.olean` module entries of modules in
    `modSet` (`loadExts := false`-safe). -/
def collectInstanceSet (env : Environment) (modSet : Std.HashSet String) : Std.HashSet Name :=
  env.header.moduleNames.toList.zipIdx.foldl (init := {}) fun acc (mn, idx) =>
    if modSet.contains mn.toString then
      (Lean.Meta.instanceExtension.ext.getModuleEntries env idx).foldl (init := acc) fun s se =>
        let entry := match se with | .global e => e | .scoped _ e => e
        match entry.globalName? with
        | some nm => s.insert nm
        | none    => s
    else acc

/-- Map every name in `s` through `userName`. -/
def userNameSet (s : Std.HashSet Name) : Std.HashSet Name :=
  s.fold (fun acc nm => acc.insert (userName nm)) {}

/-- True iff `nm` or any ancestor prefix of `nm` belongs to `s`. -/
def hasNamePrefixIn (s : Std.HashSet Name) : Name → Bool
  | .anonymous    => false
  | nm@(.str p _) => s.contains nm || hasNamePrefixIn s p
  | nm@(.num p _) => s.contains nm || hasNamePrefixIn s p

/-- Standard typeclass heads recognized even when a typeclass helper is not registered in
    `instanceExtension`. -/
def standardTypeclassHeads : List Name := [
  ``Repr, ``ToString, ``BEq, ``DecidableEq, ``Inhabited, ``Hashable,
  ``Ord, ``LT, ``LE, ``Append, ``HAppend, ``EmptyCollection, ``LawfulBEq,
  ``Coe, ``CoeTC, ``CoeOut, ``CoeFun, ``CoeSort, ``OfNat,
  ``Lean.ToJson, ``Lean.FromJson,
  ``Functor, ``Applicative, ``Pure, ``Bind, ``Monad,
  ``MonadLift, ``MonadLiftT, ``MonadExcept, ``MonadExceptOf,
  ``MonadReader, ``MonadReaderOf, ``MonadState, ``MonadStateOf,
  ``ForIn, ``GetElem, ``Membership
]

/-- True iff the head constant of `peelMData ret` is in `standardTypeclassHeads`. -/
def hasTypeclassReturnHead (ret : Expr) : Bool :=
  match (peelMData ret).getAppFn with
  | .const nm _ => standardTypeclassHeads.contains nm
  | _           => false

/-! ### Shared Well-Founded Visited-Cardinality Termination Proof Library -/

/-- Finite pigeonhole bound: any duplicate-free list whose elements all lie in `ys` is no longer
    than `ys`. Used to prove termination of constant unfolding and graph walks over `Std.HashMap`
    with zero arbitrary fuel. -/
theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have hx : x ∈ ys := hsub x List.mem_cons_self
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hnot : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz =>
      (List.mem_erase_of_ne (fun h => hnot (by subst h; exact hz))).mpr
        (hsub z (List.mem_cons_of_mem _ hz))
    have hle := nodup_subset_length_le xs (ys.erase x) hnd' hsub'
    have herase : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hx]
      have : 0 < ys.length := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

/-- Expanding a fresh constant `cur ∈ m` not yet in duplicate-free `visited ⊆ m` strictly reduces
    the remaining unvisited constant cardinality `m.size - visited.length`. -/
theorem visitedCardMeasure_lt (m : Std.HashMap Name ConstantInfo) (visited : List Name) (cur : Name)
    (hnd : visited.Nodup) (hsub : ∀ n ∈ visited, n ∈ m) (hmem : cur ∈ m) (hnot : cur ∉ visited) :
    m.size - (cur :: visited).length < m.size - visited.length := by
  have hnd' : (cur :: visited).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hsubKeys : ∀ n ∈ cur :: visited, n ∈ m.keys := fun n hn =>
    Std.HashMap.mem_keys.mpr (match List.mem_cons.mp hn with
      | .inl heq => heq ▸ hmem
      | .inr htl => hsub n htl)
  have hle : (cur :: visited).length ≤ m.size := by
    have h1 := nodup_subset_length_le (cur :: visited) m.keys hnd' hsubKeys
    rwa [Std.HashMap.length_keys] at h1
  simp only [List.length_cons] at hle ⊢
  omega

/-! ### Generic Well-Founded `.defnInfo` Type-Alias Unfolder -/

/-- Step decision returned by the per-head inspector of `unfoldTypeAliasHead`. -/
inductive AliasStep (α : Type) where
  | stop (result : α)
  | unfold
  | descend (sub : Expr)

private def unfoldTypeAliasHeadGo {α : Type}
    (constMap : Std.HashMap Name ConstantInfo)
    (normalize : Expr → Expr)
    (inspect : Expr → AliasStep α)
    (onStuck : Expr → α)
    (onDescendStuck : Expr → α)
    (unfolded : List Name) (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ constMap)
    (e : Expr) : α :=
  let cur := normalize e
  match inspect cur with
  | .stop a => a
  | .descend sub =>
    if _hlt : exprSize sub < exprSize e then
      unfoldTypeAliasHeadGo constMap normalize inspect onStuck onDescendStuck unfolded hnd hsub sub
    else
      onDescendStuck sub
  | .unfold =>
    match cur.getAppFn with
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
          let reduced := betaReduceDefnApp dv lvls cur.getAppArgs
          unfoldTypeAliasHeadGo constMap normalize inspect onStuck onDescendStuck
            (nm :: unfolded) hnd' hsub' reduced
        else onStuck cur
      | _ => onStuck cur
    | _ => onStuck cur
termination_by (constMap.size - unfolded.length, exprSize e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (visitedCardMeasure_lt constMap unfolded nm hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ ‹_›

/-- Generic well-founded `.defnInfo` type-alias head unfolder. Terminates structurally on
    `(constMap.size - unfolded.length, exprSize e)` with zero `partial` and zero fuel. -/
def unfoldTypeAliasHead {α : Type}
    (constMap : Std.HashMap Name ConstantInfo)
    (normalize : Expr → Expr)
    (inspect : Expr → AliasStep α)
    (onStuck : Expr → α)
    (e : Expr)
    (onDescendStuck : Expr → α := onStuck) : α :=
  unfoldTypeAliasHeadGo constMap normalize inspect onStuck onDescendStuck
    [] List.nodup_nil (fun _ h => nomatch h) e

/-- Unfold `.defnInfo` type aliases at the head of `e` (without peeling outer `forallE` binders). -/
def unfoldTypeHead (constMap : Std.HashMap Name ConstantInfo) (e : Expr) : Expr :=
  unfoldTypeAliasHead constMap peelMData (fun _ => .unfold) id e

/-- True iff `ty` (peeling leading `forallE` binders and unfolding `.defnInfo` type aliases)
    returns a `Sort _` (`Prop` or `Type u`). -/
def isPropOrTypeFormer (constMap : Std.HashMap Name ConstantInfo) (ty : Expr) : Bool :=
  unfoldTypeAliasHead constMap (fun x => peelMData (returnTypeOf x))
    (fun ret => match ret with | .sort _ => .stop true | _ => .unfold)
    (fun _ => false) ty

/-! ### Generic Well-Founded Constant-Graph Traversal -/

/-- Step decision returned when visiting a node in `walkConstGraph`. -/
inductive WalkStep (β : Type) where
  | cont (acc : β) (next : List Name)
  | stop (result : β)

private def walkConstGraphGo {α β : Type}
    (constMap : Std.HashMap Name ConstantInfo)
    (visit : α → Name → Option ConstantInfo → β → WalkStep β)
    (visited : List Name) (hnd : visited.Nodup) (hsub : ∀ n ∈ visited, n ∈ constMap)
    (seen : Std.HashSet Name) (hsync : ∀ n ∈ visited, n ∈ seen)
    (acc : β) (queue : List (Name × α)) : β :=
  match queue with
  | [] => acc
  | (cur, payload) :: rest =>
    if hseen : cur ∈ seen then
      walkConstGraphGo constMap visit visited hnd hsub seen hsync acc rest
    else
      have hnotVisited : cur ∉ visited := fun hv => hseen (hsync cur hv)
      let seen' := seen.insert cur
      have hsyncBase : ∀ n ∈ visited, n ∈ seen' := fun n hn =>
        Std.HashSet.mem_insert.mpr (.inr (hsync n hn))
      match hfind : constMap[cur]? with
      | none =>
        match visit payload cur none acc with
        | .stop r => r
        | .cont acc' _ =>
          walkConstGraphGo constMap visit visited hnd hsub seen' hsyncBase acc' rest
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
        match visit payload cur (some ci) acc with
        | .stop r => r
        | .cont acc' next =>
          let nextQueue := next.foldl (init := rest) fun q c =>
            if seen'.contains c then q else (c, payload) :: q
          walkConstGraphGo constMap visit (cur :: visited) hnd' hsub' seen' hsync' acc' nextQueue
termination_by (constMap.size - visited.length, queue.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (visitedCardMeasure_lt constMap visited _ hnd hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ (Nat.lt_succ_self _)

/-- Generic well-founded visit-once traversal over `constMap`. Every constant in `marked` is
    pre-marked as visited; each distinct non-marked constant popped from `seeds` invokes `visit`
    at most once. Terminates structurally on `(constMap.size - visited.length, queue.length)`.
    Enforces: INV-ARCH-06 -/
def walkConstGraph {α β : Type}
    (constMap : Std.HashMap Name ConstantInfo)
    (marked : Std.HashSet Name)
    (seeds : List (Name × α))
    (init : β)
    (visit : α → Name → Option ConstantInfo → β → WalkStep β) : β :=
  walkConstGraphGo constMap visit
    [] List.nodup_nil (fun _ h => nomatch h)
    marked (fun _ h => nomatch h)
    init seeds

/-- Compute the transitive set of constants reachable from `seeds` in `constMap` (including
    `seeds` themselves), expanding a constant `cur` (when present in `constMap`) along
    `edges cur ci`. -/
def collectReachable
    (constMap : Std.HashMap Name ConstantInfo)
    (edges : Name → ConstantInfo → List Name)
    (seeds : List Name) : Std.HashSet Name :=
  walkConstGraph constMap {} (seeds.map (·, ())) ({} : Std.HashSet Name) fun _ cur info? acc =>
    let acc' := acc.insert cur
    match info? with
    | none    => .cont acc' []
    | some ci => .cont acc' (edges cur ci)

/-- Inserting a fresh constant `cur ∈ m` not in `seen ⊆ m` reduces `m.size - seen.size`. -/
theorem seenCardMeasure_lt (m : Std.HashMap Name ConstantInfo) (seen : Std.HashSet Name)
    (cur : Name) (hsub : ∀ n ∈ seen, n ∈ m) (hmem : cur ∈ m) (hnot : cur ∉ seen) :
    m.size - (seen.insert cur).size < m.size - seen.size := by
  have hnd : seen.toList.Nodup :=
    (Std.HashSet.distinct_toList (m := seen)).imp fun h => by simpa using h
  have hlt := visitedCardMeasure_lt m seen.toList cur hnd
    (fun n hn => hsub n (Std.HashSet.mem_toList.mp hn)) hmem (by simpa using hnot)
  rw [Std.HashSet.size_insert]
  simpa [hnot, ← Std.HashSet.length_toList] using hlt

private def collectAlteredTopoOrderGo (constMap : Std.HashMap Name ConstantInfo)
    (altered : Std.HashSet Name) (seen : Std.HashSet Name) (hsub : ∀ n ∈ seen, n ∈ constMap)
    (acc : List ConstantInfo) : List (Name × Bool) → List ConstantInfo
  | [] => acc.reverse
  | (n, true) :: rest =>
    let acc' := match constMap[n]? with | some ci => ci :: acc | none => acc
    collectAlteredTopoOrderGo constMap altered seen hsub acc' rest
  | (n, false) :: rest =>
    if _hseen : n ∈ seen then collectAlteredTopoOrderGo constMap altered seen hsub acc rest
    else match hfind : constMap[n]? with
      | none => collectAlteredTopoOrderGo constMap altered seen hsub acc rest
      | some ci =>
        have hmem : n ∈ constMap := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
        have hsub' : ∀ x ∈ seen.insert n, x ∈ constMap := fun x hx =>
          (Std.HashSet.mem_insert.mp hx).elim (fun h => eq_of_beq h ▸ hmem) (hsub x)
        let deps := ((usedConstants ci).filter altered.contains).map (·, false)
        collectAlteredTopoOrderGo constMap altered (seen.insert n) hsub' acc
          (deps ++ (n, true) :: rest)
termination_by stk => (constMap.size - seen.size, stk.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (seenCardMeasure_lt constMap seen _ hsub ‹_› ‹_›)
    | exact Prod.Lex.right _ (Nat.lt_succ_self _)

/-- Dependency-first topological order of `altered` constants reachable from `root` in `constMap`.
    Terminates structurally on `(constMap.size - seen.size, stk.length)`. Enforces: INV-ARCH-06 -/
def collectAlteredTopoOrder (constMap : Std.HashMap Name ConstantInfo)
    (altered : Std.HashSet Name) (root : Name) : List ConstantInfo :=
  collectAlteredTopoOrderGo constMap altered {} (fun _ h => by simp at h) [] [(root, false)]

end AspergillusV2.KernelEnv
