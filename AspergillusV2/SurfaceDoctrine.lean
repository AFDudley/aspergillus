import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Domain
import AspergillusV2.TypeDoctrine

/-!
  Pure Lean 4 surface-emitter and dead-parallel-surface doctrine detectors
  (`AspergillusV2.SurfaceDoctrine`).

  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, ...) in any `structure` or `inductive` field.
  - Zero escape hatches (`!`, `getD`, `panic`, `head!`, `outOfBounds`, ...).
  - Compatible with `Environment` imported under `loadExts := false`: reads typeclass instance
    registrations directly from `.olean` module entries (`PersistentEnvExtension.getModuleEntries`)
    rather than `getState`.
  - Two structural detectors over the general architectural class (zero repo-specific hardcoding):
    1. `checkUnanchoredEmitters`: flags non-private, non-instance, non-auxiliary definitions in
       `domainPureModules` (outside `anchoredEmitterModules`) that serialize a local recursive
       AST/IR inductive type (or a local container reaching one) to `String` or `ByteArray`
       (directly or under `Except`/`Option`) without any non-auxiliary kernel theorem in
       `allLocalModules` mentioning the emitter or a transitive caller of it in its theorem type.
    2. `checkDeadParallelSurfaces`: flags non-private, non-instance, non-auxiliary definitions in
       `domainPureModules` that map a local multi-constructor inductive sum type (`≥ 2`
       constructors) to `String` or `ByteArray` (directly or under `Except`/`Option`) while
       having zero references from any other non-auxiliary declaration (definition, theorem, or
       entrypoint) anywhere in `allLocalModules ∪ entryAndProofModules`.
-/

namespace AspergillusV2.SurfaceDoctrine

open Lean
open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.TypeDoctrine

/-- Closed classification of surface-doctrine findings (zero raw primitives). -/
inductive SurfaceFindingKind where
  | unanchoredEmitter
  | deadParallelSurface
  deriving Repr, BEq, DecidableEq

/-- Closed structured finding reported by `AspergillusV2.SurfaceDoctrine` (zero raw primitives). -/
structure SurfaceFinding where
  kind        : SurfaceFindingKind
  declName    : NonEmptyText
  astTypeName : NonEmptyText
  detail      : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-- Lift a `SurfaceFinding` into a `TypeDoctrine.ViolationKind` using caller-supplied tags. -/
def SurfaceFinding.toViolationWithTags
    (emitterTag deadTag : TypeDoctrine.ViolationTag) (f : SurfaceFinding) :
    TypeDoctrine.ViolationKind :=
  let tag := match f.kind with
    | .unanchoredEmitter   => emitterTag
    | .deadParallelSurface => deadTag
  { tag := tag, target := f.declName, detail := f.detail }

/-! ### Internal helpers: naming, auxiliary filtering, and type inspection -/

private def toNonEmpty (fallback s : String) (h : fallback ≠ "" := by decide) : NonEmptyText :=
  match NonEmptyText.parse s with
  | .ok ne => ne
  | .error _ => NonEmptyText.prependLiteral fallback s h

private def userName (nm : Name) : Name :=
  match privateToUserName? nm with
  | some u => u
  | none => nm

/-- `s` is `pre` followed by one or more decimal digits / `_` separators (`eq_1`, `match_2`). -/
private def isNumberedAux (pre s : String) : Bool :=
  let rest := s.toList.drop pre.length
  s.startsWith pre && !rest.isEmpty && rest.all fun c => c.isDigit || c == '_'

private def auxExactComponents : List String :=
  ["eq_def", "eq_unfold", "injEq", "inj", "sizeOf_spec", "congr_simp", "induct",
   "induct_unfolding", "fun_cases", "fun_cases_unfolding", "below", "ibelow",
   "brecOn", "binductionOn", "rec", "recOn", "casesOn", "casesAuxOn",
   "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx", "ctorElim",
   "ctorElimType", "mutual", "unary", "redArg", "boxed", "splitter"]

private def isAuxComponent (c : String) : Bool :=
  c.startsWith "_" || c.endsWith "ctorIdx" ||
  isNumberedAux "eq_" c || isNumberedAux "proof_" c || isNumberedAux "match_" c ||
  isNumberedAux "sizeOf_" c || isNumberedAux "brecOn_" c || isNumberedAux "below_" c ||
  isNumberedAux "binductionOn_" c || isNumberedAux "ibelow_" c ||
  isNumberedAux "congr_eq_" c || auxExactComponents.contains c

private def hasAuxComponent : Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | .str p s => isAuxComponent s || hasAuxComponent p

/-- Compiler- or deriving-generated auxiliary declaration names (inspected after stripping
    Lean's `_private.<mod>.0.` wrapper so user-written `private theorem`s remain distinct
    from compiler-generated `eq_1` / `_proof_1` / `_sunfold` / `_unsafe_rec` helpers). -/
private def isAuxName (nm : Name) : Bool :=
  let u := userName nm
  u.isInternalDetail || u.hasMacroScopes || hasAuxComponent u

private def peelMData : Expr → Expr
  | .mdata _ inner => peelMData inner
  | e => e

private def stripLams : Expr → Expr
  | .lam _ _ b _ => stripLams b
  | .mdata _ b => stripLams b
  | e => e

private def resultType : Expr → Expr
  | .forallE _ _ b _ => resultType b
  | .mdata _ b => resultType b
  | e => e

private def peelForallParams (e : Expr) : List Expr × Expr :=
  let rec go (acc : List Expr) : Expr → List Expr × Expr
    | .forallE _ dom body _ => go (dom :: acc) body
    | .mdata _ inner => go acc inner
    | ret => (acc.reverse, ret)
  go [] e

private def isPropSort : Expr → Bool
  | .sort .zero => true
  | .mdata _ b => isPropSort b
  | _ => false

/-- True iff `dv.value` is a trivial structure field projection (`fun ... x => x.i`). -/
private def isFieldProjection (val : Expr) : Bool :=
  match peelMData (stripLams val) with
  | .proj _ _ (.bvar _) => true
  | _ => false

/-- Common standard typeclass heads that never denote a domain surface emitter. -/
private def standardTypeclassHeads : List Name :=
  [``Repr, ``ToString, ``BEq, ``DecidableEq, ``Inhabited, ``Hashable,
   ``Ord, ``LT, ``LE, ``Append, ``EmptyCollection, ``LawfulBEq]

private def hasTypeclassReturnHead (ret : Expr) : Bool :=
  match (peelMData ret).getAppFn with
  | .const nm _ => standardTypeclassHeads.contains nm
  | _ => false

/-- Collect every typeclass instance name registered in the `.olean` module entries of modules
    belonging to `modSet` (works under `loadExts := false`, where `getState` is empty). -/
private def instanceNamesInModules (env : Environment) (modSet : Std.HashSet String) :
    Std.HashSet Name :=
  env.header.moduleNames.toList.zipIdx.foldl (init := {}) fun acc (mn, idx) =>
    if modSet.contains mn.toString then
      (Lean.Meta.instanceExtension.ext.getModuleEntries env idx).foldl (init := acc) fun s se =>
        let entry := match se with | .global e => e | .scoped _ e => e
        match entry.globalName? with
        | some nm => s.insert nm
        | none => s
    else acc

private def hasInstancePrefix (instSet : Std.HashSet Name) : Name → Bool
  | .anonymous => false
  | nm@(.str p _) => instSet.contains nm || hasInstancePrefix instSet p
  | nm@(.num p _) => instSet.contains nm || hasInstancePrefix instSet p

private def isInstanceDecl (instSet : Std.HashSet Name) (nm : Name) (ret : Expr) : Bool :=
  hasInstancePrefix instSet nm || hasTypeclassReturnHead ret

private def isRawSurfaceAtom (e : Expr) : Bool :=
  match peelMData e with
  | .const nm _ => nm == ``String || nm == ``ByteArray
  | _ => false

/-- Return type is `String`, `ByteArray`, `Option String`, `Option ByteArray`,
    `Except _ String`, or `Except _ ByteArray`. -/
private def isSurfaceReturnType (ret : Expr) : Bool :=
  let r := peelMData ret
  match r.getAppFn, r.getAppArgs.toList with
  | .const nm _, [] => nm == ``String || nm == ``ByteArray
  | .const nm _, [inner] => nm == ``Option && isRawSurfaceAtom inner
  | .const nm _, [_, inner] => nm == ``Except && isRawSurfaceAtom inner
  | _, _ => false

private def moduleSetOf (mods : List NonEmptyText) : Std.HashSet String :=
  mods.foldl (fun s m => s.insert m.raw) {}

private def unionModuleSets (a b : Std.HashSet String) : Std.HashSet String :=
  b.fold (fun s m => s.insert m) a

private def inModuleSet (env : Environment) (mods : Std.HashSet String) (nm : Name) : Bool :=
  match moduleNameOf env nm with
  | some mn => mods.contains mn.toString
  | none => false

/-! ### Local inductive classification: recursive AST/IR types and sum types -/

private def isPropConstHead (env : Environment) (nm : Name) : Bool :=
  if nm == ``Eq || nm == ``Ne || nm == ``Not || nm == ``And || nm == ``Or ||
     nm == ``Iff || nm == ``True || nm == ``False || nm == ``Exists ||
     nm == ``LE.le || nm == ``LT.lt || nm == ``GE.ge || nm == ``GT.gt then
    true
  else
    match env.find? nm with
    | some ci => isPropSort (resultType ci.type)
    | none => false

private def isPropFieldDomain (env : Environment) (dom : Expr) : Bool :=
  let res := peelMData (resultType dom)
  match res.getAppFn with
  | .const nm _ => isPropConstHead env nm
  | .sort .zero => true
  | _ => false

private def stripForallCount : Nat → Expr → Expr
  | 0, e => e
  | k + 1, .forallE _ _ body _ => stripForallCount k body
  | k, .mdata _ inner => stripForallCount k inner
  | _, e => e

private def ctorDataFieldDomains (env : Environment) (numParams : Nat) (ctorTy : Expr) :
    List Expr :=
  let rec go (acc : List Expr) : Expr → List Expr
    | .forallE _ dom body _ =>
      let acc' := if isPropFieldDomain env dom then acc else dom :: acc
      go acc' body
    | .mdata _ inner => go acc inner
    | _ => acc.reverse
  go [] (stripForallCount numParams ctorTy)

/-- Collect all local `Type`-level inductives in `localSet` together with their `InductiveVal`. -/
private def localTypeInductives (env : Environment) (localSet : Std.HashSet String) :
    Std.HashMap Name InductiveVal :=
  foldConstants env {} fun acc nm ci =>
    if !inModuleSet env localSet nm || isAuxName nm then acc
    else
      match ci with
      | .inductInfo iv =>
        if isPropSort (resultType iv.type) then acc
        else acc.insert nm iv
      | _ => acc

/-- Build the directed constructor-field dependency graph over `localInds`:
    `T → U` whenever some constructor of `T` has a non-`Prop` field whose type mentions `U`. -/
private def localInductiveDepGraph (env : Environment)
    (localInds : Std.HashMap Name InductiveVal) : Std.HashMap Name (List Name) :=
  localInds.fold (init := {}) fun graph indName iv =>
    let deps := iv.ctors.foldl (init := ({} : Std.HashSet Name)) fun s ctorName =>
      match env.find? ctorName with
      | some (.ctorInfo cv) =>
        (ctorDataFieldDomains env iv.numParams cv.type).foldl (init := s) fun s2 dom =>
          dom.getUsedConstants.foldl (init := s2) fun s3 c =>
            if localInds.contains c then s3.insert c else s3
      | _ => s
    graph.insert indName deps.toList

/-- Compute the exact set of local `Type`-level inductives that participate in OR transitively
    contain a recursive (direct, nested, or mutually recursive) local inductive tree.
    Iteratively peels strictly acyclic nodes (whose dependencies are all already acyclic);
    terminates in at most `|V|` rounds without `partial` or arbitrary fuel. -/
private def recursiveAstTypeSet (depGraph : Std.HashMap Name (List Name)) : Std.HashSet Name :=
  let allNodes : List Name := depGraph.keys
  let rec peel (rem : Nat) (acyclic : Std.HashSet Name) : Std.HashSet Name :=
    match rem with
    | 0 => acyclic
    | r + 1 =>
      let (acyclic', changed) :=
        allNodes.foldl (init := (acyclic, false)) fun (ac, ch) u =>
          if ac.contains u then (ac, ch)
          else
            let deps := match depGraph[u]? with | some ds => ds | none => []
            if deps.all (ac.contains ·) then (ac.insert u, true)
            else (ac, ch)
      if changed then peel r acyclic' else acyclic'
  let acyclic := peel allNodes.length {}
  allNodes.foldl (init := {}) fun acc u =>
    if acyclic.contains u then acc else acc.insert u

private def firstMatchingParamHead (params : List Expr) (pred : Name → Bool) : Option Name :=
  params.findSome? fun dom =>
    match (peelMData dom).getAppFn with
    | .const nm _ => if pred nm then some nm else none
    | _ => none

/-! ### Theorem anchoring closure (Detector 1) -/

/-- Exact set of local constants mentioned directly in any non-auxiliary theorem type in
    `localSet` OR transitively called in the body of a local definition mentioned in such a
    theorem type. Every visited constant is processed at most once; fuel equals `|localDefs| +
    |seeds| + 1` (exact upper bound, zero `partial`). -/
private def theoremAnchoredConstants (env : Environment) (localSet : Std.HashSet String) :
    Std.HashSet Name :=
  let (seeds, localDefCount) :=
    foldConstants env (({} : Std.HashSet Name), (0 : Nat)) fun (s, cnt) nm ci =>
      if !inModuleSet env localSet nm then (s, cnt)
      else
        match ci with
        | .thmInfo tv =>
          if isAuxName nm then (s, cnt)
          else
            let s' := tv.type.getUsedConstants.foldl (init := s) fun acc c =>
              if inModuleSet env localSet c then acc.insert c else acc
            (s', cnt)
        | .defnInfo _ => (s, cnt + 1)
        | _ => (s, cnt)
  let seedList := seeds.toList
  let rec bfs (rem : Nat) (visited : Std.HashSet Name) : List Name → Std.HashSet Name
    | [] => visited
    | cur :: queue =>
      match rem with
      | 0 => visited
      | r + 1 =>
        match env.find? cur with
        | some (.defnInfo dv) =>
          let (visited', queue') :=
            dv.value.getUsedConstants.foldl (init := (visited, queue)) fun (vis, q) c =>
              if !vis.contains c && inModuleSet env localSet c then
                (vis.insert c, c :: q)
              else (vis, q)
          bfs r visited' queue'
        | _ => bfs r visited queue
  bfs (localDefCount + seedList.length + 1) seeds seedList

/-! ### Reference collection (Detector 2) -/

/-- Collect every constant referenced by any OTHER declaration across `scanSet`:
    - Compiler-generated auxiliary theorems (`eq_1`, `eq_def`, `fun_cases`, `induct`, `sizeOf_spec`,
      etc.) are ignored so Lean's equation compiler never counts a definition as its own caller.
    - Compiler-generated auxiliary definitions (`Foo._unary`, `Foo._mutual`, `Foo.match_1`, etc.)
      count references to other declarations (`!(userName ref).isPrefixOf (userName caller)`),
      so well-founded/mutual callers still register their calls without self-anchoring. -/
private def externallyReferencedConstants (env : Environment) (scanSet : Std.HashSet String) :
    Std.HashSet Name :=
  foldConstants env {} fun refs caller ci =>
    if !inModuleSet env scanSet caller then refs
    else
      match ci with
      | .thmInfo _ =>
        if isAuxName caller then refs
        else
          ci.getUsedConstantsAsSet.foldl (init := refs) fun acc c =>
            if c == caller then acc else acc.insert c
      | .defnInfo dv =>
        if !isAuxName caller then
          ci.getUsedConstantsAsSet.foldl (init := refs) fun acc c =>
            if c == caller then acc else acc.insert c
        else
          let callerU := userName caller
          dv.value.getUsedConstants.foldl (init := refs) fun acc c =>
            if c == caller || (userName c).isPrefixOf callerU then acc
            else acc.insert c
      | .opaqueInfo _ | .axiomInfo _ | .inductInfo _ | .ctorInfo _ =>
        if isAuxName caller then refs
        else
          ci.getUsedConstantsAsSet.foldl (init := refs) fun acc c =>
            if c == caller then acc else acc.insert c
      | _ => refs

/-! ### Deterministic sorting -/

private def findingKindRank : SurfaceFindingKind → Nat
  | .unanchoredEmitter   => 0
  | .deadParallelSurface => 1

private def findingLess (a b : SurfaceFinding) : Bool :=
  a.declName.raw < b.declName.raw ||
  (a.declName.raw == b.declName.raw &&
    (a.astTypeName.raw < b.astTypeName.raw ||
      (a.astTypeName.raw == b.astTypeName.raw && findingKindRank a.kind < findingKindRank b.kind)))

/-! ### Public Detectors -/

/-- **Detector 1 (`unanchoredEmitter`):**
    Flags any non-private, non-instance, non-auxiliary `defnInfo` declaration `d` in
    `domainPureModules` (excluding modules listed in `anchoredEmitterModules`) such that:
    1. At least one parameter type head is a local recursive AST/IR `inductive` type `T`
       (defined in `allLocalModules`, participating in or transitively containing a cyclic
       local inductive tree — excluding flat enums and non-recursive wrappers),
    2. The return type is `String` or `ByteArray` (directly or under `Except`/`Option`), and
    3. No non-auxiliary kernel theorem in `allLocalModules` mentions `d` (or any local
       definition that transitively calls `d`) in its theorem type. -/
def checkUnanchoredEmitters
    (env : Lean.Environment)
    (domainPureModules : List NonEmptyText)
    (allLocalModules : List NonEmptyText)
    (anchoredEmitterModules : List NonEmptyText := []) : List SurfaceFinding :=
  if domainPureModules.isEmpty then []
  else
  let domainSet := moduleSetOf domainPureModules
  let anchoredModSet := moduleSetOf anchoredEmitterModules
  let targetSet := domainSet.fold (init := ({} : Std.HashSet String)) fun s m =>
    if anchoredModSet.contains m then s else s.insert m
  if targetSet.isEmpty then []
  else
  let localSet := unionModuleSets (moduleSetOf allLocalModules) domainSet
  let localInds := localTypeInductives env localSet
  let depGraph := localInductiveDepGraph env localInds
  let astTypes := recursiveAstTypeSet depGraph
  let instSet := instanceNamesInModules env targetSet
  let anchored := theoremAnchoredConstants env localSet
  let findings := foldConstants env ([] : List SurfaceFinding) fun acc nm ci =>
    if !inModuleSet env targetSet nm || isPrivateName nm || isAuxName nm then acc
    else
      match ci with
      | .defnInfo dv =>
        let (params, ret) := peelForallParams dv.type
        if isPropSort ret || isInstanceDecl instSet nm ret || isFieldProjection dv.value then acc
        else if !isSurfaceReturnType ret then acc
        else
          match firstMatchingParamHead params (astTypes.contains ·) with
          | none => acc
          | some astTy =>
            if anchored.contains nm then acc
            else
              let finding : SurfaceFinding := {
                kind        := .unanchoredEmitter
                declName    := toNonEmpty "<decl>:" nm.toString
                astTypeName := toNonEmpty "<type>:" astTy.toString
                detail      := toNonEmpty "unanchored emitter: "
                  s!"surface emitter over recursive AST/IR type '{astTy}' has no anchoring kernel theorem in local modules (prove a property mentioning it or a wrapper, or declare its module in anchoredEmitterModules)"
              }
              finding :: acc
      | _ => acc
  (findings.toArray.qsort findingLess).toList

/-- **Detector 2 (`deadParallelSurface`):**
    Flags any non-private, non-instance, non-auxiliary `defnInfo` declaration `d` in
    `domainPureModules` such that:
    1. At least one parameter type head is a local `Type`-level `inductive` sum type `T`
       (defined in `allLocalModules` with `≥ 2` constructors),
    2. The return type is `String` or `ByteArray` (directly or under `Except`/`Option`), and
    3. `d` has zero references from any other non-auxiliary declaration (definition, theorem,
       or entrypoint) anywhere in `allLocalModules ∪ entryAndProofModules`. -/
def checkDeadParallelSurfaces
    (env : Lean.Environment)
    (domainPureModules : List NonEmptyText)
    (allLocalModules : List NonEmptyText)
    (entryAndProofModules : List NonEmptyText) : List SurfaceFinding :=
  if domainPureModules.isEmpty then []
  else
  let domainSet := moduleSetOf domainPureModules
  let localSet := unionModuleSets (moduleSetOf allLocalModules) domainSet
  let scanSet := unionModuleSets localSet (moduleSetOf entryAndProofModules)
  let localInds := localTypeInductives env localSet
  let sumTypes : Std.HashSet Name := localInds.fold (init := {}) fun s nm iv =>
    if iv.ctors.length ≥ 2 then s.insert nm else s
  let instSet := instanceNamesInModules env domainSet
  let referenced := externallyReferencedConstants env scanSet
  let findings := foldConstants env ([] : List SurfaceFinding) fun acc nm ci =>
    if !inModuleSet env domainSet nm || isPrivateName nm || isAuxName nm then acc
    else
      match ci with
      | .defnInfo dv =>
        let (params, ret) := peelForallParams dv.type
        if isPropSort ret || isInstanceDecl instSet nm ret || isFieldProjection dv.value then acc
        else if !isSurfaceReturnType ret then acc
        else
          match firstMatchingParamHead params (sumTypes.contains ·) with
          | none => acc
          | some sumTy =>
            if referenced.contains nm then acc
            else
              let finding : SurfaceFinding := {
                kind        := .deadParallelSurface
                declName    := toNonEmpty "<decl>:" nm.toString
                astTypeName := toNonEmpty "<type>:" sumTy.toString
                detail      := toNonEmpty "dead parallel surface: "
                  s!"surface table over multi-constructor inductive '{sumTy}' has zero callers or theorem references anywhere in local, shell, executable, or test modules"
              }
              finding :: acc
      | _ => acc
  (findings.toArray.qsort findingLess).toList

end AspergillusV2.SurfaceDoctrine
