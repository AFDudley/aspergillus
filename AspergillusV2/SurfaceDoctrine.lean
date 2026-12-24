import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Domain
import AspergillusV2.KernelEnv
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
       entrypoint) anywhere in production modules `(allLocalModules ∪ entryAndProofModules)`
       excluding test modules (`excludedTestModules` and `Tests.*`).
-/

namespace AspergillusV2.SurfaceDoctrine

open Lean
open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain
open AspergillusV2.KernelEnv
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

private def isPropSort : Expr → Bool
  | .sort .zero => true
  | .mdata _ b => isPropSort b
  | _ => false

/-- True iff `dv.value` is a trivial structure field projection (`fun ... x => x.i`). -/
private def isFieldProjection (val : Expr) : Bool :=
  match peelMData (stripLams val) with
  | .proj _ _ (.bvar _) => true
  | _ => false

private def isInstanceDecl (instSet : Std.HashSet Name) (nm : Name) (ret : Expr) : Bool :=
  hasNamePrefixIn instSet nm || hasTypeclassReturnHead ret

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

private def unionModuleSets (a b : Std.HashSet String) : Std.HashSet String :=
  b.fold (fun s m => s.insert m) a

/-! ### Local inductive classification: recursive AST/IR types and sum types -/

private def isPropConstHead (env : Environment) (nm : Name) : Bool :=
  if nm == ``Eq || nm == ``Ne || nm == ``Not || nm == ``And || nm == ``Or ||
     nm == ``Iff || nm == ``True || nm == ``False || nm == ``Exists ||
     nm == ``LE.le || nm == ``LT.lt || nm == ``GE.ge || nm == ``GT.gt then
    true
  else
    match env.find? nm with
    | some ci => isPropSort (returnTypeOf ci.type)
    | none => false

private def isPropFieldDomain (env : Environment) (dom : Expr) : Bool :=
  let res := peelMData (returnTypeOf dom)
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
    if !isInModuleSet env localSet nm || isStructuralAuxDecl env nm then acc
    else
      match ci with
      | .inductInfo iv =>
        if isPropSort (returnTypeOf iv.type) then acc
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
  let seeds :=
    foldConstants env ({} : Std.HashSet Name) fun s nm ci =>
      if !isInModuleSet env localSet nm then s
      else
        match ci with
        | .thmInfo tv =>
          if isStructuralAuxDecl env nm then s
          else
            tv.type.getUsedConstants.foldl (init := s) fun acc c =>
              if isInModuleSet env localSet c then acc.insert c else acc
        | _ => s
  collectReachable (envConstMap env)
    (fun _ ci =>
      match ci with
      | .defnInfo dv => dv.value.getUsedConstants.toList.filter (isInModuleSet env localSet)
      | _ => [])
    seeds.toList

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
    if !isInModuleSet env scanSet caller then refs
    else
      match ci with
      | .thmInfo _ =>
        if isStructuralAuxDecl env caller then refs
        else
          ci.getUsedConstantsAsSet.foldl (init := refs) fun acc c =>
            if c == caller then acc else acc.insert c
      | .defnInfo dv =>
        if !isStructuralAuxDecl env caller then
          ci.getUsedConstantsAsSet.foldl (init := refs) fun acc c =>
            if c == caller then acc else acc.insert c
        else
          let callerU := userName caller
          dv.value.getUsedConstants.foldl (init := refs) fun acc c =>
            if c == caller || (userName c).isPrefixOf callerU then acc
            else acc.insert c
      | .opaqueInfo _ | .axiomInfo _ | .inductInfo _ | .ctorInfo _ =>
        if isStructuralAuxDecl env caller then refs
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

private def collectSurfaceFindings
    (env : Environment)
    (targetSet : Std.HashSet String)
    (paramTypes : Std.HashSet Name)
    (skipDecls : Std.HashSet Name)
    (kind : SurfaceFindingKind)
    (detailFallback : String)
    (mkDetail : Name → String)
    (hFallback : detailFallback ≠ "" := by decide) : List SurfaceFinding :=
  let instSet := collectInstanceSet env targetSet
  let findings := foldConstants env ([] : List SurfaceFinding) fun acc nm ci =>
    if !isInModuleSet env targetSet nm || isPrivateName nm || isStructuralAuxDecl env nm then acc
    else
      match ci with
      | .defnInfo dv =>
        let (params, ret) := peelForallParams dv.type
        if isPropSort ret || isInstanceDecl instSet nm ret || isFieldProjection dv.value then acc
        else if !isSurfaceReturnType ret then acc
        else
          match firstMatchingParamHead params (paramTypes.contains ·) with
          | none => acc
          | some ty =>
            if skipDecls.contains nm then acc
            else
              { kind        := kind
                declName    := NonEmptyText.ofOr "<decl>:" nm.toString
                astTypeName := NonEmptyText.ofOr "<type>:" ty.toString
                detail      := NonEmptyText.ofOr detailFallback (mkDetail ty) hFallback } :: acc
      | _ => acc
  (findings.toArray.qsort findingLess).toList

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
  let astTypes := recursiveAstTypeSet (localInductiveDepGraph env (localTypeInductives env localSet))
  let anchored := theoremAnchoredConstants env localSet
  collectSurfaceFindings env targetSet astTypes anchored .unanchoredEmitter "unanchored emitter: "
    fun astTy =>
      s!"surface emitter over recursive AST/IR type '{astTy}' has no anchoring kernel theorem in local modules (prove a property mentioning it or a wrapper, or declare its module in anchoredEmitterModules)"

private def isTestNamespaceModule (m : String) : Bool :=
  m == "Tests" || m.startsWith "Tests."

/-- **Detector 2 (`deadParallelSurface`):**
    Flags any non-private, non-instance, non-auxiliary `defnInfo` declaration `d` in
    `domainPureModules` such that:
    1. At least one parameter type head is a local `Type`-level `inductive` sum type `T`
       (defined in `allLocalModules` with `≥ 2` constructors),
    2. The return type is `String` or `ByteArray` (directly or under `Except`/`Option`), and
    3. `d` has zero references from any other non-auxiliary declaration (definition, theorem,
       or entrypoint) anywhere in production modules `(allLocalModules ∪ entryAndProofModules)`
       strictly excluding `excludedTestModules` and `Tests.*`. -/
def checkDeadParallelSurfaces
    (env : Lean.Environment)
    (domainPureModules : List NonEmptyText)
    (allLocalModules : List NonEmptyText)
    (entryAndProofModules : List NonEmptyText)
    (excludedTestModules : List NonEmptyText := []) : List SurfaceFinding :=
  if domainPureModules.isEmpty then []
  else
  let domainSet := moduleSetOf domainPureModules
  let localSet := unionModuleSets (moduleSetOf allLocalModules) domainSet
  let testSet := moduleSetOf excludedTestModules
  let rawScanSet := unionModuleSets localSet (moduleSetOf entryAndProofModules)
  let scanSet := rawScanSet.fold (init := ({} : Std.HashSet String)) fun s m =>
    if testSet.contains m || isTestNamespaceModule m then s else s.insert m
  let sumTypes : Std.HashSet Name :=
    (localTypeInductives env localSet).fold (init := {}) fun s nm iv =>
      if iv.ctors.length ≥ 2 then s.insert nm else s
  let referenced := externallyReferencedConstants env scanSet
  collectSurfaceFindings env domainSet sumTypes referenced .deadParallelSurface
    "dead parallel surface: "
    fun sumTy =>
      s!"surface table over multi-constructor inductive '{sumTy}' has zero callers or theorem " ++
      "references anywhere in local, shell, executable, or meta production modules"

end AspergillusV2.SurfaceDoctrine
