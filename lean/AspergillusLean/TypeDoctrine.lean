/-
Repo-agnostic TypeDoctrine structural environment checker (`AspergillusLean.TypeDoctrine`).

Parameterized exclusively by a closed `DoctrineConfig` (`rootPrefixes`,
`excludePrefixes`, `reachableStateProjections`, `layerRules`,
`primitiveFieldRules`, `pureCoreRules`, `deadDeclRules`, `cloneRules`) with
zero hardcoded repository names. Implements eleven elaborated-`Environment`
structural checks:
1. `repeatedPremise`: duplicate `Prop` hypothesis binders in a declaration type.
2. `premiseVariant`: definitionally-equivalent or symmetric-flipped `Prop`
   hypothesis variants in the same declaration.
3. `looseHypothesis`: `Prop` hypotheses referencing `reachableStateProjections`
   in hypothesis position or constraining data variables disconnected from the
   conclusion.
4. `aliasHypothesis`: `Prop` hypotheses using direct predicate-alias definitions
   or aliasing another hypothesis in the same declaration.
5. `layerDiscipline`: definitions or proofs under a `LayerRule.targetPrefixes`
   that directly invoke or unfold `LayerRule.forbiddenConsts` instead of
   treating them opaquely through equation lemmas.
6. `rawPrimitiveField`: non-`class` `structure` declarations under a
   `PrimitiveFieldRule.targetPrefixes` (outside `wirePrefixes`) that declare
   non-`Prop` fields whose type mentions raw primitives (`String`, `Nat`,
   `Bool`, `Option`, or configured `forbiddenPrimitives`).
7. `exceptStringReturn`: non-`Prop` declarations under a
   `PureCoreRule.targetPrefixes` (outside `allowedPrefixes`) whose return type
   is `Except String _` -- a stringly-typed error channel that belongs at a
   wire/shell boundary, not in the functional core.
8. `partialOrUnsafe`: `partial def` or `unsafe` declarations under a
   `PureCoreRule.targetPrefixes` (outside `allowedPrefixes`) -- totality is a
   functional-core invariant.
9. `impureCoreOp`: declarations under a `PureCoreRule.targetPrefixes` (outside
   `allowedPrefixes`) whose elaborated type or value references `IO`, a
   `Lean.Json` boundary operation, a configured `forbiddenImpureConsts`
   constant, or (approximated via the `ToString.toString` class projection
   every `s!"..."` interpolation inserts) ad hoc string interpolation.
10. `deadDeclaration`: user declarations under a `DeadDeclRule.targetPrefixes`
    (outside `allowedPrefixes`) that are not transitively reachable, in the
    elaborated `Environment`'s constant dependency graph, from any of
    `DeadDeclRule.entryDecls`.
11. `alphaClone`: pairs of distinct non-trivial definitions under a
    `CloneRule.targetPrefixes` (outside `allowedPrefixes`) whose `.mdata`-
    stripped values are alpha-equivalent (`Expr`'s own `BEq` instance already
    ignores binder display names, so no separate renaming pass is needed).
-/
import Lean

open Lean Lean.Meta

namespace AspergillusLean.TypeDoctrine

-- ============================================================================
-- 1. Closed algebraic configuration and finding types
-- ============================================================================

/-- Closed enumeration of the eleven TypeDoctrine structural checks. -/
inductive DoctrineCheckKind where
  | repeatedPremise
  | premiseVariant
  | looseHypothesis
  | aliasHypothesis
  | layerDiscipline
  | rawPrimitiveField
  | exceptStringReturn
  | partialOrUnsafe
  | impureCoreOp
  | deadDeclaration
  | alphaClone
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Canonical wire tag for a `DoctrineCheckKind`. -/
def DoctrineCheckKind.toWire : DoctrineCheckKind → String
  | .repeatedPremise => "repeatedPremise"
  | .premiseVariant => "premiseVariant"
  | .looseHypothesis => "looseHypothesis"
  | .aliasHypothesis => "aliasHypothesis"
  | .layerDiscipline => "layerDiscipline"
  | .rawPrimitiveField => "rawPrimitiveField"
  | .exceptStringReturn => "exceptStringReturn"
  | .partialOrUnsafe => "partialOrUnsafe"
  | .impureCoreOp => "impureCoreOp"
  | .deadDeclaration => "deadDeclaration"
  | .alphaClone => "alphaClone"

/-- Layer encapsulation rule: declarations under `targetPrefixes` (except
`allowedDecls`) must not directly call or unfold `forbiddenConsts`. -/
structure LayerRule where
  ruleName : String
  targetPrefixes : List String
  forbiddenConsts : List String
  allowedDecls : List String := []
  deriving Repr, BEq, Inhabited

/-- Raw-primitive field rule: domain `structure` declarations under
`targetPrefixes` (outside `wirePrefixes`) must not declare non-`Prop` fields
whose type mentions raw primitives (`String`, `Nat`, `Bool`, `Option`). -/
structure PrimitiveFieldRule where
  ruleName : String
  targetPrefixes : List String
  wirePrefixes : List String := []
  forbiddenPrimitives : List String := ["String", "Nat", "Bool", "Option"]
  deriving Repr, BEq, Inhabited

/-- Functional-core/imperative-shell discipline rule: non-trivial
declarations under `targetPrefixes` (outside `allowedPrefixes`) must not
return `Except String _`, must not be `partial`/`unsafe`, and must not
reference `IO`, a `Lean.Json` boundary operation, a configured
`forbiddenImpureConsts` constant, or ad hoc string interpolation. -/
structure PureCoreRule where
  ruleName : String
  targetPrefixes : List String
  allowedPrefixes : List String := []
  forbiddenImpureConsts : List String := []
  deriving Repr, BEq, Inhabited

/-- Dead-declaration reachability rule: user declarations under
`targetPrefixes` (outside `allowedPrefixes`) must be transitively reachable,
via the elaborated `Environment`'s constant dependency graph, from one of
`entryDecls`. -/
structure DeadDeclRule where
  ruleName : String
  targetPrefixes : List String
  allowedPrefixes : List String := []
  entryDecls : List String
  deriving Repr, BEq, Inhabited

/-- Alpha-equivalent clone rule: distinct non-trivial definitions under
`targetPrefixes` (outside `allowedPrefixes`) whose `.mdata`-stripped values
are alpha-equivalent duplicate logic that should be unified. -/
structure CloneRule where
  ruleName : String
  targetPrefixes : List String
  allowedPrefixes : List String := []
  deriving Repr, BEq, Inhabited

/-- Closed repo-agnostic configuration for TypeDoctrine checks. -/
structure DoctrineConfig where
  rootPrefixes : List String
  excludePrefixes : List String := []
  reachableStateProjections : List String := []
  layerRules : List LayerRule := []
  primitiveFieldRules : List PrimitiveFieldRule := []
  pureCoreRules : List PureCoreRule := []
  deadDeclRules : List DeadDeclRule := []
  cloneRules : List CloneRule := []
  deriving Repr, BEq, Inhabited

/-- A single TypeDoctrine finding against one declaration. -/
structure DoctrineFinding where
  kind : DoctrineCheckKind
  declaration : Name
  moduleName : Option Name := none
  detail : String
  related : List String := []
  deriving Repr, BEq, Inhabited

/-- Aggregate verdict across all in-scope declarations in an `Environment`. -/
structure DoctrineVerdict where
  checkedDeclarations : Nat
  findings : Array DoctrineFinding
  deriving Repr, Inhabited

/-- Whether zero TypeDoctrine findings were produced. -/
def DoctrineVerdict.ok (v : DoctrineVerdict) : Bool :=
  v.findings.isEmpty

-- ============================================================================
-- 2. Repo-agnostic prefix scoping helpers
-- ============================================================================

/-- Split a dotted prefix string into non-empty name components. -/
def splitPrefix (pfx : String) : List String :=
  (pfx.splitOn ".").filter (fun s => !s.isEmpty)

/-- Convert a Lean `Name` into its component strings, outermost first. -/
partial def nameComponents : Name → List String
  | .anonymous => []
  | .str p s => nameComponents p ++ [s]
  | .num p _ => nameComponents p ++ ["<num>"]

/-- Whether `n` lies under the dotted component prefix `pfx`. -/
def matchesPrefix (pfx : String) (n : Name) : Bool :=
  let parts := splitPrefix pfx
  !parts.isEmpty && (nameComponents n).take parts.length == parts

/-- Whether `n` matches any prefix in `pfxs`. -/
def matchesAnyPrefix (pfxs : List String) (n : Name) : Bool :=
  pfxs.any (matchesPrefix · n)

/-- Standard toolchain root namespaces never owned by a user repository. -/
def toolchainRoots : List String := ["Lean", "Init", "Std"]

/-- Whether `n` belongs to the Lean toolchain or compiler-generated internals. -/
def isToolchainOrInternal (n : Name) : Bool :=
  matchesAnyPrefix toolchainRoots n || n.isInternalDetail

/-- Resolve the owning module name of `declName` in `env`. -/
def declModuleName? (env : Environment) (declName : Name) : Option Name :=
  match env.getModuleIdxFor? declName with
  | some idx =>
    let mods := env.allImportedModuleNames
    if h : idx.toNat < mods.size then some mods[idx.toNat] else none
  | none => if env.mainModule == Name.anonymous then none else some env.mainModule

/-- Whether `declName` is within `cfg`'s scoped prefixes and not excluded.
Fails closed (`false`) when `cfg.rootPrefixes` is empty. -/
def isDeclInScope (cfg : DoctrineConfig) (declName : Name) (modName? : Option Name) : Bool :=
  if cfg.rootPrefixes.isEmpty || isToolchainOrInternal declName then
    false
  else
    let inRoot :=
      matchesAnyPrefix cfg.rootPrefixes declName ||
        (modName?.map (matchesAnyPrefix cfg.rootPrefixes ·) |>.getD false)
    let inExcluded :=
      matchesAnyPrefix cfg.excludePrefixes declName ||
        (modName?.map (matchesAnyPrefix cfg.excludePrefixes ·) |>.getD false)
    inRoot && !inExcluded

/-- Generic target-minus-allowed prefix scoping shared by `PureCoreRule`,
`DeadDeclRule`, and `CloneRule`: `declName` (or its owning module) matches
`target` and does not match `allowed`. -/
def inScopedPrefixes
    (target : List String) (allowed : List String) (declName : Name) (modName? : Option Name) :
    Bool :=
  let inTarget :=
    matchesAnyPrefix target declName ||
      (modName?.map (matchesAnyPrefix target ·) |>.getD false)
  let inAllowed :=
    matchesAnyPrefix allowed declName ||
      (modName?.map (matchesAnyPrefix allowed ·) |>.getD false)
  inTarget && !inAllowed

-- ============================================================================
-- 2b. Compiler-synthesized declaration filtering
-- ============================================================================

/-- Name-component suffixes Lean's own elaborator attaches to every
inductive type's auto-generated recursor, eliminator, no-confusion, and
constructor-injectivity helpers (restated here as pure, repo-agnostic
string literals -- never a repository name -- mirroring
`Lean.AutoDecl.isAutoDeclOrPrivate_Internal`'s own suffix set). -/
def compilerAuxSuffixes : List String :=
  [ "casesOn", "recOn", "rec", "noConfusion", "noConfusionType", "below", "brecOn",
    "binductionOn", "ctorIdx", "toCtorIdx", "ofNat", "inj", "injEq", "sizeOf_spec",
    "elim", "ctorElim", "ctorElimType" ]

/-- Whether `declName`'s final path component is one of `compilerAuxSuffixes`,
or begins with the pattern-compiler's `match_` or well-founded-recursion
elaborator's `unsafe_` internal-helper prefix. -/
def hasCompilerAuxSuffix (declName : Name) : Bool :=
  match declName with
  | .str _ s =>
    compilerAuxSuffixes.contains s || s.startsWith "match_" || s.startsWith "unsafe_"
  | _ => false

/-- Whether `declName` is a Lean compiler-synthesized auxiliary declaration:
an aux recursor/eliminator (`Lean.isAuxRecursor`), a pattern matcher
(`Lean.Meta.isMatcherCore`, the environment-level form of `Lean.Meta.isMatcher`),
a no-confusion/injectivity/eliminator helper (`hasCompilerAuxSuffix`), or an
internal/private/macro-hygienic name (`Name.isInternal`, `Name.hasMacroScopes`).
Every test is independent of any repository's own declarations -- these
predicates recognize compiler OUTPUT by construction, never by matching a
name a repository happens to have written. -/
def isCompilerSynthDecl (env : Environment) (declName : Name) : Bool :=
  declName.isInternal
  || declName.hasMacroScopes
  || Lean.isAuxRecursor env declName
  || Lean.Meta.isMatcherCore env declName
  || hasCompilerAuxSuffix declName

/-- Name-component prefixes the compiler-derived structural-equality
instances `deriving BEq`/`Repr`/`DecidableEq` generate for the instance
declaration itself. -/
def compilerDerivedInstancePrefixes : List String :=
  ["instBEq", "instRepr", "instDecidableEq"]

/-- Name-component bases of the auxiliary implementation function each
`deriving BEq`/`Repr`/`DecidableEq` handler compiles: `fnPrefix` for a
single type, or `fnPrefix_<i>` for the `i`-th member of a mutual block
(`Lean.Elab.Deriving.Util.mkContext`). -/
def compilerDerivedInstanceAuxBases : List String :=
  ["beq", "repr", "reprPrec", "decEq"]

/-- Whether `s` equals `base` or is `base` followed by `_` and further
characters -- the `deriving`-handler convention (`fnPrefix`/`fnPrefix_<i>`)
for a single type versus a mutual block. -/
def eqOrUnderscoreSuffixed (s base : String) : Bool :=
  s == base || s.startsWith (base ++ "_")

/-- Whether `declName` is a compiler-derived `BEq`/`Repr`/`DecidableEq`
instance or its auxiliary implementation function. A MUTUAL BLOCK of two or
more locally-recursive inductive types derives each such auxiliary function
as a compiler-internal `partial def` wrapper (`Lean.Elab.Deriving.Util`'s
`usePartial := ... || typeInfos.size > 1 || ...`) purely because the
`deriving` elaborator cannot establish structural termination across the
mutual group on its own -- not because the repository wrote an unsafe or
partial declaration. -/
def isCompilerDerivedInstanceDecl (declName : Name) : Bool :=
  match declName with
  | .str _ s =>
    compilerDerivedInstancePrefixes.any (fun p => s.startsWith p)
      || compilerDerivedInstanceAuxBases.any (eqOrUnderscoreSuffixed s)
  | _ => false

-- ============================================================================
-- 3. Structural expression helpers
-- ============================================================================

/-- Recursively strip `.mdata` wrappers from an `Expr` for canonical comparison. -/
partial def stripMData : Expr → Expr
  | .mdata _ b => stripMData b
  | .app f a => .app (stripMData f) (stripMData a)
  | .lam n d b bi => .lam n (stripMData d) (stripMData b) bi
  | .forallE n d b bi => .forallE n (stripMData d) (stripMData b) bi
  | .letE n t v b nd => .letE n (stripMData t) (stripMData v) (stripMData b) nd
  | .proj s i e => .proj s i (stripMData e)
  | other => other

/-- Check whether two propositions are symmetric flips of `Eq` or `Ne`. -/
def isSymmetricFlip (e1 e2 : Expr) : Bool :=
  let a1 := stripMData e1
  let a2 := stripMData e2
  if a1.isAppOfArity ``Eq 3 && a2.isAppOfArity ``Eq 3 then
    a1.getArg! 0 == a2.getArg! 0 &&
    a1.getArg! 1 == a2.getArg! 2 &&
    a1.getArg! 2 == a2.getArg! 1
  else if a1.isAppOfArity ``Ne 3 && a2.isAppOfArity ``Ne 3 then
    a1.getArg! 0 == a2.getArg! 0 &&
    a1.getArg! 1 == a2.getArg! 2 &&
    a1.getArg! 2 == a2.getArg! 1
  else
    false

/-- Logical connectives and core comparison primitives that do not constitute
a single-predicate rename alias. -/
def coreLogicConsts : List Name :=
  [ ``And, ``Or, ``Not, ``Iff, ``Eq, ``Ne, ``Exists, ``True, ``False,
    ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge ]

/-- Strip outer lambda binders and `.mdata` wrappers, returning the body. -/
partial def stripLamAndMData : Expr → Expr
  | .lam _ _ b _ => stripLamAndMData b
  | .mdata _ b => stripLamAndMData b
  | other => other

/-- Whether `type` concludes in `Prop` (`Sort 0`). -/
partial def concludesInProp : Expr → Bool
  | .forallE _ _ b _ => concludesInProp b
  | .letE _ _ _ b _ => concludesInProp b
  | .mdata _ b => concludesInProp b
  | .sort .zero => true
  | _ => false

/-- The final (non-`forallE`/`letE`/`.mdata`) body of a function signature's
type, without entering `MetaM` — the return type shape, read directly off
the still-bound `Expr` (loose `bvar`s inside it do not affect head-shape
recognition such as "is this `Except String _`?"). -/
partial def finalReturnType : Expr → Expr
  | .forallE _ _ b _ => finalReturnType b
  | .letE _ _ _ b _ => finalReturnType b
  | .mdata _ b => finalReturnType b
  | other => other

/-- Whether `c` is an in-scope `def`/`abbrev` whose body is a direct rename or
eta-alias of another non-primitive predicate constant, or a `Prop`-valued `abbrev`. -/
def isDirectAliasDef (env : Environment) (cfg : DoctrineConfig) (c : Name) : Bool :=
  match env.find? c with
  | some (.defnInfo di) =>
    if !isDeclInScope cfg c (declModuleName? env c) then
      false
    else if di.hints == .abbrev && concludesInProp di.type then
      true
    else
      let body := stripLamAndMData di.value
      let fn := body.getAppFn
      let args := body.getAppArgs
      match fn with
      | .const target _ =>
        target != c &&
        !coreLogicConsts.contains target &&
        args.all (fun arg =>
          match stripMData arg with
          | .bvar _ => true
          | .sort _ => true
          | _ => false)
      | _ => false
  | _ => false

/-- Whether `c` is any in-scope `def`/`abbrev` declaration. -/
def isInScopeDef (env : Environment) (cfg : DoctrineConfig) (c : Name) : Bool :=
  match env.find? c with
  | some (.defnInfo _) => isDeclInScope cfg c (declModuleName? env c)
  | _ => false

/-- Whether an `Expr` references any constant satisfying `pred`. -/
def exprHasConst (pred : Name → Bool) (e : Expr) : Bool :=
  e.getUsedConstants.any pred

-- ============================================================================
-- 4. Checks 1-4: Signature & hypothesis discipline
-- ============================================================================

/-- Collect `(fvar, type)` for every `Prop`-sorted hypothesis binder, along
with all binders and conclusion inside `forallTelescope`. -/
def collectSignatureInfo (type : Expr) :
    MetaM (Array Expr × Array (FVarId × Expr) × Expr) :=
  forallTelescope type fun xs concl => do
    let mut propHyps := #[]
    for x in xs do
      let xTy ← inferType x
      if ← isProp xTy then
        propHyps := propHyps.push (x.fvarId!, xTy)
    return (xs, propHyps, concl)

/-- Collect all `FVarId.name`s occurring in `e`. -/
def exprFVarNames (e : Expr) : NameSet :=
  let st := collectFVars {} e
  st.fvarSet.foldl (init := {}) fun acc fv => acc.insert fv.name

/-- Check 1 (`repeatedPremise`), Check 2 (`premiseVariant`), and Check 4
(`aliasHypothesis`) over a declaration's `Prop` hypothesis binders. -/
def checkPremisesAndAliases
    (env : Environment)
    (cfg : DoctrineConfig)
    (declName : Name)
    (modName? : Option Name)
    (propHyps : Array (FVarId × Expr)) : MetaM (Array DoctrineFinding) := do
  let mut findings := #[]
  let mut singleAliasFlagged : NameSet := {}
  for (fv, ty) in propHyps do
    if let .const c _ := (stripMData ty).getAppFn then
      if isDirectAliasDef env cfg c then
        singleAliasFlagged := singleAliasFlagged.insert fv.name
        findings := findings.push {
          kind := .aliasHypothesis
          declaration := declName
          moduleName := modName?
          detail := s!"hypothesis uses direct predicate alias `{c}`"
          related := [c.toString]
        }
  for i in [0 : propHyps.size] do
    let (fv1, ty1) := propHyps[i]!
    let norm1 := stripMData ty1
    for j in [i + 1 : propHyps.size] do
      let (fv2, ty2) := propHyps[j]!
      let norm2 := stripMData ty2
      if norm1 == norm2 then
        findings := findings.push {
          kind := .repeatedPremise
          declaration := declName
          moduleName := modName?
          detail := s!"duplicate Prop hypothesis in `{declName}`"
          related := [fv1.name.toString, fv2.name.toString]
        }
      else if isSymmetricFlip norm1 norm2 then
        findings := findings.push {
          kind := .premiseVariant
          declaration := declName
          moduleName := modName?
          detail := s!"symmetric equality/inequality hypothesis variant in `{declName}`"
          related := [fv1.name.toString, fv2.name.toString]
        }
      else
        let defEq ← isDefEq ty1 ty2
        if defEq then
          let usesAlias :=
            exprHasConst (isInScopeDef env cfg) ty1 ||
            exprHasConst (isInScopeDef env cfg) ty2
          if usesAlias then
            if !singleAliasFlagged.contains fv1.name && !singleAliasFlagged.contains fv2.name then
              findings := findings.push {
                kind := .aliasHypothesis
                declaration := declName
                moduleName := modName?
                detail := s!"two hypotheses in `{declName}` are definitionally equal via an in-scope definition alias"
                related := [fv1.name.toString, fv2.name.toString]
              }
          else
            findings := findings.push {
              kind := .premiseVariant
              declaration := declName
              moduleName := modName?
              detail := s!"two distinct Prop hypotheses in `{declName}` are definitionally equivalent variants"
              related := [fv1.name.toString, fv2.name.toString]
            }
  return findings

/-- Check 3 (`looseHypothesis`): flags `Prop` hypotheses that either mention a
configured `reachableStateProjections` symbol in hypothesis position, or
constrain only data variables disconnected from the conclusion. Must be called
inside the `forallTelescope` that introduced `xs`. -/
def checkLooseHypotheses
    (cfg : DoctrineConfig)
    (declName : Name)
    (modName? : Option Name)
    (xs : Array Expr)
    (propHyps : Array (FVarId × Expr))
    (concl : Expr) : MetaM (Array DoctrineFinding) := do
  let mut findings := #[]
  let isProjectionDecl := matchesAnyPrefix cfg.reachableStateProjections declName
  let mut propFVNames : NameSet := {}
  for (fv, _) in propHyps do
    propFVNames := propFVNames.insert fv.name

  -- Connected component of FVars reachable from the conclusion.
  let mut reach : NameSet := exprFVarNames concl
  let mut binderInfo : Array (Name × NameSet) := #[]
  for x in xs do
    let ty ← inferType x
    binderInfo := binderInfo.push (x.fvarId!.name, exprFVarNames ty)
  for _ in [0 : xs.size] do
    let mut changed := false
    for (bName, bFVs) in binderInfo do
      let touchesReach :=
        reach.contains bName || bFVs.foldl (init := false) (fun acc fv => acc || reach.contains fv)
      if touchesReach then
        if !reach.contains bName then
          reach := reach.insert bName
          changed := true
        for fv in bFVs do
          if !reach.contains fv then
            reach := reach.insert fv
            changed := true
    if !changed then break

  let conclIsFalse := (stripMData concl).isConstOf ``False
  for (fv, ty) in propHyps do
    let mut flagged := false
    if !cfg.reachableStateProjections.isEmpty && !isProjectionDecl then
      let used := ty.getUsedConstants
      let badProjs := used.filter (matchesAnyPrefix cfg.reachableStateProjections)
      if !badProjs.isEmpty then
        flagged := true
        findings := findings.push {
          kind := .looseHypothesis
          declaration := declName
          moduleName := modName?
          detail := s!"hypothesis references reachable-state projection(s) in hypothesis position"
          related := badProjs.toList.map Name.toString
        }
    if !flagged && !conclIsFalse then
      let hypFVs := exprFVarNames ty
      let dataFVs := hypFVs.foldl (init := (#[] : Array Name)) fun acc n =>
        if propFVNames.contains n then acc else acc.push n
      if !dataFVs.isEmpty && dataFVs.all (fun n => !reach.contains n) then
        findings := findings.push {
          kind := .looseHypothesis
          declaration := declName
          moduleName := modName?
          detail := s!"hypothesis `{fv.name}` constrains data variables disconnected from the conclusion"
          related := dataFVs.toList.map Name.toString
        }
  return findings

-- ============================================================================
-- 5. Check 5: Layer discipline
-- ============================================================================

/-- Check whether `e` requires unfolding any `.irreducible` definition to
typecheck its applications or let-bindings at `.default` transparency. -/
partial def exprNeedsUnfolding (e : Expr) : MetaM Bool := do
  match e with
  | .app f a =>
    if ← exprNeedsUnfolding f then return true
    if ← exprNeedsUnfolding a then return true
    let fType ← whnf (← inferType f)
    match fType with
    | .forallE _ dom _ _ =>
      let aType ← inferType a
      if !(← isDefEq dom aType) then return true
      return false
    | _ => return false
  | .lam n d b bi =>
    if ← exprNeedsUnfolding d then return true
    withLocalDecl n bi d fun fv => exprNeedsUnfolding (b.instantiate1 fv)
  | .forallE n d b bi =>
    if ← exprNeedsUnfolding d then return true
    withLocalDecl n bi d fun fv => exprNeedsUnfolding (b.instantiate1 fv)
  | .letE n t v b _ =>
    if ← exprNeedsUnfolding t then return true
    if ← exprNeedsUnfolding v then return true
    if !(← isDefEq t (← inferType v)) then return true
    withLetDecl n t v fun fv => exprNeedsUnfolding (b.instantiate1 fv)
  | .mdata _ b => exprNeedsUnfolding b
  | .proj _ _ b => exprNeedsUnfolding b
  | _ => return false

/-- Check whether `cinfo` under `rule` violates layer discipline by referencing
or unfolding `rule.forbiddenConsts`. -/
def checkSingleLayerRule
    (env : Environment)
    (declName : Name)
    (modName? : Option Name)
    (cinfo : ConstantInfo)
    (rule : LayerRule) : MetaM (Option DoctrineFinding) := do
  unless matchesAnyPrefix rule.targetPrefixes declName do
    return none
  if matchesAnyPrefix rule.allowedDecls declName then
    return none
  let some val := cinfo.value? (allowOpaque := true) | return none
  let valConsts := val.getUsedConstants
  let isForbidden := matchesAnyPrefix rule.forbiddenConsts
  let forbiddenInVal := valConsts.filter isForbidden
  if forbiddenInVal.isEmpty then
    return none
  let isThm := match cinfo with | .thmInfo _ => true | _ => false
  if !isThm then
    return some {
      kind := .layerDiscipline
      declaration := declName
      moduleName := modName?
      detail := s!"definition `{declName}` violates layer rule `{rule.ruleName}` by referencing forbidden base symbol(s)"
      related := forbiddenInVal.toList.map Name.toString
    }
  let tyConsts := cinfo.type.getUsedConstants
  let directHidden := forbiddenInVal.filter (fun c => !tyConsts.contains c)
  if !directHidden.isEmpty then
    return some {
      kind := .layerDiscipline
      declaration := declName
      moduleName := modName?
      detail := s!"proof `{declName}` violates layer rule `{rule.ruleName}` via direct/case reference to forbidden symbol(s)"
      related := directHidden.toList.map Name.toString
    }
  -- Check whether any forbidden definition referenced in the type was unfolded
  -- in the proof body rather than rewritten via equation lemmas.
  let forbiddenDefs := forbiddenInVal.filter fun c =>
    match env.find? c with
    | some (.defnInfo _) => true
    | _ => false
  if forbiddenDefs.isEmpty then
    return none
  let savedEnv ← getEnv
  try
    for c in forbiddenDefs do
      setReducibilityStatus c .irreducible
    let unfolded ← exprNeedsUnfolding val
    let tyMismatch ←
      if unfolded then pure true
      else do
        let inferred ← inferType val
        pure !(← isDefEq inferred cinfo.type)
    if unfolded || tyMismatch then
      return some {
        kind := .layerDiscipline
        declaration := declName
        moduleName := modName?
        detail := s!"proof `{declName}` violates layer rule `{rule.ruleName}` by unfolding forbidden base operation(s)"
        related := forbiddenDefs.toList.map Name.toString
      }
    return none
  finally
    setEnv savedEnv

/-- Check 5 (`layerDiscipline`) across all configured `LayerRule`s. -/
def checkLayerDiscipline
    (env : Environment)
    (cfg : DoctrineConfig)
    (declName : Name)
    (modName? : Option Name)
    (cinfo : ConstantInfo) : MetaM (Array DoctrineFinding) := do
  let mut findings := #[]
  for rule in cfg.layerRules do
    if let some f ← checkSingleLayerRule env declName modName? cinfo rule then
      findings := findings.push f
  return findings

-- ============================================================================
-- 6. Check 6: Raw primitive fields in domain structures
-- ============================================================================

/-- Check whether `declName` (when a non-`class` `structure` under
`rule.targetPrefixes` and outside `rule.wirePrefixes`) declares any non-`Prop`
field whose elaborated type mentions a forbidden primitive constant. -/
def checkSinglePrimitiveFieldRule
    (env : Environment)
    (declName : Name)
    (modName? : Option Name)
    (rule : PrimitiveFieldRule) : MetaM (Option DoctrineFinding) := do
  let inTarget :=
    matchesAnyPrefix rule.targetPrefixes declName ||
      (modName?.map (matchesAnyPrefix rule.targetPrefixes ·) |>.getD false)
  unless inTarget do
    return none
  let inWire :=
    matchesAnyPrefix rule.wirePrefixes declName ||
      (modName?.map (matchesAnyPrefix rule.wirePrefixes ·) |>.getD false)
  if inWire then
    return none
  unless Lean.isStructure env declName do
    return none
  if Lean.isClass env declName then
    return none
  let some (.inductInfo indVal) := env.find? declName | return none
  let [ctorName] := indVal.ctors | return none
  let some ctorInfo := env.find? ctorName | return none
  let badFields ← forallTelescope ctorInfo.type fun xs _ => do
    let mut hits : List String := []
    for x in xs.extract indVal.numParams xs.size do
      let fdecl ← x.fvarId!.getDecl
      let fieldTy := fdecl.type
      if ← isProp fieldTy then
        continue
      let usedDirect := fieldTy.getUsedConstants
      let usedWhnf := (← whnf fieldTy).getUsedConstants
      let used := (usedDirect ++ usedWhnf).toList.eraseDups
      let badPrims := used.filter (fun c => rule.forbiddenPrimitives.contains c.toString)
      if !badPrims.isEmpty then
        let primList := String.intercalate "," (badPrims.map Name.toString)
        hits := hits ++ [s!"{fdecl.userName}:{primList}"]
    return hits
  if badFields.isEmpty then
    return none
  return some {
    kind := .rawPrimitiveField
    declaration := declName
    moduleName := modName?
    detail := s!"structure `{declName}` violates primitive-field rule `{rule.ruleName}` with raw primitive field(s); confine raw primitives to wire/edge modules"
    related := badFields
  }

/-- Check 6 (`rawPrimitiveField`) across all configured `PrimitiveFieldRule`s. -/
def checkRawPrimitiveFields
    (env : Environment)
    (cfg : DoctrineConfig)
    (declName : Name)
    (modName? : Option Name) : MetaM (Array DoctrineFinding) := do
  let mut findings := #[]
  for rule in cfg.primitiveFieldRules do
    if let some f ← checkSinglePrimitiveFieldRule env declName modName? rule then
      findings := findings.push f
  return findings

-- ============================================================================
-- 7. Checks 7-9: Pure-core discipline (except-String returns, partial/unsafe,
-- impure IO/Json/interpolation operations)
-- ============================================================================

/-- Whether `e`'s return type (after peeling `forallE`/`letE`/`.mdata`) is
`Except String _`. -/
def isExceptStringReturn (returnTy : Expr) : Bool :=
  let e := stripMData returnTy
  e.isAppOfArity ``Except 2 && (stripMData (e.getArg! 0)).isConstOf ``String

/-- Check 7 (`exceptStringReturn`) for one `PureCoreRule`. -/
def checkSingleExceptStringReturn
    (declName : Name) (modName? : Option Name) (declType : Expr) (rule : PureCoreRule) :
    Option DoctrineFinding :=
  if !inScopedPrefixes rule.targetPrefixes rule.allowedPrefixes declName modName? then
    none
  else if concludesInProp declType then
    none
  else if isExceptStringReturn (finalReturnType declType) then
    some {
      kind := .exceptStringReturn
      declaration := declName
      moduleName := modName?
      detail := s!"declaration `{declName}` returns `Except String _`, violating pure-core rule `{rule.ruleName}`"
      related := [rule.ruleName]
    }
  else
    none

/-- Whether `cinfo` is the `opaque`-looking wrapper `partial def` compiles
its visible (kernel-checked, dummy-valued) declaration into — distinct from
a hand-written `opaque` declaration, which never gets the paired
`Lean.Compiler.mkUnsafeRecName` unsafe-recursive-implementation companion
`partial def` always does. `ConstantInfo.isPartial` does NOT detect this:
it only matches a `.defnInfo` whose `safety = .partial`, but `partial def`
elaborates its VISIBLE declaration as `.opaqueInfo` (`isPartial` false on it
by construction), not as a `.defnInfo` at all. -/
def isPartialDefWrapper (env : Environment) (declName : Name) (cinfo : ConstantInfo) : Bool :=
  (match cinfo with | .opaqueInfo _ => true | _ => false) &&
    (env.find? (Lean.Compiler.mkUnsafeRecName declName)).isSome

/-- Check 8 (`partialOrUnsafe`) for one `PureCoreRule`. Lean compiler-
synthesized declarations (`isCompilerSynthDecl`) and compiler-derived
`BEq`/`Repr`/`DecidableEq` instances/aux-functions (`isCompilerDerivedInstanceDecl`)
are exempt: a mutual block's derived instance aux function is compiled as a
`partial def` wrapper purely by the `deriving` elaborator's own limitation,
never by the repository's own choice. -/
def checkSinglePartialOrUnsafe
    (env : Environment)
    (declName : Name) (modName? : Option Name) (cinfo : ConstantInfo) (rule : PureCoreRule) :
    Option DoctrineFinding :=
  if !inScopedPrefixes rule.targetPrefixes rule.allowedPrefixes declName modName? then
    none
  else if isCompilerSynthDecl env declName || isCompilerDerivedInstanceDecl declName then
    none
  else if cinfo.isUnsafe then
    some {
      kind := .partialOrUnsafe
      declaration := declName
      moduleName := modName?
      detail := s!"declaration `{declName}` is `unsafe`, violating pure-core rule `{rule.ruleName}`"
      related := [rule.ruleName]
    }
  else if cinfo.isPartial || isPartialDefWrapper env declName cinfo then
    some {
      kind := .partialOrUnsafe
      declaration := declName
      moduleName := modName?
      detail := s!"declaration `{declName}` is `partial`, violating pure-core rule `{rule.ruleName}`"
      related := [rule.ruleName]
    }
  else
    none

/-- Whether `cinfo` is a runtime-erased `Prop` theorem (`ConstantInfo.thmInfo`
or a type concluding in `Prop`, `Meta.isProp`'s pure structural proxy
`concludesInProp`): these produce no executable code (the kernel erases
every proof term at runtime), so a theorem's stated or proved reference to a
would-be-impure operation (`IO`, `Lean.Json`, `ToString.toString`) is never
itself an impure RUNTIME operation. -/
def isErasedPropTheorem (cinfo : ConstantInfo) : Bool :=
  (match cinfo with | .thmInfo _ => true | _ => false) || concludesInProp cinfo.type

/-- The `Lean.Json` boundary operations `impureCoreOp` refuses unconditionally. -/
def jsonBoundaryConsts : List Name :=
  [ ``Lean.Json.mkObj, ``Lean.Json.getObjVal?, ``Lean.Json.getObjValAs?, ``Lean.Json.getObjValD ]

/-- Check 9 (`impureCoreOp`) for one `PureCoreRule`, given every constant
referenced (transitively, by name) in `declName`'s type and value.
`isErasedProp` exempts a runtime-erased `Prop` theorem unconditionally. -/
def checkSingleImpureCoreOp
    (declName : Name) (modName? : Option Name) (isErasedProp : Bool) (usedConsts : List Name)
    (rule : PureCoreRule) :
    Option DoctrineFinding :=
  if !inScopedPrefixes rule.targetPrefixes rule.allowedPrefixes declName modName? then
    none
  else if isErasedProp then
    none
  else
    let ioHit := usedConsts.any (matchesPrefix "IO")
    let jsonHit := usedConsts.any jsonBoundaryConsts.contains
    let configuredHit := usedConsts.any (fun c => rule.forbiddenImpureConsts.contains c.toString)
    -- `s!"..."` always elaborates through the `ToString.toString` class
    -- projection (`Init.Data.ToString.Macro`'s `macro_rules | `(s! $s) => ...
    -- (← `(toString))`), including for a literal-only interpolated string —
    -- so this is a sound (if coarse) elaborated-`Environment` proxy for "used
    -- ad hoc string interpolation" with no access to the original `Syntax`.
    let interpHit := usedConsts.contains ``ToString.toString
    if !(ioHit || jsonHit || configuredHit || interpHit) then
      none
    else
      let reason :=
        if ioHit then "references `IO`"
        else if jsonHit then "references a `Lean.Json` boundary operation"
        else if configuredHit then "references a configured forbidden impure constant"
        else "uses string interpolation (`s!\"...\"`)"
      some {
        kind := .impureCoreOp
        declaration := declName
        moduleName := modName?
        detail := s!"declaration `{declName}` {reason}, violating pure-core rule `{rule.ruleName}`"
        related := [rule.ruleName]
      }

/-- Checks 7-9 across all configured `PureCoreRule`s for one declaration. -/
def checkPureCoreRules
    (env : Environment)
    (declName : Name) (modName? : Option Name) (cinfo : ConstantInfo) (cfg : DoctrineConfig) :
    Array DoctrineFinding :=
  let usedConsts := cinfo.getUsedConstantsAsSet.toList
  let isErasedProp := isErasedPropTheorem cinfo
  cfg.pureCoreRules.foldl (init := #[]) fun acc rule =>
    let acc := match checkSingleExceptStringReturn declName modName? cinfo.type rule with
      | some f => acc.push f
      | none => acc
    let acc := match checkSinglePartialOrUnsafe env declName modName? cinfo rule with
      | some f => acc.push f
      | none => acc
    match checkSingleImpureCoreOp declName modName? isErasedProp usedConsts rule with
      | some f => acc.push f
      | none => acc

-- ============================================================================
-- 8. Check 10: Dead-declaration reachability
-- ============================================================================

/-- Transitive closure, within `env`, of every constant reachable from
`seeds` by repeatedly following each visited constant's type- and
value-referenced constants (`ConstantInfo.getUsedConstantsAsSet`). A seed
name absent from `env` contributes no edges (fails closed: every real
target-scoped declaration stays unreached, and is reported, rather than the
whole rule silently passing). -/
partial def reachableConstants (env : Environment) (seeds : List Name) : NameSet :=
  let rec go (frontier : List Name) (visited : NameSet) : NameSet :=
    match frontier with
    | [] => visited
    | n :: rest =>
      if visited.contains n then
        go rest visited
      else
        let visited := visited.insert n
        match env.find? n with
        | some cinfo => go (rest ++ cinfo.getUsedConstantsAsSet.toList) visited
        | none => go rest visited
  go seeds {}

/-- Check 10 (`deadDeclaration`) for one `DeadDeclRule` over every
`(declName, modName?)` candidate already known to be in `cfg.rootPrefixes`
scope. -/
def checkDeadDeclRule
    (env : Environment) (candidates : Array (Name × Option Name)) (rule : DeadDeclRule) :
    Array DoctrineFinding :=
  let reached := reachableConstants env (rule.entryDecls.map String.toName)
  candidates.filterMap fun (declName, modName?) =>
    if inScopedPrefixes rule.targetPrefixes rule.allowedPrefixes declName modName?
        && !reached.contains declName then
      some {
        kind := .deadDeclaration
        declaration := declName
        moduleName := modName?
        detail := s!"declaration `{declName}` under dead-decl rule `{rule.ruleName}` is not transitively reachable from its entry declaration(s)"
        related := rule.entryDecls
      }
    else
      none

/-- Check 10 across all configured `DeadDeclRule`s. -/
def checkDeadDeclRules
    (env : Environment) (cfg : DoctrineConfig) (candidates : Array (Name × Option Name)) :
    Array DoctrineFinding :=
  cfg.deadDeclRules.foldl (init := #[]) fun acc rule =>
    acc ++ checkDeadDeclRule env candidates rule

-- ============================================================================
-- 9. Check 11: Alpha-equivalent clones
-- ============================================================================

/-- Minimum `Expr.sizeWithoutSharing` a `.mdata`-stripped definition value
must reach to be a "non-trivial" alpha-clone candidate — below this, a
shared trivial body (e.g. a bare literal) is not meaningful duplicate logic. -/
def cloneTrivialSizeFloor : Nat := 3

/-- `declName`'s `.mdata`-stripped value when it is an in-scope, non-`Prop`,
non-trivial `def` under `rule`'s target/allowed scope — `none` otherwise. -/
def cloneCandidateValue
    (declName : Name) (modName? : Option Name) (cinfo : ConstantInfo) (rule : CloneRule) :
    Option Expr :=
  if !inScopedPrefixes rule.targetPrefixes rule.allowedPrefixes declName modName? then
    none
  else
    match cinfo with
    | .defnInfo di =>
      if concludesInProp di.type then
        none
      else
        let norm := stripMData di.value
        if norm.sizeWithoutSharing > cloneTrivialSizeFloor then some norm else none
    | _ => none

/-- Check 11 (`alphaClone`) for one `CloneRule`: every distinct pair of
in-scope non-trivial definitions whose `.mdata`-stripped values are
alpha-equivalent (`Expr`'s `BEq` instance, `Expr.eqv`, already ignores binder
display names) is refused — both members of the pair. -/
def checkCloneRule
    (candidates : Array (Name × Option Name × ConstantInfo)) (rule : CloneRule) :
    Array DoctrineFinding :=
  let normed := candidates.filterMap fun (n, modName?, cinfo) =>
    (cloneCandidateValue n modName? cinfo rule).map fun norm => (n, modName?, norm)
  Id.run do
    let mut findings := #[]
    for i in [0 : normed.size] do
      let (n1, mod1, v1) := normed[i]!
      for j in [i + 1 : normed.size] do
        let (n2, mod2, v2) := normed[j]!
        if v1 == v2 then
          findings := findings.push {
            kind := .alphaClone
            declaration := n1
            moduleName := mod1
            detail := s!"definition `{n1}` is an alpha-equivalent clone of `{n2}` under clone rule `{rule.ruleName}`"
            related := [n2.toString, rule.ruleName]
          }
          findings := findings.push {
            kind := .alphaClone
            declaration := n2
            moduleName := mod2
            detail := s!"definition `{n2}` is an alpha-equivalent clone of `{n1}` under clone rule `{rule.ruleName}`"
            related := [n1.toString, rule.ruleName]
          }
    return findings

/-- Check 11 across all configured `CloneRule`s. -/
def checkCloneRules
    (cfg : DoctrineConfig) (candidates : Array (Name × Option Name × ConstantInfo)) :
    Array DoctrineFinding :=
  cfg.cloneRules.foldl (init := #[]) fun acc rule => acc ++ checkCloneRule candidates rule

-- ============================================================================
-- 10. Whole-environment check entrypoint
-- ============================================================================

/-- Inspect a single in-scope declaration with the per-declaration checks
(1-4 signature/hypothesis discipline, 5 layer discipline, 6 raw-primitive
fields, 7-9 pure-core discipline). Checks 10 (`deadDeclaration`) and 11
(`alphaClone`) are whole-environment and run once in `checkEnvironment`.
Check 3 (`looseHypothesis`) is skipped for a Lean compiler-synthesized
declaration (`isCompilerSynthDecl`): an auto-generated recursor/eliminator's
motive and inductive-hypothesis binders are not a repository's own hypothesis
discipline to police. -/
def inspectDeclaration
    (env : Environment)
    (cfg : DoctrineConfig)
    (declName : Name)
    (modName? : Option Name)
    (cinfo : ConstantInfo) : MetaM (Array DoctrineFinding) := do
  let skipLoose := isCompilerSynthDecl env declName
  let sigFindings ← forallTelescope cinfo.type fun xs concl => do
    let mut propHyps := #[]
    for x in xs do
      let xTy ← inferType x
      if ← isProp xTy then
        propHyps := propHyps.push (x.fvarId!, xTy)
    let f1 ← checkPremisesAndAliases env cfg declName modName? propHyps
    let f2 ← if skipLoose then pure #[] else checkLooseHypotheses cfg declName modName? xs propHyps concl
    return f1 ++ f2
  let f3 ← checkLayerDiscipline env cfg declName modName? cinfo
  let f4 ← checkRawPrimitiveFields env cfg declName modName?
  let f5 := checkPureCoreRules env declName modName? cinfo cfg
  return sigFindings ++ f3 ++ f4 ++ f5

/-- Run all eleven TypeDoctrine checks over every in-scope declaration in
`env`. Candidates are drawn WITHOUT excluding `unsafe` declarations (unlike
the pre-pure-core-rules version of this function) because check 8
(`partialOrUnsafe`) must be able to see `unsafe`/`partial` declarations; this
is safe because every check remains additionally gated by its own
rule-scoped `targetPrefixes`, so an unconfigured check (empty rule list)
never evaluates the newly-admitted declarations. Check 11 (`alphaClone`)
excludes every Lean compiler-synthesized declaration (`isCompilerSynthDecl`)
from its candidate set: two auto-generated recursors/eliminators of
similarly-shaped inductive types are routinely alpha-equivalent by
construction, and that duplication is the compiler's, never the
repository's. -/
def checkEnvironment (cfg : DoctrineConfig) (env : Environment) : MetaM DoctrineVerdict := do
  if cfg.rootPrefixes.isEmpty then
    return { checkedDeclarations := 0, findings := #[] }
  let mut checked : Nat := 0
  let mut findings := #[]
  let candidates := env.constants.toList.filter fun (n, _info) =>
    isDeclInScope cfg n (declModuleName? env n)
  let mut candidateMeta : Array (Name × Option Name × ConstantInfo) := #[]
  for (declName, cinfo) in candidates do
    checked := checked + 1
    let modName? := declModuleName? env declName
    candidateMeta := candidateMeta.push (declName, modName?, cinfo)
    let declFindings ← inspectDeclaration env cfg declName modName? cinfo
    findings := findings ++ declFindings
  let cloneCandidates := candidateMeta.filter fun (n, _, _) => !isCompilerSynthDecl env n
  let cloneFindings := checkCloneRules cfg cloneCandidates
  let deadFindings :=
    checkDeadDeclRules env cfg (candidateMeta.map fun (n, modName?, _) => (n, modName?))
  return { checkedDeclarations := checked, findings := findings ++ cloneFindings ++ deadFindings }

/-- Run `checkEnvironment` against an imported or elaborated `Environment` in `IO`. -/
def runCheckEnvironment (cfg : DoctrineConfig) (env : Environment) : IO DoctrineVerdict :=
  let ctx : Lean.Core.Context := { fileName := "<type_doctrine>", fileMap := default }
  let state : Lean.Core.State := { env := env }
  ((checkEnvironment cfg env).run').toIO' ctx state

end AspergillusLean.TypeDoctrine
