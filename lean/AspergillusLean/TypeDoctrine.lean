/-
Repo-agnostic TypeDoctrine structural environment checker (`AspergillusLean.TypeDoctrine`).

Parameterized exclusively by a closed `DoctrineConfig` (`rootPrefixes`,
`excludePrefixes`, `reachableStateProjections`, `layerRules`) with zero hardcoded
repository names. Implements all five elaborated-`Environment` structural checks:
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
-/
import Lean

open Lean Lean.Meta

namespace AspergillusLean.TypeDoctrine

-- ============================================================================
-- 1. Closed algebraic configuration and finding types
-- ============================================================================

/-- Closed enumeration of the six TypeDoctrine structural checks. -/
inductive DoctrineCheckKind where
  | repeatedPremise
  | premiseVariant
  | looseHypothesis
  | aliasHypothesis
  | layerDiscipline
  | rawPrimitiveField
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Canonical wire tag for a `DoctrineCheckKind`. -/
def DoctrineCheckKind.toWire : DoctrineCheckKind → String
  | .repeatedPremise => "repeatedPremise"
  | .premiseVariant => "premiseVariant"
  | .looseHypothesis => "looseHypothesis"
  | .aliasHypothesis => "aliasHypothesis"
  | .layerDiscipline => "layerDiscipline"
  | .rawPrimitiveField => "rawPrimitiveField"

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

/-- Closed repo-agnostic configuration for TypeDoctrine checks. -/
structure DoctrineConfig where
  rootPrefixes : List String
  excludePrefixes : List String := []
  reachableStateProjections : List String := []
  layerRules : List LayerRule := []
  primitiveFieldRules : List PrimitiveFieldRule := []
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
-- 7. Whole-environment check entrypoint
-- ============================================================================

/-- Inspect a single in-scope declaration with all 6 TypeDoctrine checks. -/
def inspectDeclaration
    (env : Environment)
    (cfg : DoctrineConfig)
    (declName : Name)
    (modName? : Option Name)
    (cinfo : ConstantInfo) : MetaM (Array DoctrineFinding) := do
  let sigFindings ← forallTelescope cinfo.type fun xs concl => do
    let mut propHyps := #[]
    for x in xs do
      let xTy ← inferType x
      if ← isProp xTy then
        propHyps := propHyps.push (x.fvarId!, xTy)
    let f1 ← checkPremisesAndAliases env cfg declName modName? propHyps
    let f2 ← checkLooseHypotheses cfg declName modName? xs propHyps concl
    return f1 ++ f2
  let f3 ← checkLayerDiscipline env cfg declName modName? cinfo
  let f4 ← checkRawPrimitiveFields env cfg declName modName?
  return sigFindings ++ f3 ++ f4

/-- Run all 5 TypeDoctrine checks over every in-scope declaration in `env`. -/
def checkEnvironment (cfg : DoctrineConfig) (env : Environment) : MetaM DoctrineVerdict := do
  if cfg.rootPrefixes.isEmpty then
    return { checkedDeclarations := 0, findings := #[] }
  let mut checked : Nat := 0
  let mut findings := #[]
  let candidates := env.constants.toList.filter fun (n, info) =>
    !info.isUnsafe && isDeclInScope cfg n (declModuleName? env n)
  for (declName, cinfo) in candidates do
    checked := checked + 1
    let modName? := declModuleName? env declName
    let declFindings ← inspectDeclaration env cfg declName modName? cinfo
    findings := findings ++ declFindings
  return { checkedDeclarations := checked, findings }

/-- Run `checkEnvironment` against an imported or elaborated `Environment` in `IO`. -/
def runCheckEnvironment (cfg : DoctrineConfig) (env : Environment) : IO DoctrineVerdict :=
  let ctx : Lean.Core.Context := { fileName := "<type_doctrine>", fileMap := default }
  let state : Lean.Core.State := { env := env }
  ((checkEnvironment cfg env).run').toIO' ctx state

end AspergillusLean.TypeDoctrine
