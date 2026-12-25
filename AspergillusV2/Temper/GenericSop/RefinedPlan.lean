import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport
import AspergillusV2.Temper.Local
import AspergillusV2.Temper.GenericSop

/-!
  Pure kernel-`Expr` + `ParsedCommand` structural planner for Family 1 (`SopRefinedEquiv`)
  nominal refined wrapper factoring (`AspergillusV2.Temper.GenericSop.RefinedPlan`).

  Every candidate is a closed `RefinedTarget` carrying its resolved kernel `Lean.Name`,
  a `RefinedTargetKind` verified directly from `ConstantInfo.type` and `ConstantInfo.value?`,
  and an exact `ByteSpan` from a real `ParsedCommand`. Total, closed-type, standard axioms only.
-/

namespace AspergillusV2.Temper.GenericSop

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.Local

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Kernel-verified refined wrapper description including kernel `Lean.Name`s and the
    predicate `Expr` (`fun raw : B => P raw`) extracted directly from `ConstructorVal.type`. -/
structure RefinedWrapperKernel where
  info         : RefinedWrapperInfo
  wrapperConst : Name
  ctorConst    : Name
  rawProjConst : Name
  baseConst    : Name
  predExpr     : Expr

/-- Closed classification of a single kernel-verified Family 1 declaration target. -/
inductive RefinedTargetKind where
  | hashableInst (instName : InstanceNameSpec)
  | lawfulHashableInst (instName : InstanceNameSpec)
  | ordInst (instName : InstanceNameSpec)
  | byteArrayDecEqInst (instName : InstanceNameSpec)
  | refinedParse (paramName : Name) (errTypeExpr : Expr) (errValExpr : Expr)
  | parseSelfThm (parseFn : Name) (paramName : Name) (paramBinder : BinderInfo)
      (simpAttr : SimpAttrPresence)
  | parseOkValThm (parseFn : Name) (bName : Name) (bBinder : BinderInfo)
      (wName : Name) (wBinder : BinderInfo) (hName : Name) (simpAttr : SimpAttrPresence)

/-- Closed Family 1 candidate carrying its resolved kernel `Lean.Name`, verified
    `RefinedTargetKind`, enclosing namespace, target wrapper, and exact `ByteSpan` from a
    real `ParsedCommand`. -/
structure RefinedTarget where
  declConst   : Name
  enclosingNs : Name
  span        : ByteSpan
  wrapper     : RefinedWrapperKernel
  kind        : RefinedTargetKind

/-! ### Section 2: Kernel Wrapper Extraction (Direct from `ConstructorVal.type`) -/

private def moduleInductivesForRefined (env : Environment) (modName : String) :
    List InductiveVal :=
  let fromMod := moduleInductiveVals env modName
  if !fromMod.isEmpty then fromMod
  else
    env.constants.map₂.foldl (init := []) fun acc nm ci =>
      match ci with
      | .inductInfo iv =>
        if nm.isInternal || nm.hasMacroScopes || isPrivateName nm then acc else iv :: acc
      | _ => acc

private def detectWrapperKernel? (env : Environment) (iv : InductiveVal) :
    Option (Except SopSkipReason RefinedWrapperKernel) := do
  let .flat np := classifyInductiveIndexStatus iv | none
  guard (np.val == 0)
  let [ctorNm] := iv.ctors | none
  let some (.ctorInfo cv) := env.find? ctorNm | none
  guard (cv.numFields == 2)
  let some (.forallE f0Name f0Ty (.forallE f1Name f1Ty _ _) _) := stripForalls cv.numParams cv.type | none
  guard (!isPropExpr env f0Ty && isPropExpr env f1Ty)
  let nmNe := NonEmptyText.ofOr "<wrapper>" iv.name.toString
  match (peelMData f0Ty).constName? with
  | none => some (.error (.nonMatchingShape nmNe))
  | some baseConst =>
    let cleanF0 := if f0Name.isAnonymous || f0Name.hasMacroScopes then `x else f0Name
    let projCand := iv.name ++ cleanF0
    let privCand := mkPrivateName env projCand
    let rawProjConst :=
      if (env.find? projCand).isSome then projCand
      else if (env.find? privCand).isSome then privCand
      else projCand
    some (.ok {
      info := {
        wrapperName   := nmNe
        ctorName      := NonEmptyText.ofOr "mk" ctorNm.toString
        rawFieldName  := NonEmptyText.ofOr "raw" cleanF0.toString
        predFieldName := NonEmptyText.ofOr "valid" f1Name.toString
        baseTypeName  := NonEmptyText.ofOr "Base" baseConst.toString
        numParams     := np
        indexStatus   := .flat np
      }
      wrapperConst := iv.name
      ctorConst    := ctorNm
      rawProjConst := rawProjConst
      baseConst    := baseConst
      predExpr     := Expr.lam cleanF0 f0Ty f1Ty .default
    })

/-- Extract all flat nominal refined wrappers in `modName` directly from `InductiveVal` and
    `ConstructorVal.type`, including the kernel predicate `Expr` (`Expr.lam f0Name f0Ty f1Ty .default`). -/
def detectRefinedWrappersKernel (env : Environment) (modName : String) :
    List RefinedWrapperKernel × List SopSkipReason :=
  (moduleInductivesForRefined env modName).foldl (init := ([], [])) fun (wrappers, skips) iv =>
    match detectWrapperKernel? env iv with
    | some (.ok wk)    => (wk :: wrappers, skips)
    | some (.error sk) => (wrappers, sk :: skips)
    | none             => (wrappers, skips)

/-! ### Section 3: Exact `ParsedCommand` <-> `ConstantInfo` Resolution -/

private def stxNodeChild? (stx : Lean.Syntax) (kind : Name) (idx : Nat) : Option Lean.Syntax :=
  match stx with
  | .node _ k args => if k == kind then args[idx]? else none
  | _ => none

/-- True iff `stx` is a `Lean.Parser.Command.declaration` whose inner node is
    `Lean.Parser.Command.instance`. -/
def isInstanceDeclSyntax (stx : Lean.Syntax) : Bool :=
  match stxNodeChild? stx ``Lean.Parser.Command.declaration 1 with
  | some (.node _ innerKind _) => innerKind == ``Lean.Parser.Command.instance
  | _ => false

/-- Extract explicit instance name from `Lean.Parser.Command.instance` (`args[3]` `optDeclId`),
    returning `.unnamed` for anonymous `instance : ...` commands. -/
private def instanceDeclNameSpec (stx : Lean.Syntax) : InstanceNameSpec :=
  let nm? : Option Name := do
    let inst ← stxNodeChild? stx ``Lean.Parser.Command.declaration 1
    let opt ← stxNodeChild? inst ``Lean.Parser.Command.instance 3
    let declId ← stxNodeChild? opt `null 0
    let .ident _ _ nm _ ← stxNodeChild? declId ``Lean.Parser.Command.declId 0 | none
    some nm
  match nm? with | some nm => .named (NonEmptyText.ofOr "_" nm.toString) | none => .unnamed

/-- Pure structural check whether a `Lean.Parser.Command.declaration` carries `@[simp]` in its
    `Lean.Parser.Term.attributes` modifier syntax. -/
private def syntaxHasSimpAttr (stx : Lean.Syntax) : Bool :=
  let found? : Option Unit := do
    let mods ← stxNodeChild? stx ``Lean.Parser.Command.declaration 0
    let .node _ `null attrWrapper ← stxNodeChild? mods ``Lean.Parser.Command.declModifiers 1 | none
    guard <| attrWrapper.any fun aw =>
      match stxNodeChild? aw ``Lean.Parser.Term.attributes 1 with
      | some (.node _ `null attrList) =>
        attrList.any fun ai =>
          match stxNodeChild? ai ``Lean.Parser.Term.attrInstance 1 with
          | some (.node _ ak _) => ak == ``Lean.Parser.Attr.simp
          | _ => false
      | _ => false
  found?.isSome

private def declRangesPure (env : Environment) (nm : Name) : Option DeclarationRanges :=
  Lean.declRangeExt.find? env nm <|>
    Lean.declRangeExt.find? env nm Lean.declRangeExt.toEnvExtension.asyncMode .server

private def moduleConstsForRefined (env : Environment) (modName : String) :
    Std.HashMap Name ConstantInfo :=
  let fromMod := moduleConstsFromEnv env modName
  if !fromMod.isEmpty then fromMod
  else
    env.constants.map₂.foldl (init := {}) fun m nm ci =>
      if nm.isInternal || nm.hasMacroScopes ||
         AspergillusV2.TypeDoctrine.isStructuralAuxDecl env nm then m
      else m.insert nm ci

private def moduleSimpNames (env : Environment) (modName : String) : Std.HashSet Name :=
  match env.header.moduleNames.findIdx? (fun mn => mn.toString == modName) with
  | some idx =>
    (Lean.Meta.simpExtension.ext.getModuleEntries env idx).foldl (init := {}) fun acc se =>
      let entry := match se with | .global e => e | .scoped _ e => e
      match entry with
      | .thm t => match t.origin with | .decl nm _ _ => acc.insert nm | _ => acc
      | _ => acc
  | none => {}

/-- Resolve every named declaration command and `instance` command in `cmds` 1-to-1 against
    compiled `ConstantInfo` entries in `preEnv`, tracking the active namespace stack on
    `namespace`, `section`, and `end`. Any `instance` command that does not resolve to a unique
    `ConstantInfo` via `declRangeExt` mapped through `fileMap` is skipped cleanly. -/
def resolveRefinedCommands
    (env : Environment)
    (modName : String)
    (fileMap : Lean.FileMap)
    (cmds : List ParsedCommand) :
    List (ParsedCommand × Name × Name × ConstantInfo) :=
  let modConsts := moduleConstsForRefined env modName
  let byUserName : Std.HashMap Name (Name × ConstantInfo) :=
    modConsts.fold (init := {}) fun acc nm ci =>
      let u := userName nm
      if acc.contains u then acc else acc.insert u (nm, ci)
  let rangedConsts : List (Name × ConstantInfo × Nat × Nat) :=
    modConsts.fold (init := []) fun acc nm ci =>
      match declRangesPure env nm with
      | some dr =>
        (nm, ci, (fileMap.ofPosition dr.range.pos).byteIdx,
          (fileMap.ofPosition dr.range.endPos).byteIdx) :: acc
      | none => acc
  let resolveNamed (fullNm : Name) : Option (Name × ConstantInfo) :=
    match modConsts[fullNm]? with | some ci => some (fullNm, ci) | none => byUserName[fullNm]?
  let uniqueRange (p : Nat → Nat → Bool) : Option (Name × ConstantInfo) :=
    match rangedConsts.filter fun (_, _, rs, re) => p rs re with
    | [(nm, ci, _, _)] => some (nm, ci)
    | _ => none
  let resolveInstance (span : ByteSpan) : Option (Name × ConstantInfo) :=
    let s := span.startByte.val
    let e := span.endByte.val
    uniqueRange (fun rs re => rs == s && re == e) <|>
    uniqueRange (fun rs re => s ≤ rs && re ≤ e)
  let rec go (remaining : List ParsedCommand) (nsStack : List Name)
      (acc : List (ParsedCommand × Name × Name × ConstantInfo)) :
      List (ParsedCommand × Name × Name × ConstantInfo) :=
    match remaining with
    | [] => acc.reverse
    | cmd :: rest =>
      let curNs := match nsStack with | h :: _ => h | [] => .anonymous
      let k := cmd.stx.getKind
      let nextNsStack :=
        if k == ``Lean.Parser.Command.namespace then
          match (cmd.stx.getArgs[1]? : Option Lean.Syntax) with
          | some (.ident _ _ nm _) => (curNs ++ nm) :: nsStack
          | _ => nsStack
        else if k == ``Lean.Parser.Command.section then curNs :: nsStack
        else if k == ``Lean.Parser.Command.end then nsStack.drop 1
        else nsStack
      let resolved? :=
        match commandDeclName? cmd.stx with
        | some rawNm => resolveNamed (curNs ++ rawNm)
        | none => if isInstanceDeclSyntax cmd.stx then resolveInstance cmd.anchor.span else none
      let acc' := match resolved? with | some (constNm, ci) => (cmd, curNs, constNm, ci) :: acc | none => acc
      go rest nextNsStack acc'
  go cmds [] []

/-! ### Section 4: Shared `Expr` Helpers & Strict Kernel Classifiers -/

private def isConstExpr (e : Expr) (nm : Name) : Bool :=
  (peelMData e).constName? == some nm

private def appConstArgs? (e : Expr) (nm : Name) : Option (List Expr) :=
  let e' := peelMData e
  if isConstExpr e'.getAppFn nm then some e'.getAppArgs.toList else none

private def eqAppArgs? (e : Expr) : Option (Expr × Expr) :=
  match appConstArgs? e ``Eq with
  | some [_, lhs, rhs] => some (lhs, rhs)
  | _ => none

private def exprReferencesLeaf (e : Expr) (leaf : String) : Bool :=
  e.getUsedConstants.any fun nm => lastNameComponent (userName nm) == leaf

private def isProtectedRefinedName (protectedNames : Std.HashSet String) (declConst : Name) : Bool :=
  protectedNames.contains declConst.toString ||
  protectedNames.contains (userName declConst).toString

/-- True iff `e` (peeling `mdata`) is projection 0 of `bvar idx` for wrapper `w`, accepting
    either `Expr.proj w.wrapperConst 0 (.bvar idx)` or `w.rawProjConst (.bvar idx)`. -/
private def isCarrierProjOfBVar (w : RefinedWrapperKernel) (idx : Nat) (e : Expr) : Bool :=
  match peelMData e with
  | .proj nm 0 inner => nm == w.wrapperConst && peelMData inner == .bvar idx
  | _ =>
    match appConstArgs? e w.rawProjConst with
    | some [arg] => peelMData arg == .bvar idx
    | _ => false

/-- Check whether `ci` is `Hashable.mk W (fun x => Hashable.hash B _ (proj_0 x))` not referencing `rHash`. -/
private def matchHashableInst (w : RefinedWrapperKernel) (ci : ConstantInfo) : Bool :=
  (do
    let .defnInfo dv := ci | none
    guard (!exprReferencesLeaf dv.value "rHash")
    let [wArg] ← appConstArgs? dv.type ``Hashable | none
    guard (isConstExpr wArg w.wrapperConst)
    let [_, fnArg] ← appConstArgs? dv.value ``Hashable.mk | none
    let .lam _ _ body _ := peelMData fnArg | none
    let [tyArg, _, valArg] ← appConstArgs? body ``Hashable.hash | none
    guard (isConstExpr tyArg w.baseConst && isCarrierProjOfBVar w 0 valArg)
    some ()).isSome

/-- Check whether `ci` is a `LawfulHashable W` instance (`.defnInfo` or `.thmInfo`) not referencing `rLHash`. -/
private def matchLawfulHashableInst (w : RefinedWrapperKernel) (ci : ConstantInfo) : Bool :=
  (do
    let (ty, v) ← match ci with
      | .defnInfo dv => some (dv.type, dv.value)
      | .thmInfo tv  => some (tv.type, tv.value)
      | _ => none
    guard (!exprReferencesLeaf v "rLHash")
    let [wArg, _, _] ← appConstArgs? ty ``LawfulHashable | none
    guard (isConstExpr wArg w.wrapperConst)
    some ()).isSome

/-- Check whether `ci` is `Ord.mk W (fun a b => Ord.compare B _ (proj_0 a) (proj_0 b))` not referencing `rOrd`. -/
private def matchOrdInst (w : RefinedWrapperKernel) (ci : ConstantInfo) : Bool :=
  (do
    let .defnInfo dv := ci | none
    guard (!exprReferencesLeaf dv.value "rOrd")
    let [wArg] ← appConstArgs? dv.type ``Ord | none
    guard (isConstExpr wArg w.wrapperConst)
    let [_, fnArg] ← appConstArgs? dv.value ``Ord.mk | none
    let .lam _ _ b1 _ := peelMData fnArg | none
    let .lam _ _ body _ := peelMData b1 | none
    let [tyArg, _, lhsArg, rhsArg] ← appConstArgs? body ``Ord.compare | none
    guard (isConstExpr tyArg w.baseConst &&
      isCarrierProjOfBVar w 1 lhsArg && isCarrierProjOfBVar w 0 rhsArg)
    some ()).isSome

/-- Check whether `ci` is a `DecidableEq W` instance over `ByteArray` not referencing `rBaDecEq`. -/
private def matchByteArrayDecEqInst (w : RefinedWrapperKernel) (ci : ConstantInfo) : Bool :=
  (do
    guard (w.baseConst == ``ByteArray)
    let .defnInfo dv := ci | none
    guard (!exprReferencesLeaf dv.value "rBaDecEq")
    let [wArg] ← appConstArgs? dv.type ``DecidableEq | none
    guard (isConstExpr wArg w.wrapperConst)
    some ()).isSome

/-- Check whether `ci` is a single-`dite` refined parser `B → Except E W` not referencing `rParse`. -/
private def matchRefinedParse? (w : RefinedWrapperKernel) (ci : ConstantInfo) :
    Option (Name × Expr × Expr) := do
  let .defnInfo dv := ci | none
  guard (!exprReferencesLeaf dv.value "rParse")
  let .forallE tyParamNm domTy retTy _ := peelMData dv.type | none
  guard (isConstExpr domTy w.baseConst && !retTy.hasLooseBVars)
  let [errTy, wTy] ← appConstArgs? retTy ``Except | none
  guard (isConstExpr wTy w.wrapperConst)
  let .lam lamParamNm _ lamBody _ := peelMData dv.value | none
  let [_, _, _, thenBr, elseBr] ← appConstArgs? lamBody ``dite | none
  let .lam _ _ tBody _ := peelMData thenBr | none
  let [_, _, okVal] ← appConstArgs? tBody ``Except.ok | none
  let [argB, argH] ← appConstArgs? okVal w.ctorConst | none
  guard (peelMData argB == .bvar 1 && peelMData argH == .bvar 0)
  let .lam _ _ eBody _ := peelMData elseBr | none
  let [_, _, errVal] ← appConstArgs? eBody ``Except.error | none
  guard (!errVal.hasLooseBVars)
  let pNm :=
    if !tyParamNm.isAnonymous && !tyParamNm.hasMacroScopes then tyParamNm
    else if !lamParamNm.isAnonymous && !lamParamNm.hasMacroScopes then lamParamNm
    else `b
  some (pNm, errTy, errVal)

private def matchParseOkEq (parseFn : Name) (argPred : Expr → Bool) (e : Expr) : Bool :=
  (do
    let (lhs, rhs) ← eqAppArgs? e
    let [argE] ← appConstArgs? lhs parseFn | none
    let [_, _, v] ← appConstArgs? rhs ``Except.ok | none
    guard (argPred argE && peelMData v == Expr.bvar 0)
    some ()).isSome

/-- Check whether `ci` is a `.thmInfo` of type `∀ (x : W), fn (proj_0 x) = Except.ok x`. -/
private def matchParseSelfThm? (w : RefinedWrapperKernel) (parseFn : Name) (ci : ConstantInfo) :
    Option (Name × BinderInfo) := do
  let .thmInfo tv := ci | none
  let .forallE xNm xTy body biX := peelMData tv.type | none
  guard (isConstExpr xTy w.wrapperConst && matchParseOkEq parseFn (isCarrierProjOfBVar w 0) body)
  some (xNm, biX)

private def isAcceptableQuantBinder : BinderInfo → Bool
  | .default | .implicit | .strictImplicit => true
  | .instImplicit => false

/-- Check whether `ci` is a `.thmInfo` of type `∀ (b : B) (x : W), fn b = Except.ok x → proj_0 x = b`. -/
private def matchParseOkValThm? (w : RefinedWrapperKernel) (parseFn : Name) (ci : ConstantInfo) :
    Option (Name × BinderInfo × Name × BinderInfo × Name) := do
  let .thmInfo tv := ci | none
  let .forallE bNm bTy body1 biB := peelMData tv.type | none
  guard (isConstExpr bTy w.baseConst && isAcceptableQuantBinder biB)
  let .forallE xNm xTy body2 biX := peelMData body1 | none
  guard (isConstExpr xTy w.wrapperConst && isAcceptableQuantBinder biX)
  let .forallE hNm hTy conclTy .default := peelMData body2 | none
  guard (matchParseOkEq parseFn (fun argE => peelMData argE == .bvar 1) hTy)
  let (cLhs, cRhs) ← eqAppArgs? conclTy
  guard (isCarrierProjOfBVar w 1 cLhs && peelMData cRhs == .bvar 2)
  some (bNm, biB, xNm, biX, hNm)

/-- Classify all resolved commands in `modName` into kernel-verified `RefinedTarget` values.
    Pass 1 classifies instances and single-`dite` parsers; Pass 2 classifies roundtrip theorems
    strictly by kernel type against matched Pass 1 parsers. -/
def classifyRefinedTargets
    (env : Environment)
    (modName : String)
    (wrappers : List RefinedWrapperKernel)
    (resolvedCmds : List (ParsedCommand × Name × Name × ConstantInfo))
    (protectedNames : Std.HashSet String) :
    List RefinedTarget × List SopSkipReason :=
  let simpNames := moduleSimpNames env modName
  let recordTarget (ts : List RefinedTarget) (sks : List SopSkipReason)
      (cmd : ParsedCommand) (curNs constNm : Name) (w : RefinedWrapperKernel)
      (kind : RefinedTargetKind) : List RefinedTarget × List SopSkipReason :=
    if isProtectedRefinedName protectedNames constNm then
      (ts, .protectedDecl (NonEmptyText.ofOr "<decl>" constNm.toString) :: sks)
    else
      ({ declConst := constNm, enclosingNs := curNs, span := cmd.anchor.span,
         wrapper := w, kind := kind } :: ts, sks)
  let (pass1Rev, parseByWrapper, skips1Rev) :=
    resolvedCmds.foldl
      (init := (([] : List RefinedTarget), ([] : List (Name × Name × Name)), ([] : List SopSkipReason)))
      fun (ts, ps, sks) (cmd, curNs, constNm, ci) =>
        let isInst := isInstanceDeclSyntax cmd.stx
        let instSpec := instanceDeclNameSpec cmd.stx
        let matched? := wrappers.findSome? fun w =>
          if isInst && matchHashableInst w ci then some (w, RefinedTargetKind.hashableInst instSpec, none)
          else if isInst && matchLawfulHashableInst w ci then some (w, .lawfulHashableInst instSpec, none)
          else if isInst && matchOrdInst w ci then some (w, .ordInst instSpec, none)
          else if isInst && matchByteArrayDecEqInst w ci then some (w, .byteArrayDecEqInst instSpec, none)
          else if !isInst then
            (matchRefinedParse? w ci).map fun (pNm, errTy, errVal) =>
              (w, .refinedParse pNm errTy errVal, some (w.wrapperConst, constNm, curNs))
          else none
        match matched? with
        | none => (ts, ps, sks)
        | some (w, kind, newParse?) =>
          let (ts', sks') := recordTarget ts sks cmd curNs constNm w kind
          let ps' := match newParse? with
            | some p => if isProtectedRefinedName protectedNames constNm then ps else p :: ps
            | none => ps
          (ts', ps', sks')
  let (pass2Rev, skips2Rev) :=
    resolvedCmds.foldl (init := (([] : List RefinedTarget), skips1Rev))
      fun (ts, sks) (cmd, curNs, constNm, ci) =>
        let simpAttr : SimpAttrPresence :=
          if simpNames.contains constNm || syntaxHasSimpAttr cmd.stx then .withSimp else .plain
        let matched? := parseByWrapper.findSome? fun (wConst, parseFn, parseNs) => do
          guard (parseNs == curNs)
          let w ← wrappers.find? fun w => w.wrapperConst == wConst
          match matchParseSelfThm? w parseFn ci with
          | some (xNm, biX) => some (w, RefinedTargetKind.parseSelfThm parseFn xNm biX simpAttr)
          | none =>
            (matchParseOkValThm? w parseFn ci).map fun (bNm, biB, xNm, biX, hNm) =>
              (w, .parseOkValThm parseFn bNm biB xNm biX hNm simpAttr)
        match matched? with
        | none => (ts, sks)
        | some (w, kind) => recordTarget ts sks cmd curNs constNm w kind
  let allTargets := (pass1Rev.reverse ++ pass2Rev.reverse).mergeSort fun a b =>
    a.span.startByte.val ≤ b.span.startByte.val
  (allTargets, skips2Rev.reverse)

private def hasBeqInstInConsts (consts : Std.HashMap Name ConstantInfo) (tyName : String) : Bool :=
  consts.fold (init := false) fun ok _ ci =>
    ok || match ci with
    | .defnInfo dv =>
      match appConstArgs? dv.type ``BEq with
      | some [arg] => (peelMData arg).constName?.any (·.toString == tyName)
      | _ => false
    | _ => false

private def hasCodecEncodeInConsts (consts : Std.HashMap Name ConstantInfo) (tyName : String) :
    Bool :=
  consts.fold (init := false) fun ok _ ci =>
    ok || match ci with
    | .defnInfo dv =>
      match peelMData dv.type with
      | .forallE _ dom cod _ =>
        (peelMData dom).constName?.any (·.toString == tyName) && isConstExpr cod ``String
      | _ => false
    | _ => false

/-- Fast zero-elaboration check used by `Trampoline` and `TemperGenericSopOps` to detect
    whether `modName` may contain Family 1 (`SopRefinedEquiv`), Family 2 (`BeqSop`), or
    Family 3 (`CodecSop`) factoring candidates, inspecting `env` via kernel `Expr` classifiers. -/
def moduleHasGenericSopCandidates (env : Environment) (modName : String) : Bool :=
  let consts := moduleConstsForRefined env modName
  let hasRefined :=
    if moduleHasSopRefinedEquiv env modName then false
    else
      let (wrappers, _) := detectRefinedWrappersKernel env modName
      wrappers.length ≥ 2 &&
        consts.fold (init := false) fun acc _ ci =>
          acc || wrappers.any fun w =>
            matchHashableInst w ci ||
            matchLawfulHashableInst w ci ||
            matchOrdInst w ci ||
            matchByteArrayDecEqInst w ci ||
            (matchRefinedParse? w ci).isSome
  if hasRefined then true
  else
    let (flatCodes, _) := reflectFlatInductivesInModule env modName
    let multiCtor := flatCodes.filter fun c => c.ctors.length ≥ 2
    let hasBeq :=
      !moduleHasConstLeaf env modName "SopEquiv" &&
        (multiCtor.filter fun c => hasBeqInstInConsts consts c.typeName.raw).length ≥ 2
    let hasCodec :=
      !moduleHasConstLeaf env modName "EnumCodec" &&
        (multiCtor.filter fun c =>
          c.ctors.all (·.fields.isEmpty) && hasCodecEncodeInConsts consts c.typeName.raw).length ≥ 2
    hasBeq || hasCodec

/-! ### Section 5: Shell `Meta.ppExpr` Request Collection & Pure Edit Planning -/

/-- Collect `(keyName, currNamespace, expr)` pretty-printing requests for wrapper predicates,
    parser error types, and parser error values so the shell renders them via `Lean.Meta.ppExpr`. -/
def collectRefinedPpRequests
    (wrappers : List RefinedWrapperKernel)
    (targets : List RefinedTarget) :
    List (Name × Name × Expr) × List (Name × Name × Expr) × List (Name × Name × Expr) :=
  let predReqs := wrappers.map fun w => (w.wrapperConst, w.wrapperConst.getPrefix, w.predExpr)
  let (errTyReqs, errValReqs) :=
    targets.foldl (init := ([], [])) fun (tys, vals) t =>
      match t.kind with
      | .refinedParse _ errTy errVal =>
        ((t.declConst, t.enclosingNs, errTy) :: tys, (t.declConst, t.enclosingNs, errVal) :: vals)
      | _ => (tys, vals)
  (predReqs, errTyReqs.reverse, errValReqs.reverse)

private def refinedWrapperLeaf (w : RefinedWrapperInfo) : NonEmptyText :=
  NonEmptyText.ofOr "Wrapper" (sopLeafName w.wrapperName.raw)

private def localNameInNs (ns full : Name) : NonEmptyText :=
  NonEmptyText.ofOr "_"
    (if ns.isAnonymous then full.toString else (full.replacePrefix ns .anonymous).toString)

private def cleanBinderIdent (nm : Name) (fallback : NonEmptyText) : NonEmptyText :=
  if nm.isAnonymous || nm.hasMacroScopes then fallback
  else
    match NonEmptyText.parse nm.toString with
    | .ok s => if s.raw == "_" then fallback else s
    | .error _ => fallback

private def instanceVisibility (declConst : Name) : DeclVisibility :=
  if isPrivateName declConst then .privateDecl else .standard

private def declVisibility (env : Environment) (declConst : Name) : DeclVisibility :=
  if isPrivateName declConst then .privateDecl
  else if isProtected env declConst then .protectedDecl
  else .standard

private def renderClosedExpr? (ns : Name) (declConst : Name) (e : Expr)
    (renderedMap : Std.HashMap Name NonEmptyText) : Option NonEmptyText :=
  match renderedMap[declConst]? with
  | some ne => some ne
  | none =>
    match peelMData e with
    | .const nm _ => some (localNameInNs ns nm)
    | _ => (renderTypeExpr? e).map (NonEmptyText.ofOr "_")

private def mkRefinedIsoDefSrc (enclosingNs : Name) (w : RefinedWrapperKernel)
    (predExpr? : Option NonEmptyText) : NonEmptyText :=
  let wLocal := localNameInNs enclosingNs w.wrapperConst
  let baseLocal := localNameInNs enclosingNs w.baseConst
  let ctorLocal := localNameInNs enclosingNs (userName w.ctorConst)
  let rawLeaf := sopLeafName w.info.rawFieldName.raw
  let predLeaf := sopLeafName w.info.predFieldName.raw
  let isoNm := refinedIsoSymbol (refinedWrapperLeaf w.info)
  NonEmptyText.prependLiteral "private def " <|
    match predExpr? with
    | some p =>
      s!"{isoNm} : SopRefinedEquiv {wLocal} {baseLocal} ({p}) := ⟨(·.{rawLeaf}), (·.{predLeaf}), {ctorLocal}, fun ⟨_,_⟩ => rfl, fun _ _ => rfl⟩"
    | none =>
      s!"{isoNm} : SopRefinedEquiv {wLocal} {baseLocal} := ⟨(·.{rawLeaf}), by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl⟩"

/-- Pure edit planner for Family 1 (`SopRefinedEquiv`). Consumes kernel-verified
    `RefinedTarget`s and `Meta.ppExpr`-rendered maps (`predTextMap`, `errTypeMap`, `errValMap`),
    enforces semantic coupling (`LawfulHashable` requires `Hashable`; roundtrip theorems require
    their parser), and selects the strictly byte-shrinking edit set across ≥ 2 wrappers. -/
def planRefinedWrapperEdits
    (env : Environment)
    (modName : String)
    (wrappers : List RefinedWrapperKernel)
    (targets : List RefinedTarget)
    (predTextMap : Std.HashMap Name NonEmptyText)
    (errTypeMap : Std.HashMap Name NonEmptyText)
    (errValMap : Std.HashMap Name NonEmptyText) :
    List SopCandidateEdit × List SopSkipReason :=
  if wrappers.length < 2 then
    ([], if wrappers.isEmpty then [] else [.insufficientGroupSize (FiniteCount.saturate wrappers.length)])
  else if moduleHasSopRefinedEquiv env modName then
    ([], wrappers.map fun w => .alreadyFactored w.info.wrapperName)
  else
    let parseErrRendered : Std.HashMap Name NonEmptyText :=
      targets.foldl (init := {}) fun m t =>
        match t.kind with
        | .refinedParse _ _ errVal =>
          match renderClosedExpr? t.enclosingNs t.declConst errVal errValMap with
          | some s => m.insert t.declConst s
          | none => m
        | _ => m
    let rendered : List (RefinedTarget × SopCandidateEdit) :=
      targets.filterMap fun t =>
        let w := t.wrapper
        let leaf := refinedWrapperLeaf w.info
        let wLocal := localNameInNs t.enclosingNs w.wrapperConst
        let baseLocal := localNameInNs t.enclosingNs w.baseConst
        let declLocal := localNameInNs t.enclosingNs (userName t.declConst)
        let rawField := NonEmptyText.ofOr "raw" (sopLeafName w.info.rawFieldName.raw)
        let instHeader (spec : InstanceNameSpec) : InstanceHeader :=
          { visibility := instanceVisibility t.declConst, nameSpec := spec }
        let thmHeader (simpAttr : SimpAttrPresence) : TheoremHeader :=
          { simpAttr, visibility := declVisibility env t.declConst, thmName := declLocal }
        let mkCand (form : RefinedEditForm) (needs : List RefinedHelperNeed) :
            Option (RefinedTarget × SopCandidateEdit) :=
          match SopRewriteEdit.ofForm (NonEmptyText.ofOr "<decl>" t.declConst.toString) t.span
              .refinedWrapper .none form with
          | .ok edit =>
            some (t, {
              edit
              enclosingNs := NonEmptyText.ofOr "<root>" t.enclosingNs.toString
              needs       := needs
              wrapperName := w.info.wrapperName
              indexStatus := w.info.indexStatus
            })
          | .error _ => none
        match t.kind with
        | .hashableInst spec =>
          mkCand (.hashableInst leaf (instHeader spec) wLocal) [.hashable]
        | .lawfulHashableInst spec =>
          mkCand (.lawfulHashableInst leaf (instHeader spec) wLocal) [.hashable, .lawfulHashable]
        | .ordInst spec =>
          mkCand (.ordInst leaf (instHeader spec) wLocal) [.ord]
        | .byteArrayDecEqInst spec =>
          mkCand (.byteArrayDecEqInst leaf (instHeader spec) wLocal) [.byteArrayDecEq]
        | .refinedParse paramNm errTy _ =>
          match renderClosedExpr? t.enclosingNs t.declConst errTy errTypeMap, parseErrRendered[t.declConst]? with
          | some errTyText, some errVal =>
            mkCand (.refinedParse leaf (declVisibility env t.declConst) declLocal
              (cleanBinderIdent paramNm (NonEmptyText.ofLiteral "b")) baseLocal errTyText wLocal errVal)
              [.parseCombinator]
          | _, _ => none
        | .parseSelfThm parseFn paramNm biX simpAttr =>
          parseErrRendered[parseFn]?.bind fun errVal =>
            let x := cleanBinderIdent paramNm (NonEmptyText.ofLiteral "x")
            mkCand (.parseSelfThm leaf (thmHeader simpAttr) ⟨biX, x, wLocal⟩
              (localNameInNs t.enclosingNs (userName parseFn)) rawField errVal) [.parseCombinator]
        | .parseOkValThm parseFn bNm biB xNm biX hNm simpAttr =>
          parseErrRendered[parseFn]?.bind fun errVal =>
            let b := cleanBinderIdent bNm (NonEmptyText.ofLiteral "b")
            let xRaw := cleanBinderIdent xNm (NonEmptyText.ofLiteral "x")
            let x := if xRaw == b then NonEmptyText.ofLiteral "x" else xRaw
            let hRaw := cleanBinderIdent hNm (NonEmptyText.ofLiteral "h")
            let h := if hRaw == b || hRaw == x then NonEmptyText.ofLiteral "h" else hRaw
            mkCand (.parseOkValThm leaf (thmHeader simpAttr) ⟨biB, b, baseLocal⟩ ⟨biX, x, wLocal⟩ h
              (localNameInNs t.enclosingNs (userName parseFn)) rawField errVal) [.parseCombinator]
    let enforceCoupling (xs : List (RefinedTarget × SopCandidateEdit)) :
        List (RefinedTarget × SopCandidateEdit) :=
      let (hashWrappers, parseFns) :=
        xs.foldl (init := (({} : Std.HashSet Name), ({} : Std.HashSet Name))) fun (hs, ps) (t, _) =>
          match t.kind with
          | .hashableInst _   => (hs.insert t.wrapper.wrapperConst, ps)
          | .refinedParse ..  => (hs, ps.insert t.declConst)
          | _ => (hs, ps)
      xs.filter fun (t, _) =>
        match t.kind with
        | .lawfulHashableInst _ => hashWrappers.contains t.wrapper.wrapperConst
        | .parseSelfThm fn .. | .parseOkValThm fn .. => parseFns.contains fn
        | _ => true
    let prune (xs : List (RefinedTarget × SopCandidateEdit)) :=
      let curNeeds := (xs.flatMap fun (_, x) => x.needs).eraseDups
      let curLibSz := (refinedHelperLibSrc curNeeds).raw.utf8ByteSize
      enforceCoupling <| xs.filter fun (_, c) =>
        c.needs.all fun n =>
          let ns := xs.filter fun (_, x) => x.needs.contains n
          let remNeeds := ((xs.filter fun (_, x) => !x.needs.contains n).flatMap fun (_, x) => x.needs).eraseDups
          let marginalCost := curLibSz - (refinedHelperLibSrc remNeeds).raw.utf8ByteSize
          ns.foldl (fun a (_, x) => a + x.edit.span.len) 0 >
            ns.foldl (fun a (_, x) => a + x.edit.replacement.size) marginalCost
    let evalMode (useParse : Bool) (xs : List (RefinedTarget × SopCandidateEdit)) :
        List SopCandidateEdit × Nat :=
      let kept := wrappers.flatMap fun w =>
        match xs.filter fun (t, _) => t.wrapper.wrapperConst == w.wrapperConst with
        | [] => []
        | (firstT, firstC) :: rest =>
          let isoSrc? : Option NonEmptyText :=
            if useParse then
              (predTextMap[w.wrapperConst]?).map fun p => mkRefinedIsoDefSrc firstT.enclosingNs w (some p)
            else
              some (mkRefinedIsoDefSrc firstT.enclosingNs w none)
          match isoSrc? with
          | none => []
          | some isoSrc =>
            match SopRewriteEdit.ofForm firstC.edit.declName firstC.edit.span firstC.edit.family
                (.prepend isoSrc) firstC.edit.form with
            | .ok edit =>
              let ws' := { firstC with edit } :: rest.map Prod.snd
              if ws'.foldl (fun a c => a + c.edit.span.len) 0 >
                 ws'.foldl (fun a c => a + c.edit.replacement.size) 0 then ws'
              else []
            | .error _ => []
      let rem := kept.foldl (fun a c => a + c.edit.span.len) 0
      let ins := kept.foldl (fun a c => a + c.edit.replacement.size)
        (refinedHelperLibSrc ((kept.flatMap (·.needs)).eraseDups)).raw.utf8ByteSize
      if (kept.map (·.wrapperName.raw)).eraseDups.length ≥ 2 && rem > ins then (kept, rem - ins)
      else ([], 0)
    let selectMode (useParse : Bool) : List SopCandidateEdit :=
      let initItems := enforceCoupling <|
        if useParse then rendered else rendered.filter fun (_, c) => !c.needs.contains .parseCombinator
      let isValid (edits : List SopCandidateEdit) (sav : Nat) : Bool :=
        sav > 0 && (!useParse || edits.any (·.needs.contains .parseCombinator))
      let (fullEdits, fullSav) := evalMode useParse initItems
      if isValid fullEdits fullSav then fullEdits
      else
        let (prunedEdits, prunedSav) := evalMode useParse (prune (prune initItems))
        if isValid prunedEdits prunedSav then prunedEdits else []
    let withParse := selectMode true
    (if !withParse.isEmpty then withParse else selectMode false, [])

end AspergillusV2.Temper.GenericSop
