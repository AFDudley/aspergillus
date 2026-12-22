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

  Every candidate is a closed `RefinedTarget` carrying:
  - its resolved kernel `Lean.Name` from `preEnv`,
  - a `RefinedTargetKind` verified directly from `ConstantInfo.type` and `ConstantInfo.value?`,
  - an exact `ByteSpan` taken directly from a real `ParsedCommand`.

  Hard invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel.
  - Zero raw primitives (`String`, `Nat`, `Bool`, `Option`, `ByteArray`, ...) in any
    `structure` or `inductive` field.
  - Zero `!`, `getD`, `headD`, `getLastD`, `getDM`, `panic*`, or `outOfBounds`.
  - Zero raw source text scanning or fabricated commands.
  - Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AspergillusV2.Temper.GenericSop

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport
open AspergillusV2.Temper.Local

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- Closed `@[simp]` attribute status derived from `Lean.Meta.simpExtension` or attribute syntax. -/
inductive SimpAttrPresence where
  | plain
  | withSimp
  deriving Repr, BEq, DecidableEq

/-- Closed explicit/anonymous instance naming extracted from `Lean.Parser.Command.instance`. -/
inductive InstanceNameSpec where
  | unnamed
  | named (instName : Name)
  deriving Repr, BEq, DecidableEq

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

/-- Extract all flat nominal refined wrappers in `modName` directly from `InductiveVal` and
    `ConstructorVal.type`, including the kernel predicate `Expr` (`Expr.lam f0Name f0Ty f1Ty .default`). -/
def detectRefinedWrappersKernel (env : Environment) (modName : String) :
    List RefinedWrapperKernel × List SopSkipReason :=
  (moduleInductivesForRefined env modName).foldl (init := ([], [])) fun (wrappers, skips) iv =>
    let nmNe := NonEmptyText.ofOr "<wrapper>" iv.name.toString
    match classifyInductiveIndexStatus iv with
    | .indexed _ => (wrappers, skips)
    | .flat np =>
      if np.val != 0 then (wrappers, skips)
      else
        match iv.ctors with
        | [ctorNm] =>
          match env.find? ctorNm with
          | some (.ctorInfo cv) =>
            if cv.numFields != 2 then (wrappers, skips)
            else
              match stripForalls cv.numParams cv.type with
              | some (.forallE f0Name f0Ty (.forallE f1Name f1Ty _ _) _) =>
                if !isPropExpr env f0Ty && isPropExpr env f1Ty then
                  let f0Head := peelMData f0Ty
                  match f0Head.getAppFn with
                  | .const baseConst _ =>
                    if f0Head.getAppArgs.isEmpty then
                      let cleanF0 :=
                        if f0Name.isAnonymous || f0Name.hasMacroScopes then `x else f0Name
                      let projCand := iv.name ++ cleanF0
                      let rawProjConst :=
                        match env.find? projCand with
                        | some _ => projCand
                        | none =>
                          let privCand := mkPrivateName env projCand
                          match env.find? privCand with
                          | some _ => privCand
                          | none => projCand
                      let predExpr := Expr.lam cleanF0 f0Ty f1Ty .default
                      let info : RefinedWrapperInfo := {
                        wrapperName   := nmNe
                        ctorName      := NonEmptyText.ofOr "mk" ctorNm.toString
                        rawFieldName  := NonEmptyText.ofOr "raw" cleanF0.toString
                        predFieldName := NonEmptyText.ofOr "valid" f1Name.toString
                        baseTypeName  := NonEmptyText.ofOr "Base" baseConst.toString
                        numParams     := np
                        indexStatus   := .flat np
                      }
                      let wk : RefinedWrapperKernel := {
                        info         := info
                        wrapperConst := iv.name
                        ctorConst    := ctorNm
                        rawProjConst := rawProjConst
                        baseConst    := baseConst
                        predExpr     := predExpr
                      }
                      (wk :: wrappers, skips)
                    else (wrappers, .nonMatchingShape nmNe :: skips)
                  | _ => (wrappers, .nonMatchingShape nmNe :: skips)
                else (wrappers, skips)
              | _ => (wrappers, skips)
          | _ => (wrappers, skips)
        | _ => (wrappers, skips)

/-! ### Section 3: Exact `ParsedCommand` <-> `ConstantInfo` Resolution -/

/-- True iff `stx` is a `Lean.Parser.Command.declaration` whose inner node is
    `Lean.Parser.Command.instance`. -/
def isInstanceDeclSyntax (stx : Lean.Syntax) : Bool :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.declaration then
      match (args[1]? : Option Lean.Syntax) with
      | some (.node _ innerKind _) => innerKind == ``Lean.Parser.Command.instance
      | _ => false
    else false
  | _ => false

/-- Extract explicit instance name from `Lean.Parser.Command.instance` (`args[3]` `optDeclId`),
    returning `.unnamed` for anonymous `instance : ...` commands. -/
private def instanceDeclNameSpec (stx : Lean.Syntax) : InstanceNameSpec :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.declaration then
      match (args[1]? : Option Lean.Syntax) with
      | some (.node _ innerKind innerArgs) =>
        if innerKind == ``Lean.Parser.Command.instance then
          match (innerArgs[3]? : Option Lean.Syntax) with
          | some (.node _ `null optArgs) =>
            match (optArgs[0]? : Option Lean.Syntax) with
            | some (.node _ dKind dArgs) =>
              if dKind == ``Lean.Parser.Command.declId then
                match (dArgs[0]? : Option Lean.Syntax) with
                | some (.ident _ _ nm _) => .named nm
                | _ => .unnamed
              else .unnamed
            | _ => .unnamed
          | _ => .unnamed
        else .unnamed
      | _ => .unnamed
    else .unnamed
  | _ => .unnamed

/-- Pure structural check whether a `Lean.Parser.Command.declaration` carries `@[simp]` in its
    `Lean.Parser.Term.attributes` modifier syntax. -/
private def syntaxHasSimpAttr (stx : Lean.Syntax) : Bool :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.declaration then
      match (args[0]? : Option Lean.Syntax) with
      | some (.node _ modKind modArgs) =>
        if modKind == ``Lean.Parser.Command.declModifiers then
          match (modArgs[1]? : Option Lean.Syntax) with
          | some (.node _ `null attrWrapper) =>
            attrWrapper.any fun aw =>
              match aw with
              | .node _ aKind aArgs =>
                if aKind == ``Lean.Parser.Term.attributes then
                  match (aArgs[1]? : Option Lean.Syntax) with
                  | some (.node _ `null attrList) =>
                    attrList.any fun ai =>
                      match ai with
                      | .node _ aiKind aiArgs =>
                        if aiKind == ``Lean.Parser.Term.attrInstance then
                          match (aiArgs[1]? : Option Lean.Syntax) with
                          | some (.node _ ak _) => ak == ``Lean.Parser.Attr.simp
                          | _ => false
                        else false
                      | _ => false
                  | _ => false
                else false
              | _ => false
          | _ => false
        else false
      | _ => false
    else false
  | _ => false

/-- Pure lookup of declaration ranges in `env` (matching `Lean.findDeclarationRangesCore?`). -/
private def declRangesPure (env : Environment) (nm : Name) : Option DeclarationRanges :=
  Lean.declRangeExt.find? env nm <|>
    Lean.declRangeExt.find? env nm Lean.declRangeExt.toEnvExtension.asyncMode .server

/-- Extract all non-auxiliary constants of `modName` from `env` (supporting both `.olean`
    module data and in-process elaborated `map₂` constants). -/
private def moduleConstsForRefined (env : Environment) (modName : String) :
    Std.HashMap Name ConstantInfo :=
  let fromMod := moduleConstsFromEnv env modName
  if !fromMod.isEmpty then fromMod
  else
    env.constants.map₂.foldl (init := {}) fun m nm ci =>
      if nm.isInternal || nm.hasMacroScopes ||
         AspergillusV2.TypeDoctrine.isStructuralAuxDecl env nm then m
      else m.insert nm ci

/-- Collect all `@[simp]` theorem names declared in `modName` from `Lean.Meta.simpExtension`. -/
private def moduleSimpNames (env : Environment) (modName : String) : Std.HashSet Name :=
  match env.header.moduleNames.findIdx? (fun mn => mn.toString == modName) with
  | some idx =>
    (Lean.Meta.simpExtension.ext.getModuleEntries env idx).foldl (init := {}) fun acc se =>
      let entry := match se with | .global e => e | .scoped _ e => e
      match entry with
      | .thm t =>
        match t.origin with
        | .decl nm _ _ => acc.insert nm
        | _ => acc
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
        let rStart := (fileMap.ofPosition dr.range.pos).byteIdx
        let rEnd := (fileMap.ofPosition dr.range.endPos).byteIdx
        (nm, ci, rStart, rEnd) :: acc
      | none => acc
  let resolveNamed (fullNm : Name) : Option (Name × ConstantInfo) :=
    match modConsts[fullNm]? with
    | some ci => some (fullNm, ci)
    | none => byUserName[fullNm]?
  let resolveInstance (span : ByteSpan) : Option (Name × ConstantInfo) :=
    let s := span.startByte.val
    let e := span.endByte.val
    let exact := rangedConsts.filter fun (_, _, rs, re) => rs == s && re == e
    match exact with
    | [(nm, ci, _, _)] => some (nm, ci)
    | _ :: _ :: _ => none
    | [] =>
      let contained := rangedConsts.filter fun (_, _, rs, re) => s ≤ rs && re ≤ e
      match contained with
      | [(nm, ci, _, _)] => some (nm, ci)
      | _ => none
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
          | some (Lean.Syntax.ident _ _ nm _) => (curNs ++ nm) :: nsStack
          | _ => nsStack
        else if k == ``Lean.Parser.Command.section then
          curNs :: nsStack
        else if k == ``Lean.Parser.Command.end then
          nsStack.drop 1
        else nsStack
      let acc' :=
        match commandDeclName? cmd.stx with
        | some rawNm =>
          match resolveNamed (curNs ++ rawNm) with
          | some (constNm, ci) => (cmd, curNs, constNm, ci) :: acc
          | none => acc
        | none =>
          if isInstanceDeclSyntax cmd.stx then
            match resolveInstance cmd.anchor.span with
            | some (constNm, ci) => (cmd, curNs, constNm, ci) :: acc
            | none => acc
          else acc
      go rest nextNsStack acc'
  go cmds [] []

/-! ### Section 4: Strict Kernel `Expr` Classifiers -/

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
  | .app fn arg =>
    match peelMData fn with
    | .const nm _ => nm == w.rawProjConst && peelMData arg == .bvar idx
    | _ => false
  | _ => false

/-- Check whether `ci` is a semantic `Hashable W` projection instance:
    `Hashable.mk W (fun x => Hashable.hash B _ (proj_0 x))` not referencing `rHash`. -/
private def matchHashableInst (w : RefinedWrapperKernel) (ci : ConstantInfo) : Bool :=
  match ci with
  | .defnInfo dv =>
    let ty := peelMData dv.type
    let tyOk :=
      !ty.isForall &&
      ty.getAppFn.constName? == some ``Hashable &&
      match ty.getAppArgs.toList with
      | [wArg] => (peelMData wArg).constName? == some w.wrapperConst
      | _ => false
    if !tyOk || exprReferencesLeaf dv.value "rHash" then false
    else
      let v := peelMData dv.value
      if v.getAppFn.constName? != some ``Hashable.mk then false
      else
        match v.getAppArgs.toList with
        | [_, fnArg] =>
          match peelMData fnArg with
          | .lam _ _ body _ =>
            let b := peelMData body
            b.getAppFn.constName? == some ``Hashable.hash &&
            match b.getAppArgs.toList with
            | [tyArg, _, valArg] =>
              (peelMData tyArg).constName? == some w.baseConst &&
              isCarrierProjOfBVar w 0 valArg
            | _ => false
          | _ => false
        | _ => false
  | _ => false

/-- Check whether `ci` is a `LawfulHashable W` instance (`.defnInfo` or `.thmInfo`) not
    referencing `rLHash`. -/
private def matchLawfulHashableInst (w : RefinedWrapperKernel) (ci : ConstantInfo) : Bool :=
  let (ty, val?) :=
    match ci with
    | .defnInfo dv => (dv.type, some dv.value)
    | .thmInfo tv => (tv.type, some tv.value)
    | _ => (Expr.sort .zero, none)
  match val? with
  | none => false
  | some v =>
    let t := peelMData ty
    !t.isForall &&
    !exprReferencesLeaf v "rLHash" &&
    t.getAppFn.constName? == some ``LawfulHashable &&
    match t.getAppArgs.toList with
    | [wArg, _, _] => (peelMData wArg).constName? == some w.wrapperConst
    | _ => false

/-- Check whether `ci` is a semantic `Ord W` projection instance:
    `Ord.mk W (fun a b => Ord.compare B _ (proj_0 a) (proj_0 b))` not referencing `rOrd`. -/
private def matchOrdInst (w : RefinedWrapperKernel) (ci : ConstantInfo) : Bool :=
  match ci with
  | .defnInfo dv =>
    let ty := peelMData dv.type
    let tyOk :=
      !ty.isForall &&
      ty.getAppFn.constName? == some ``Ord &&
      match ty.getAppArgs.toList with
      | [wArg] => (peelMData wArg).constName? == some w.wrapperConst
      | _ => false
    if !tyOk || exprReferencesLeaf dv.value "rOrd" then false
    else
      let v := peelMData dv.value
      if v.getAppFn.constName? != some ``Ord.mk then false
      else
        match v.getAppArgs.toList with
        | [_, fnArg] =>
          match peelMData fnArg with
          | .lam _ _ b1 _ =>
            match peelMData b1 with
            | .lam _ _ body _ =>
              let b := peelMData body
              b.getAppFn.constName? == some ``Ord.compare &&
              match b.getAppArgs.toList with
              | [tyArg, _, lhsArg, rhsArg] =>
                (peelMData tyArg).constName? == some w.baseConst &&
                isCarrierProjOfBVar w 1 lhsArg &&
                isCarrierProjOfBVar w 0 rhsArg
              | _ => false
            | _ => false
          | _ => false
        | _ => false
  | _ => false

/-- Check whether `ci` is a `DecidableEq W` instance over `ByteArray` not referencing `rBaDecEq`. -/
private def matchByteArrayDecEqInst (w : RefinedWrapperKernel) (ci : ConstantInfo) : Bool :=
  if w.baseConst != ``ByteArray then false
  else
    match ci with
    | .defnInfo dv =>
      let ty := peelMData dv.type
      !ty.isForall &&
      !exprReferencesLeaf dv.value "rBaDecEq" &&
      ty.getAppFn.constName? == some ``DecidableEq &&
      match ty.getAppArgs.toList with
      | [wArg] => (peelMData wArg).constName? == some w.wrapperConst
      | _ => false
    | _ => false

/-- Check whether `ci` is a single-`dite` refined parser `B → Except E W`:
    `fun b => dite _ _ _ (fun h => Except.ok (W.mk b h)) (fun _ => Except.error err)`
    where `!err.hasLooseBVars` and `ci.value` does not reference `rParse`. -/
private def matchRefinedParse? (w : RefinedWrapperKernel) (ci : ConstantInfo) :
    Option (Name × Expr × Expr) :=
  match ci with
  | .defnInfo dv =>
    if exprReferencesLeaf dv.value "rParse" then none
    else
      match peelMData dv.type with
      | .forallE tyParamNm domTy retTy _ =>
        if (peelMData domTy).constName? != some w.baseConst || retTy.hasLooseBVars then none
        else
          let ret := peelMData retTy
          if ret.getAppFn.constName? != some ``Except then none
          else
            match ret.getAppArgs.toList with
            | [errTy, wTy] =>
              if (peelMData wTy).constName? != some w.wrapperConst then none
              else
                match peelMData dv.value with
                | .lam lamParamNm _ lamBody _ =>
                  let body := peelMData lamBody
                  if body.getAppFn.constName? != some ``dite then none
                  else
                    match body.getAppArgs.toList with
                    | [_, _, _, thenBr, elseBr] =>
                      let thenOk :=
                        match peelMData thenBr with
                        | .lam _ _ tBody _ =>
                          let tb := peelMData tBody
                          tb.getAppFn.constName? == some ``Except.ok &&
                          match tb.getAppArgs.toList with
                          | [_, _, okVal] =>
                            let ov := peelMData okVal
                            ov.getAppFn.constName? == some w.ctorConst &&
                            match ov.getAppArgs.toList with
                            | [argB, argH] =>
                              peelMData argB == .bvar 1 && peelMData argH == .bvar 0
                            | _ => false
                          | _ => false
                        | _ => false
                      let errVal? : Option Expr :=
                        match peelMData elseBr with
                        | .lam _ _ eBody _ =>
                          let eb := peelMData eBody
                          if eb.getAppFn.constName? == some ``Except.error then
                            match eb.getAppArgs.toList with
                            | [_, _, errExpr] =>
                              if !errExpr.hasLooseBVars then some errExpr else none
                            | _ => none
                          else none
                        | _ => none
                      if !thenOk then none
                      else
                        match errVal? with
                        | some errVal =>
                          let pNm :=
                            if !tyParamNm.isAnonymous && !tyParamNm.hasMacroScopes then tyParamNm
                            else if !lamParamNm.isAnonymous && !lamParamNm.hasMacroScopes then lamParamNm
                            else `b
                          some (pNm, errTy, errVal)
                        | none => none
                    | _ => none
                | _ => none
            | _ => none
      | _ => none
  | _ => none

/-- Check whether `ci` is a `.thmInfo` of kernel type `∀ (x : W), fn (proj_0 x) = Except.ok x`
    (with zero dependence on the theorem's name). -/
private def matchParseSelfThm? (w : RefinedWrapperKernel) (parseFn : Name) (ci : ConstantInfo) :
    Option (Name × BinderInfo) :=
  match ci with
  | .thmInfo tv =>
    match peelMData tv.type with
    | .forallE xNm xTy body biX =>
      if (peelMData xTy).constName? != some w.wrapperConst then none
      else
        let eqE := peelMData body
        if eqE.getAppFn.constName? != some ``Eq then none
        else
          match eqE.getAppArgs.toList with
          | [_, lhs, rhs] =>
            let lhsOk :=
              match peelMData lhs with
              | .app fnE argE =>
                (peelMData fnE).constName? == some parseFn &&
                isCarrierProjOfBVar w 0 argE
              | _ => false
            let rhsOk :=
              let r := peelMData rhs
              r.getAppFn.constName? == some ``Except.ok &&
              match r.getAppArgs.toList with
              | [_, _, v] => peelMData v == .bvar 0
              | _ => false
            if lhsOk && rhsOk then some (xNm, biX) else none
          | _ => none
    | _ => none
  | _ => none

private def isAcceptableQuantBinder : BinderInfo → Bool
  | .default | .implicit | .strictImplicit => true
  | .instImplicit => false

/-- Check whether `ci` is a `.thmInfo` of kernel type
    `∀ (b : B) (x : W), fn b = Except.ok x → proj_0 x = b`
    accepting explicit, implicit, or strict-implicit binders on `b` and `x`, with zero
    dependence on the theorem's name. -/
private def matchParseOkValThm? (w : RefinedWrapperKernel) (parseFn : Name) (ci : ConstantInfo) :
    Option (Name × BinderInfo × Name × BinderInfo × Name) :=
  match ci with
  | .thmInfo tv =>
    match peelMData tv.type with
    | .forallE bNm bTy body1 biB =>
      if (peelMData bTy).constName? != some w.baseConst || !isAcceptableQuantBinder biB then none
      else
        match peelMData body1 with
        | .forallE xNm xTy body2 biX =>
          if (peelMData xTy).constName? != some w.wrapperConst || !isAcceptableQuantBinder biX then none
          else
            match peelMData body2 with
            | .forallE hNm hTy conclTy biH =>
              if biH != .default then none
              else
                let hypOk :=
                  let he := peelMData hTy
                  he.getAppFn.constName? == some ``Eq &&
                  match he.getAppArgs.toList with
                  | [_, lhs, rhs] =>
                    let lhsOk :=
                      match peelMData lhs with
                      | .app fnE argE =>
                        (peelMData fnE).constName? == some parseFn &&
                        peelMData argE == .bvar 1
                      | _ => false
                    let rhsOk :=
                      let r := peelMData rhs
                      r.getAppFn.constName? == some ``Except.ok &&
                      match r.getAppArgs.toList with
                      | [_, _, v] => peelMData v == .bvar 0
                      | _ => false
                    lhsOk && rhsOk
                  | _ => false
                let conclOk :=
                  let ce := peelMData conclTy
                  ce.getAppFn.constName? == some ``Eq &&
                  match ce.getAppArgs.toList with
                  | [_, cLhs, cRhs] =>
                    isCarrierProjOfBVar w 1 cLhs && peelMData cRhs == .bvar 2
                  | _ => false
                if hypOk && conclOk then some (bNm, biB, xNm, biX, hNm) else none
            | _ => none
        | _ => none
    | _ => none
  | _ => none

/-- Classify all resolved commands in `modName` into kernel-verified `RefinedTarget` values.
    Two passes: Pass 1 classifies instances and single-`dite` parsers; Pass 2 classifies
    roundtrip theorems (`parseSelfThm`, `parseOkValThm`) against matched parsers with zero
    theorem-name dependence. -/
def classifyRefinedTargets
    (env : Environment)
    (modName : String)
    (wrappers : List RefinedWrapperKernel)
    (resolvedCmds : List (ParsedCommand × Name × Name × ConstantInfo))
    (protectedNames : Std.HashSet String) :
    List RefinedTarget × List SopSkipReason :=
  let simpNames := moduleSimpNames env modName
  -- Pass 1: instances and single-`dite` parsers.
  let (pass1Rev, parseByWrapper, skips1Rev) :=
    resolvedCmds.foldl
      (init := (([] : List RefinedTarget), ([] : List (Name × Name × Name)), ([] : List SopSkipReason)))
      fun (ts, ps, sks) (cmd, curNs, constNm, ci) =>
        let isInst := isInstanceDeclSyntax cmd.stx
        let instSpec := instanceDeclNameSpec cmd.stx
        let matched? : Option (RefinedWrapperKernel × RefinedTargetKind × Option (Name × Name × Name)) :=
          wrappers.findSome? fun w =>
            if isInst && matchHashableInst w ci then
              some (w, .hashableInst instSpec, none)
            else if isInst && matchLawfulHashableInst w ci then
              some (w, .lawfulHashableInst instSpec, none)
            else if isInst && matchOrdInst w ci then
              some (w, .ordInst instSpec, none)
            else if isInst && matchByteArrayDecEqInst w ci then
              some (w, .byteArrayDecEqInst instSpec, none)
            else if !isInst then
              match matchRefinedParse? w ci with
              | some (pNm, errTy, errVal) =>
                some (w, .refinedParse pNm errTy errVal, some (w.wrapperConst, constNm, curNs))
              | none => none
            else none
        match matched? with
        | none => (ts, ps, sks)
        | some (w, kind, newParse?) =>
          if isProtectedRefinedName protectedNames constNm then
            (ts, ps, .protectedDecl (NonEmptyText.ofOr "<decl>" constNm.toString) :: sks)
          else
            let t : RefinedTarget := {
              declConst   := constNm
              enclosingNs := curNs
              span        := cmd.anchor.span
              wrapper     := w
              kind        := kind
            }
            let ps' := match newParse? with | some p => p :: ps | none => ps
            (t :: ts, ps', sks)
  -- Pass 2: roundtrip theorems matched strictly by kernel type against Pass 1 parsers.
  let (pass2Rev, skips2Rev) :=
    resolvedCmds.foldl (init := (([] : List RefinedTarget), skips1Rev))
      fun (ts, sks) (cmd, curNs, constNm, ci) =>
        let simpAttr : SimpAttrPresence :=
          if simpNames.contains constNm || syntaxHasSimpAttr cmd.stx then .withSimp else .plain
        let matched? : Option (RefinedWrapperKernel × RefinedTargetKind) :=
          parseByWrapper.findSome? fun (wConst, parseFn, parseNs) =>
            if parseNs != curNs then none
            else
              match wrappers.find? (fun w => w.wrapperConst == wConst) with
              | none => none
              | some w =>
                match matchParseSelfThm? w parseFn ci with
                | some (xNm, biX) =>
                  some (w, .parseSelfThm parseFn xNm biX simpAttr)
                | none =>
                  match matchParseOkValThm? w parseFn ci with
                  | some (bNm, biB, xNm, biX, hNm) =>
                    some (w, .parseOkValThm parseFn bNm biB xNm biX hNm simpAttr)
                  | none => none
        match matched? with
        | none => (ts, sks)
        | some (w, kind) =>
          if isProtectedRefinedName protectedNames constNm then
            (ts, .protectedDecl (NonEmptyText.ofOr "<decl>" constNm.toString) :: sks)
          else
            let t : RefinedTarget := {
              declConst   := constNm
              enclosingNs := curNs
              span        := cmd.anchor.span
              wrapper     := w
              kind        := kind
            }
            (t :: ts, sks)
  let allTargets := (pass1Rev.reverse ++ pass2Rev.reverse).mergeSort fun a b =>
    a.span.startByte.val ≤ b.span.startByte.val
  (allTargets, skips2Rev.reverse)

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
        ((t.declConst, t.enclosingNs, errTy) :: tys,
         (t.declConst, t.enclosingNs, errVal) :: vals)
      | _ => (tys, vals)
  (predReqs, errTyReqs.reverse, errValReqs.reverse)

private def refinedIsoDefName (w : RefinedWrapperInfo) : String :=
  "rIso_" ++ sopLeafName w.wrapperName.raw

private def localNameInNs (ns full : Name) : String :=
  if ns.isAnonymous then full.toString else (full.replacePrefix ns .anonymous).toString

private def cleanBinderIdent (nm : Name) (fallback : String) : String :=
  if nm.isAnonymous || nm.hasMacroScopes then fallback
  else
    let s := nm.toString
    if s.isEmpty || s == "_" then fallback else s

private def fmtQuantBinder (bi : BinderInfo) (v ty : String) : String :=
  match bi with
  | .implicit       => "{" ++ s!"{v} : {ty}" ++ "}"
  | .strictImplicit => s!"⦃{v} : {ty}⦄"
  | .instImplicit   => s!"[{v} : {ty}]"
  | .default        => s!"({v} : {ty})"

private def visPrefixOf (env : Environment) (declConst : Name) : String :=
  (if isPrivateName declConst then "private " else "") ++
  (if isProtected env declConst then "protected " else "")

private def simpPrefixOf : SimpAttrPresence → String
  | .plain    => ""
  | .withSimp => "@[simp] "

private def instHeaderOf (declConst : Name) (spec : InstanceNameSpec) : String :=
  let priv := if isPrivateName declConst then "private " else ""
  match spec with
  | .unnamed  => s!"{priv}instance :"
  | .named nm => s!"{priv}instance {nm} :"

/-- Render a closed `Expr` structurally from a `Meta.ppExpr` map, falling back to local constant
    naming or `renderTypeExpr?`. -/
private def renderClosedExpr? (ns : Name) (declConst : Name) (e : Expr)
    (renderedMap : Std.HashMap Name NonEmptyText) : Option String :=
  match renderedMap[declConst]? with
  | some ne => some ne.raw
  | none =>
    match peelMData e with
    | .const nm _ => some (localNameInNs ns nm)
    | _ => renderTypeExpr? e

private def mkRefinedIsoDefSrc (enclosingNs : Name) (w : RefinedWrapperKernel)
    (predExpr? : Option String) : String :=
  let wLocal := localNameInNs enclosingNs w.wrapperConst
  let baseLocal := localNameInNs enclosingNs w.baseConst
  let ctorLocal := localNameInNs enclosingNs (userName w.ctorConst)
  let rawLeaf := sopLeafName w.info.rawFieldName.raw
  let predLeaf := sopLeafName w.info.predFieldName.raw
  let isoNm := refinedIsoDefName w.info
  match predExpr? with
  | some p =>
    s!"private def {isoNm} : SopRefinedEquiv {wLocal} {baseLocal} ({p}) := ⟨(·.{rawLeaf}), (·.{predLeaf}), {ctorLocal}, fun ⟨_,_⟩ => rfl, fun _ _ => rfl⟩"
  | none =>
    s!"private def {isoNm} : SopRefinedEquiv {wLocal} {baseLocal} := ⟨(·.{rawLeaf}), by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl⟩"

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
    -- Map each matched `refinedParse` constant to its rendered error value string.
    let parseErrRendered : Std.HashMap Name String :=
      targets.foldl (init := {}) fun m t =>
        match t.kind with
        | .refinedParse _ _ errVal =>
          match renderClosedExpr? t.enclosingNs t.declConst errVal errValMap with
          | some s => m.insert t.declConst s
          | none => m
        | _ => m
    -- Render each verified `RefinedTarget` into `(RefinedTarget × SopCandidateEdit)`.
    let rendered : List (RefinedTarget × SopCandidateEdit) :=
      targets.filterMap fun t =>
        let w := t.wrapper
        let isoNm := refinedIsoDefName w.info
        let wLocal := localNameInNs t.enclosingNs w.wrapperConst
        let baseLocal := localNameInNs t.enclosingNs w.baseConst
        let rawLeaf := sopLeafName w.info.rawFieldName.raw
        let nsNe := NonEmptyText.ofOr "<root>" t.enclosingNs.toString
        let declNe := NonEmptyText.ofOr "<decl>" t.declConst.toString
        let mkCand (rep : String) (needs : List RefinedHelperNeed) :
            Option (RefinedTarget × SopCandidateEdit) :=
          match SourceBytes.parse rep.toUTF8 with
          | .ok sb =>
            some (t, {
              edit        := { declName := declNe, span := t.span, replacement := sb, family := .refinedWrapper }
              enclosingNs := nsNe
              needs       := needs
              wrapperName := w.info.wrapperName
              indexStatus := w.info.indexStatus
            })
          | .error _ => none
        match t.kind with
        | .hashableInst spec =>
          mkCand s!"{instHeaderOf t.declConst spec} Hashable {wLocal} := rHash {isoNm}" [.hashable]
        | .lawfulHashableInst spec =>
          mkCand s!"{instHeaderOf t.declConst spec} LawfulHashable {wLocal} := rLHash {isoNm}" [.hashable, .lawfulHashable]
        | .ordInst spec =>
          mkCand s!"{instHeaderOf t.declConst spec} Ord {wLocal} := rOrd {isoNm}" [.ord]
        | .byteArrayDecEqInst spec =>
          mkCand s!"{instHeaderOf t.declConst spec} DecidableEq {wLocal} := rBaDecEq {isoNm}" [.byteArrayDecEq]
        | .refinedParse paramNm errTy _ =>
          match renderClosedExpr? t.enclosingNs t.declConst errTy errTypeMap, parseErrRendered[t.declConst]? with
          | some errTyStr, some errValStr =>
            let fnLocal := localNameInNs t.enclosingNs (userName t.declConst)
            let pStr := cleanBinderIdent paramNm "b"
            let vis := visPrefixOf env t.declConst
            mkCand s!"{vis}def {fnLocal} ({pStr} : {baseLocal}) : Except {sopParenTy errTyStr} {wLocal} := rParse {isoNm} {sopParenTy errValStr} {pStr}" [.parseCombinator]
          | _, _ => none
        | .parseSelfThm parseFn paramNm biX simpAttr =>
          match parseErrRendered[parseFn]? with
          | some errValStr =>
            let thmLocal := localNameInNs t.enclosingNs (userName t.declConst)
            let fnLocal := localNameInNs t.enclosingNs (userName parseFn)
            let pStr := cleanBinderIdent paramNm "x"
            let sPfx := simpPrefixOf simpAttr
            let vis := visPrefixOf env t.declConst
            mkCand s!"{sPfx}{vis}theorem {thmLocal} {fmtQuantBinder biX pStr wLocal} : {fnLocal} {pStr}.{rawLeaf} = .ok {pStr} := rParse_self {isoNm} {sopParenTy errValStr} {pStr}" [.parseCombinator]
          | none => none
        | .parseOkValThm parseFn bNm biB xNm biX hNm simpAttr =>
          match parseErrRendered[parseFn]? with
          | some errValStr =>
            let thmLocal := localNameInNs t.enclosingNs (userName t.declConst)
            let fnLocal := localNameInNs t.enclosingNs (userName parseFn)
            let bStr := cleanBinderIdent bNm "b"
            let xRaw := cleanBinderIdent xNm "x"
            let xStr := if xRaw == bStr then "x" else xRaw
            let hRaw := cleanBinderIdent hNm "h"
            let hStr := if hRaw == bStr || hRaw == xStr then "h" else hRaw
            let sPfx := simpPrefixOf simpAttr
            let vis := visPrefixOf env t.declConst
            mkCand s!"{sPfx}{vis}theorem {thmLocal} {fmtQuantBinder biB bStr baseLocal} {fmtQuantBinder biX xStr wLocal} ({hStr} : {fnLocal} {bStr} = .ok {xStr}) : {xStr}.{rawLeaf} = {bStr} := rParse_ok {isoNm} {sopParenTy errValStr} {hStr}" [.parseCombinator]
          | none => none
    -- Enforce coupling invariants:
    -- 1. `lawfulHashableInst` for wrapper `W` requires a retained `hashableInst` for `W`.
    -- 2. `parseSelfThm` / `parseOkValThm` for `parseFn` requires `parseFn` to be retained.
    let enforceCoupling (xs : List (RefinedTarget × SopCandidateEdit)) :
        List (RefinedTarget × SopCandidateEdit) :=
      let hashWrappers : Std.HashSet Name :=
        xs.foldl (init := {}) fun s (t, _) =>
          match t.kind with
          | .hashableInst _ => s.insert t.wrapper.wrapperConst
          | _ => s
      let parseFns : Std.HashSet Name :=
        xs.foldl (init := {}) fun s (t, _) =>
          match t.kind with
          | .refinedParse .. => s.insert t.declConst
          | _ => s
      xs.filter fun (t, _) =>
        match t.kind with
        | .lawfulHashableInst _ => hashWrappers.contains t.wrapper.wrapperConst
        | .parseSelfThm fn ..   => parseFns.contains fn
        | .parseOkValThm fn ..  => parseFns.contains fn
        | _ => true
    let selectMode (useParse : Bool) (applyPrune : Bool) : List SopCandidateEdit × Nat :=
      let initItems :=
        enforceCoupling (if useParse then rendered else rendered.filter fun (_, c) => !c.needs.contains .parseCombinator)
      let prune (xs : List (RefinedTarget × SopCandidateEdit)) :=
        let curNeeds := (xs.flatMap fun (_, x) => x.needs).eraseDups
        let curLibSz := (refinedHelperLibSrc curNeeds).source.raw.utf8ByteSize
        enforceCoupling <| xs.filter fun (_, c) =>
          c.needs.all fun n =>
            let ns := xs.filter fun (_, x) => x.needs.contains n
            let withoutN := xs.filter fun (_, x) => !x.needs.contains n
            let remNeeds := (withoutN.flatMap fun (_, x) => x.needs).eraseDups
            let marginalCost := curLibSz - (refinedHelperLibSrc remNeeds).source.raw.utf8ByteSize
            ns.foldl (fun a (_, x) => a + x.edit.span.len) 0 >
              ns.foldl (fun a (_, x) => a + x.edit.replacement.size) marginalCost
      let c1 := if applyPrune then prune (prune initItems) else initItems
      let kept := wrappers.flatMap fun w =>
        let ws := c1.filter fun (t, _) => t.wrapper.wrapperConst == w.wrapperConst
        match ws with
        | [] => []
        | (firstT, firstC) :: rest =>
          let isoSrc? : Option String :=
            if useParse then
              (predTextMap[w.wrapperConst]?).map fun p => mkRefinedIsoDefSrc firstT.enclosingNs w (some p.raw)
            else
              some (mkRefinedIsoDefSrc firstT.enclosingNs w none)
          match isoSrc? with
          | none => []
          | some isoSrc =>
            if !(ws.length ≥ 2 || ws.any (fun (_, c) => c.needs.contains .byteArrayDecEq)) then []
            else
              let firstRepStr :=
                match String.fromUTF8? firstC.edit.replacement.raw with
                | some s => s
                | none => ""
              match SourceBytes.parse (isoSrc ++ "\n\n" ++ firstRepStr).toUTF8 with
              | .ok sb =>
                let ws' := { firstC with edit := { firstC.edit with replacement := sb } } :: rest.map Prod.snd
                if ws'.foldl (fun a c => a + c.edit.span.len) 0 >
                   ws'.foldl (fun a c => a + c.edit.replacement.size) 0 then ws'
                else []
              | .error _ => []
      let rem := kept.foldl (fun a c => a + c.edit.span.len) 0
      let ins := kept.foldl (fun a c => a + c.edit.replacement.size)
        (refinedHelperLibSrc ((kept.flatMap (·.needs)).eraseDups)).source.raw.utf8ByteSize
      if (kept.map (·.wrapperName.raw)).eraseDups.length ≥ 2 && rem > ins then (kept, rem - ins)
      else ([], 0)
    -- Prefer the most complete strictly-shrinking factoring (preferring full `useParse` when it
    -- includes parse combinators and strictly shrinks, else pruned `useParse`, else instances-only).
    let (ePF, sPF) := selectMode true false
    let (ePP, sPP) := selectMode true true
    let (eNF, sNF) := selectMode false false
    let (eNP, sNP) := selectMode false true
    let chosen :=
      if sPF > 0 && ePF.any (·.needs.contains .parseCombinator) then ePF
      else if sPP > 0 && ePP.any (·.needs.contains .parseCombinator) then ePP
      else if sNF > 0 && eNF.length ≥ eNP.length then eNF
      else if sNP > 0 then eNP
      else []
    (chosen, [])

end AspergillusV2.Temper.GenericSop
