import Lean
import AspergillusV2.Temper.GenericSop
import AspergillusV2.Temper.GenericSop.CoreLib
import AspergillusV2.Temper.GenericSop.BeqLib
/-! Structural planner for datatype-generic `SopBeq` factoring (`AspergillusV2.Temper.GenericSop.BeqPlan`). -/
namespace AspergillusV2.Temper.GenericSop
open Lean AspergillusV2.Types.Values AspergillusV2.ShellSupport

private def stripMData : Expr → Expr | .mdata _ e => stripMData e | e => e
private def isConstNamed (e : Expr) (t : String) : Bool := match stripMData e with | .const nm _ => nm.toString == t | _ => false
private def codomainExpr : Expr → Expr | .forallE _ _ b _ => codomainExpr b | .mdata _ e => codomainExpr e | e => e
private def localDeclName (ns full : Name) : Name := if ns.isAnonymous then full else full.replacePrefix ns .anonymous
private def fmtBinder (bi : BinderInfo) (v ty : String) : String :=
  match bi with | .implicit => s!"\{{v} : {ty}}" | .strictImplicit => s!"⦃{v} : {ty}⦄" | .instImplicit => s!"[{v} : {ty}]" | .default => s!"({v} : {ty})"
private def matchEqOfBeq? (ty : Expr) (tStr : String) (beqNm : Name) : Option (BinderInfo × BinderInfo) := match ty with
  | .forallE _ a (.forallE _ b (.forallE _ h c _) biB) biA =>
    let hypOk := match stripMData h with | .app (.app (.app ef et) l) r => isConstNamed ef "Eq" && isConstNamed et "Bool" && isConstNamed r "Bool.true" && (match stripMData l with | .app (.app fn a1) a0 => (match stripMData fn with | .const nm _ => nm == beqNm | _ => false) && stripMData a1 == .bvar 1 && stripMData a0 == .bvar 0 | _ => false) | _ => false
    let conOk := match stripMData c with | .app (.app (.app ef et) a2) a1 => isConstNamed ef "Eq" && isConstNamed et tStr && stripMData a2 == .bvar 2 && stripMData a1 == .bvar 1 | _ => false
    if isConstNamed a tStr && isConstNamed b tStr && hypOk && conOk then some (biA, biB) else none
  | _ => none
private def lawfulBeqHeads (env : Environment) : Std.HashSet String :=
  let add (acc : Std.HashSet String × Std.HashSet String × Std.HashSet String) (nm : Name) := match env.find? nm with
    | none => acc | some ci => let c := codomainExpr ci.type; let fn := c.getAppFn; match c.getAppArgs[0]? with
      | none => acc | some arg => match (stripMData arg).getAppFn with | .const tn _ => let s := tn.toString; if fn.isConstOf ``LawfulBEq then (acc.1.insert s, acc.2.1, acc.2.2) else if fn.isConstOf ``DecidableEq then (acc.1, acc.2.1.insert s, acc.2.2) else if fn.isConstOf ``BEq then (acc.1, acc.2.1, acc.2.2.insert s) else acc | _ => acc
  let insts := Lean.Meta.instanceExtension.getState env
  let (l, d, b) := if !insts.instanceNames.isEmpty then insts.instanceNames.foldl (init := ({}, {}, {})) fun a nm _ => add a nm
    else (List.range env.header.moduleNames.size).foldl (init := ({}, {}, {})) fun a idx => (Lean.Meta.instanceExtension.ext.getModuleEntries env idx).foldl (init := a) fun a2 se => match (match se with | .global e => e | .scoped _ e => e).globalName? with | some nm => add a2 nm | none => a2
  d.fold (fun s k => if b.contains k then s else s.insert k) l

/-- Structurally plan datatype-generic `SopBeq` rewrites for flat inductives with ≥ 2 constructors. -/
def planSopBeqEdits (env : Environment) (codes : List SopInductiveCode) (cmdsWithNs : List (ParsedCommand × Name × Name))
    (protectedNames : Std.HashSet String) (fieldBeqMap : Std.HashMap String String) (isPrivateInst : Bool) : List SopCandidateEdit × List SopLibraryDecl :=
  let (lawful, defBeq) := (lawfulBeqHeads env, "⟨(· == ·), fun _ _ h => eq_of_beq h, fun _ => beq_self_eq_true _⟩")
  let resF (ty : String) : Option String := (fieldBeqMap[ty]?.orElse fun _ => fieldBeqMap[sopLeafName ty]?).orElse fun _ =>
    let ts := ((ty.replace "(" " ").replace ")" " ").splitOn " " |>.filter (!·.isEmpty)
    if !ts.isEmpty && ts.all fun t => t.all Char.isDigit || lawful.contains t then some defBeq else none
  let decls := cmdsWithNs.filterMap fun (cmd, ns, fn) =>
    if protectedNames.contains fn.toString || protectedNames.contains (AspergillusV2.KernelEnv.userName fn).toString || protectedNames.contains (sopLeafName fn.toString) then none
    else ((match env.find? fn with | some ci => some (fn, ci) | none => let p := mkPrivateName env fn; (env.find? p).map (p, ·)) : Option (Name × ConstantInfo)).map fun (rn, ci) => (cmd, ns, fn, rn, ci)
  let pairs := codes.filterMap fun code => (do
    match code.indexStatus with | .indexed _ => none | .flat _ => some ()
    guard (code.ctors.length ≥ 2)
    let (tStr, leaf) := (code.typeName.raw, sopLeafName code.typeName.raw)
    let cExprs ← code.ctors.mapM fun c => c.fields.mapM fun f => resF f.fieldTypeName.raw
    let bCands := decls.filter fun (_, _, _, _, ci) => match ci with | .defnInfo _ => (match ci.type with | .forallE _ a (.forallE _ b r _) _ => isConstNamed a tStr && isConstNamed b tStr && isConstNamed r "Bool" | _ => false) | _ => false
    let ((bCmd, bNs, bFull, bRes, _), (tCmd, tNs, tFull, tRes, _), (biA, biB)) ← bCands.findSome? fun bc => decls.findSome? fun tc => match tc.2.2.2.2 with | .thmInfo _ => (matchEqOfBeq? tc.2.2.2.2.type tStr bc.2.2.2.1).map (bc, tc, ·) | _ => none
    let bSb ← (SourceBytes.parse s!"{if isPrivateName bRes then "private " else ""}def {localDeclName bNs bFull} : {leaf} → {leaf} → Bool := sopEquiv_beq sopEquiv_{leaf} sopBeqAll_{leaf}".toUTF8).toOption
    let tSb ← (SourceBytes.parse s!"{if isPrivateName tRes then "private " else ""}theorem {localDeclName tNs tFull} {fmtBinder biA "a" leaf} {fmtBinder biB "b" leaf} (h : {localDeclName tNs bFull} a b = true) : a = b := sopEquiv_eq_of_beq sopEquiv_{leaf} sopBeqAll_{leaf} a b h".toUTF8).toOption
    let codeStr := "[" ++ String.intercalate ", " (code.ctors.map fun c => "[" ++ String.intercalate ", " (c.fields.map (·.fieldTypeName.raw)) ++ "]") ++ "]"
    let bAll := cExprs.foldr (fun fs a => s!"SopBeqAll.cons ({fs.foldr (fun e x => s!"SopNP.cons ({e}) ({x})") "SopNP.nil"}) ({a})") "SopBeqAll.nil"
    let bAllDecl : SopLibraryDecl := { symbolName := NonEmptyText.prependLiteral "sopBeqAll_" leaf, source := let b := s!"{leaf} : SopBeqAll {codeStr} := {bAll}\n"; if isPrivateInst then NonEmptyText.prependLiteral "private def sopBeqAll_" b else NonEmptyText.prependLiteral "def sopBeqAll_" b }
    let mkE (cmd : ParsedCommand) (ns fn : Name) (sb : SourceBytes) : SopCandidateEdit := { edit := { declName := NonEmptyText.ofOr "<decl>" fn.toString, span := cmd.anchor.span, replacement := sb, family := .flatInductiveLaws }, enclosingNs := NonEmptyText.ofOr "<root>" ns.toString, needs := [], wrapperName := code.typeName, indexStatus := code.indexStatus }
    some ([mkE bCmd bNs bFull bSb, mkE tCmd tNs tFull tSb], [renderSopEquivInstance isPrivateInst code, bAllDecl]) : Option _)
  (pairs.flatMap Prod.fst, pairs.flatMap Prod.snd)
end AspergillusV2.Temper.GenericSop
