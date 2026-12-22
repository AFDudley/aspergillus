import Lean
import AspergillusV2.Temper.GenericSop
import AspergillusV2.Temper.GenericSop.CoreLib
/-! Structural datatype-generic SOP codec triple discovery and edit planner (`AspergillusV2.Temper.GenericSop.CodecPlan`). -/
namespace AspergillusV2.Temper.GenericSop
open Lean AspergillusV2.Types.Values AspergillusV2.SyntaxPatch AspergillusV2.ShellSupport AspergillusV2.KernelEnv

/-- Structurally discovered non-protected `(encode, decode, roundtrip)` triple for a flat inductive. -/
structure SopCodecTriple where
  code : SopInductiveCode
  (encName decName rtName errEncTy errDecTy wireTy : NonEmptyText)
  (encSpan decSpan rtSpan : ByteSpan)
  enclosingNs : NonEmptyText
  deriving Repr, BEq, DecidableEq

private def renderTy? : Expr → Option String
  | .const nm _ => some nm.toString | .mdata _ e => renderTy? e
  | .app f a => do let fs ← renderTy? f; let as ← renderTy? a; some (if as.contains ' ' then s!"{fs} ({as})" else s!"{fs} {as}") | _ => none
private def exceptArgs? (e : Expr) : Option (String × String) :=
  let b := peelMData e; if b.getAppFn.constName? == some ``Except then match b.getAppArgs.toList with | [a, c] => do some (← renderTy? a, ← renderTy? c) | _ => none else none
private def eqAppOk (fn : Name) (ai oi : Nat) (e : Expr) : Bool :=
  let e := peelMData e; if e.getAppFn.constName? != some ``Eq then false else match e.getAppArgs.toList with
  | [_, lhs, rhs] => let (l, r) := (peelMData lhs, peelMData rhs); l.getAppFn.constName? == some fn && r.getAppFn.constName? == some ``Except.ok && (match l.getAppArgs.toList with | [a] => peelMData a == .bvar ai | _ => false) && (match r.getAppArgs.toList with | [_, _, v] => peelMData v == .bvar oi | _ => false)
  | _ => false
private def parenTy (s : String) : String := if s.contains ' ' then s!"({s})" else s
private def relNm (ns : Name) (s : String) : String := let p := ns.toString ++ "."; if !ns.isAnonymous && s.startsWith p then (s.drop p.length).toString else s
private def spanText (src : SourceBytes) (sp : ByteSpan) : String := if sp.endByte.val ≤ src.size then match String.fromUTF8? (src.raw.extract sp.startByte.val sp.endByte.val) with | some s => s | none => "" else ""
private def declPfx (env : Environment) (src : SourceBytes) (sp : ByteSpan) (nm : Name) : String := (if (spanText src sp).trimAsciiStart.toString.startsWith "@[simp]" then "@[simp] " else "") ++ (if isPrivateName nm then "private " else "") ++ (if isProtected env nm then "protected " else "")
private def renderCodecs (fMap : Std.HashMap String String) (ctors : List SopCtorSpec) : Option String := ctors.foldrM (init := "SopCodecs.nil") fun c acc => do
  let np ← c.fields.foldrM (init := "SopNP.nil") fun f a => do let ce ← fMap.get? f.fieldTypeName.raw <|> fMap.get? (sopLeafName f.fieldTypeName.raw); some s!"SopNP.cons {parenTy ce} ({a})"
  some s!"SopCodecs.cons ({np}) ({acc})"

/-- Structurally discover flat-inductive `(encode, decode, roundtrip)` triples and emit `SopEquiv`/`SopCodecs` decls + edits. -/
def planSopCodecEdits (env : Environment) (codes : List SopInductiveCode) (cmdsWithNs : List (ParsedCommand × Name × Name)) (src : SourceBytes) (protectedNames : Std.HashSet String) (wireOpsExpr : NonEmptyText) (fieldCodecMap : Std.HashMap String String) (isPrivateInst : Bool) : List SopCandidateEdit × List SopLibraryDecl :=
  let active := cmdsWithNs.filter fun (_, _, fn) => !(protectedNames.contains fn.toString || protectedNames.contains (userName fn).toString || protectedNames.contains (sopLeafName fn.toString))
  let results := codes.filterMap fun code => do
    guard (decide code.indexStatus.isFlat); let codecsExpr ← renderCodecs fieldCodecMap code.ctors
    let (t, encFn, decFn, rtFn, nsNm, biX, biW) ← active.findSome? fun (ec, eNs, eFn) => do
      guard (!AspergillusV2.Temper.Local.containsSubstring (spanText src ec.anchor.span) "sopEquiv_enc")
      let .forallE _ dom body _ := peelMData (← env.find? eFn).type | none
      guard (!body.hasLooseBVars && (← renderTy? dom) == code.typeName.raw); let (errE, wire) ← exceptArgs? body
      active.findSome? fun (dc, dNs, dFn) => do
        guard (dNs == eNs && dFn != eFn)
        let .forallE _ wDom dBody _ := peelMData (← env.find? dFn).type | none
        guard (!dBody.hasLooseBVars && (← renderTy? wDom) == wire); let (errD, retT) ← exceptArgs? dBody; guard (retT == code.typeName.raw)
        active.findSome? fun (rc, rNs, rFn) => do
          guard (rNs == eNs && rFn != eFn && rFn != dFn)
          let .forallE _ tTy (.forallE _ wTy (.forallE _ hypTy conclTy _) biW) biX := peelMData (← env.find? rFn).type | none
          guard ((← renderTy? tTy) == code.typeName.raw && (← renderTy? wTy) == wire && eqAppOk eFn 1 0 hypTy && eqAppOk dFn 1 2 conclTy)
          some (SopCodecTriple.mk code (NonEmptyText.ofOr "<enc>" eFn.toString) (NonEmptyText.ofOr "<dec>" dFn.toString) (NonEmptyText.ofOr "<rt>" rFn.toString) (NonEmptyText.ofOr "<E>" errE) (NonEmptyText.ofOr "<D>" errD) (NonEmptyText.ofOr "<W>" wire) ec.anchor.span dc.anchor.span rc.anchor.span (NonEmptyText.ofOr "<root>" eNs.toString), eFn, dFn, rFn, eNs, biX, biW)
    let (leaf, eTy, dTy, wTy) := (sopLeafName code.typeName.raw, relNm nsNm t.errEncTy.raw, relNm nsNm t.errDecTy.raw, relNm nsNm t.wireTy.raw)
    let codeStr := "[" ++ String.intercalate ", " (code.ctors.map fun c => "[" ++ String.intercalate ", " (c.fields.map (·.fieldTypeName.raw)) ++ "]") ++ "]"
    let cTail := s!"{leaf} : SopCodecs {parenTy eTy} {parenTy dTy} {parenTy wTy} {codeStr} :=\n  {codecsExpr}\n"
    let cDecl : SopLibraryDecl := ⟨NonEmptyText.prependLiteral "sopCodecs_" leaf, if isPrivateInst then NonEmptyText.prependLiteral "private def sopCodecs_" cTail else NonEmptyText.prependLiteral "def sopCodecs_" cTail⟩
    let (args, encR, decR, rtR) := (s!"{parenTy wireOpsExpr.raw} sopEquiv_{leaf} sopCodecs_{leaf}", relNm nsNm (userName encFn).toString, relNm nsNm (userName decFn).toString, relNm nsNm (userName rtFn).toString)
    let (xB, wB) := (if biX == .implicit then "{" ++ s!"x : {leaf}" ++ "}" else s!"(x : {leaf})", if biW == .implicit then "{" ++ s!"w : {wTy}" ++ "}" else s!"(w : {wTy})")
    let mkE (nm : NonEmptyText) (sp : ByteSpan) (s : String) := (SourceBytes.parse s.toUTF8).toOption.map fun sb => (⟨⟨nm, sp, sb, .taggedCodecRoundTrip⟩, t.enclosingNs, [], code.typeName, code.indexStatus⟩ : SopCandidateEdit)
    some ([← mkE t.encName t.encSpan s!"{declPfx env src t.encSpan encFn}def {encR} : {leaf} → Except {parenTy eTy} {parenTy wTy} :=\n  sopEquiv_enc {args}", ← mkE t.decName t.decSpan s!"{declPfx env src t.decSpan decFn}def {decR} : {wTy} → Except {parenTy dTy} {leaf} :=\n  sopEquiv_dec {args}", ← mkE t.rtName t.rtSpan s!"{declPfx env src t.rtSpan rtFn}theorem {rtR} {xB} {wB} (h : {encR} x = .ok w) : {decR} w = .ok x :=\n  sopEquiv_dec_enc {args} x w h"], [renderSopEquivInstance isPrivateInst code, cDecl])
  (results.flatMap Prod.fst, results.flatMap Prod.snd)
end AspergillusV2.Temper.GenericSop
