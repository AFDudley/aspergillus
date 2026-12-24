import AspergillusV2.Temper.GenericSop.RefinedPlan
namespace AspergillusV2.Temper.GenericSop
open Lean AspergillusV2.Types.Values AspergillusV2.KernelEnv AspergillusV2.SyntaxPatch ShellSupport
def planBeqSop (env : Environment) (m : String) (src : SourceBytes) (cst : Nat) (cs : List
    SopInductiveCode) (res : List (ParsedCommand × Name × Name × ConstantInfo)) (pr ex :
    Std.HashSet String) : List GenericSopPlan := if moduleHasConstLeaf env m "SopEquiv" then [] else
  let lib := NonEmptyText.prependLiteral "@[reducible] private def SopNP:List Type→Type|[]=>Unit|"
    <| "[A]=>A|A::s=>SopNP s×A\n@[reducible] private def SopNS:List (List Type)→Type|[]=>PEmpty|" ++
    "[x]=>SopNP x|x::r=>SopNP x⊕SopNS r\nprivate structure SopEquiv (T S:Type) where\n  el:∀{R:" ++
    "Type},(S→R)→T→R\n  of:S→T\n  law:∀ x,of (el id x)=x∧∀{R:Type}(f:S→R),el f x=f (el id x)\n" ++
    "@[instance_reducible] private def sBeq{T S:Type}[BEq S](e:SopEquiv T S):BEq T:=⟨fun a b=>" ++
    "e.el (fun s=>e.el (s==·) b) a⟩\nprivate theorem sEq{T S:Type}[BEq S][LawfulBEq S](e:" ++
    "SopEquiv T S){a b:T}(h:(sBeq e).beq a b=true):a=b:=(e.law a).1▸(e.law b).1▸congrArg e.of " ++
    "(eq_of_beq (((e.law b).2 _).symm.trans (((e.law a).2 _).symm.trans h)))\n\n"
  let ne := NonEmptyText.ofOr "x"
  let ic := ",".intercalate
  let sp := " ".intercalate
  let isTy (t : String) (e : Expr) : Bool := (peelMData e).constName?.any (·.toString == t)
  let rep (n : Nat) (s : String) : String := String.join (.replicate n s)
  let isEligible (n : Name) : Bool := !pr.contains s!"{n}" && !ex.contains s!"{n}"
  let visOf (n : Name) : DeclVisibility :=
    if isPrivateName n then .privateDecl
    else if isProtected env n then .protectedDecl else .standard
  let sn p s := match s.dropPrefix? p with | some t => t.toString | none => s
  let per := cs.filterMap fun c =>
    let t := c.typeName.raw
    if c.ctors.length < 2 then none else do
    let (bc, ns, bn, _) ← res.find? fun (cm, _, nm, ci) =>
      let e := peelMData ci.type
      isInstanceDeclSyntax cm.stx && isEligible nm && ci matches .defnInfo _ &&
        e.isAppOfArity ``BEq 1 && e.getAppArgs[0]?.any (isTy t)
    let p := s!"{ns}."
    let ds := c.ctors
    let lf := ne (sopLeafName t)
    let ty := sn p t
    let k := ds.length
    let ls := "\n  ".intercalate <|
      (List.range (k - 1)).map fun i => s!"let f{i+1} := f{i} ∘ .inr"
    let xss := ic <| ds.map fun d => s!"[{ic (d.fields.reverse.map (sn p ·.fieldTypeName.raw))}]"
    let toA := sp <| ds.zipIdx.map fun (d, i) =>
      let w b := if i + 1 == k then b else s!"(.inl {b})"
      let vs := (List.range d.fields.length).map (s!"v{·}")
      if vs.isEmpty then s!"(f{i} " ++ w "()" ++ ")"
      else s!"(fun {sp vs} => f{i} " ++ w ((vs.drop 1).foldl (s!"({·},{·})") "v0") ++ ")"
    let ofA := match (ds.map fun d => match sopLeafName d.ctorName.raw, d.fields.length with
      | l, 0 => s!"(fun _=>.{l})" | l, n+1 => rep n "(Function.uncurry " ++ s!".{l}" ++ rep n ")"
      ).reverse with | [] => "PEmpty.elim" | b::bs => bs.foldl (fun a x => s!"Sum.elim {x}<|{a}") b
    let iso := ne (s!"private def {refinedIsoSymbol lf} : SopEquiv {ty} (SopNS [{xss}]) :=\n" ++
      s!"  ⟨fun f0 x =>\n  {ls}\n  {ty}.casesOn x {toA},\n  {ofA},\n" ++
      "  fun x => by cases x <;> exact ⟨rfl, fun _ => rfl⟩⟩")
    let mkCand (nm : Name) (span : ByteSpan) (ih : IsoHeaderSlot) (form : RefinedEditForm) :=
      (SopRewriteEdit.ofForm (ne nm.toString) span .beqSop ih form).toOption.map
        (⟨·, ne ns.toString, [], c.typeName, c.indexStatus⟩)
    let tyText := ne ty
    let be ← mkCand bn bc.anchor.span (.prepend iso) (.beqSopInst lf (visOf bn) tyText)
    some <| be :: res.filterMap fun (cm, tns, tn, ci) => do
      let .forallE _ aT (.forallE _ bT (.forallE _ hT ret .default) bB) bA := peelMData ci.type
        | none
      let retApp := peelMData ret
      let #[eqTy, eqLhs, eqRhs] := retApp.getAppArgs | none
      guard (ci matches .thmInfo _ && tns == ns && !isInstanceDeclSyntax cm.stx && isEligible tn
        && [aT, bT].all (isTy t) && isTy "Eq" (peelMData hT).getAppFn
        && hT.getUsedConstants.contains ``BEq.beq && retApp.isAppOfArity ``Eq 3
        && isTy t eqTy && peelMData eqLhs == .bvar 2 && peelMData eqRhs == .bvar 1)
      let hd : TheoremHeader := ⟨.plain, visOf tn, ne (sn p (userName tn).toString)⟩
      let lhs : QuantBinder := ⟨bA, .ofLiteral "a", tyText⟩
      let rhs : QuantBinder := ⟨bB, .ofLiteral "b", tyText⟩
      mkCand tn cm.anchor.span .none (.beqSopEqOfBeqThm lf hd lhs rhs (.ofLiteral "h"))
  if per.length ≥ 2 then (assemblePlansForFamily .beqSop src cst per.flatten fun _ => lib).1 else []
