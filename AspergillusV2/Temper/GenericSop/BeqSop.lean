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
  let (ne, pm, isI, ic) := (NonEmptyText.ofOr "x", peelMData, isInstanceDeclSyntax, ",".intercalate)
  let isTy t e := (pm e).constName?.any (·.toString==t); let rep n s := String.join (.replicate n s)
  let (ok, sp) := (fun (n:Name) => !pr.contains s!"{n}" && !ex.contains s!"{n}", " ".intercalate)
  let v n := if isPrivateName n then "private " else if isProtected env n then "protected " else ""
  let sn p s := match s.dropPrefix? p with | some t => t.toString | none => s
  let per := cs.filterMap fun c => let t := c.typeName.raw; if c.ctors.length < 2 then none else do
    let (bc, ns, bn, _) ← res.find? fun (cm, _, nm, ci) => let e := pm ci.type; isI cm.stx && ok nm
      && ci matches .defnInfo _ && e.isAppOfArity ``BEq 1 && e.getAppArgs[0]?.any (isTy t)
    let (p, ds) := (s!"{ns}.", c.ctors); let (lf, ty, k) := (ne (sopLeafName t), sn p t, ds.length)
    let ls := "; ".intercalate <| (List.range (k - 1)).map fun i => s!"let f{i+1}:=f{i}∘.inr"
    let xss := ic <| ds.map fun d => s!"[{ic (d.fields.reverse.map (sn p ·.fieldTypeName.raw))}]"
    let toA := sp <| ds.zipIdx.map fun (d, i) => let w b := if i+1==k then b else s!"(.inl {b})";
      let vs := (List.range d.fields.length).map (s!"v{·}"); if vs.isEmpty then s!"(f{i} " ++ w "()"
      ++ ")" else s!"(fun {sp vs}=>f{i} " ++ w ((vs.drop 1).foldl (s!"({·},{·})") "v0") ++ ")"
    let ofA := match (ds.map fun d => match sopLeafName d.ctorName.raw, d.fields.length with
      | l, 0 => s!"(fun _=>.{l})" | l, n+1 => rep n "(Function.uncurry " ++ s!".{l}" ++ rep n ")"
      ).reverse with | [] => "PEmpty.elim" | b::bs => bs.foldl (fun a x => s!"Sum.elim {x}<|{a}") b
    let iso := ne (s!"private def {refinedIsoSymbol lf}:SopEquiv {ty} (SopNS [{xss}]):=" ++
      s!"⟨fun f0 x=>{ls};{ty}.casesOn x {toA},{ofA},fun x=>by cases x<;>exact ⟨rfl,fun _=>rfl⟩⟩")
    let mkC (nm : Name) sp ih sig a := (SopRewriteEdit.ofForm (ne nm.toString) sp .beqSop ih
      (.beqSop lf (ne sig) a)).toOption.map (⟨·, ne ns.toString, [], c.typeName, c.indexStatus⟩)
    let be ← mkC bn bc.anchor.span (.prepend iso) s!"{v bn}instance : BEq {ty}" .unnamed
    some <| be :: res.filterMap fun (cm, tns, tn, ci) => do
      let .forallE _ aT (.forallE _ bT (.forallE _ hT _ .default) bB) bA := pm ci.type | none
      guard (ci matches .thmInfo _ && tns == ns && !isI cm.stx && ok tn && [aT, bT].all (isTy t)
        && isTy "Eq" (pm hT).getAppFn && hT.getUsedConstants.contains ``BEq.beq)
      let q b x := if b == .implicit then "{"++x++":"++ty++"}" else "("++x++":"++ty++")"
      mkC tn cm.anchor.span .none (s!"{v tn}theorem {sn p (userName tn).toString} " ++ q bA "a" ++
        " " ++ q bB "b" ++ " (h:(a==b)=true):a=b") (.named (ne "h"))
  if per.length ≥ 2 then (assemblePlansForFamily .beqSop src cst per.flatten fun _ => lib).1 else []
