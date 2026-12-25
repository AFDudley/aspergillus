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
    "e.el (fun s=>e.el (s==·) b) a⟩\nprivate theorem sEq{T S:Type}[BEq T][BEq S][LawfulBEq S]" ++
    "(e:SopEquiv T S){a b:T}(h:(a==b)=true)(hb:∀ x y:T,(x==y)=(sBeq e).beq x y:=by\n" ++
    "  intro x y\n  first | rfl | (cases x <;> cases y <;> rfl)):a=b:=(e.law a).1▸" ++
    "(e.law b).1▸congrArg e.of (eq_of_beq (((e.law b).2 _).symm.trans " ++
    "(((e.law a).2 _).symm.trans ((hb a b).symm.trans h))))\n\n"
  let ne := NonEmptyText.ofOr "x"
  let ic := ",".intercalate
  let sp := " ".intercalate
  let isTy (t : String) (e : Expr) : Bool := (peelMData e).constName?.any (·.toString == t)
  let hasBeqTy (t : String) (ci : ConstantInfo) : Bool :=
    let e := peelMData ci.type
    ci matches .defnInfo _ && e.isAppOfArity ``BEq 1 && e.getAppArgs[0]?.any (isTy t)
  let modConsts := moduleConstsFromEnv env m
  let hasEnvBeq (t : String) : Bool :=
    modConsts.fold (init := false) (fun ok _ ci => ok || hasBeqTy t ci) ||
      env.constants.map₂.foldl (init := false) fun ok _ ci => ok || hasBeqTy t ci
  let rep (n : Nat) (s : String) : String := String.join (.replicate n s)
  let foldR (f : String → String → String) (d : String) (xs : List String) : String :=
    match xs.reverse with | [] => d | b :: bs => bs.foldl (fun a x => f x a) b
  let isEligible (n : Name) : Bool := !pr.contains s!"{n}" && !ex.contains s!"{n}"
  let visOf (n : Name) : DeclVisibility :=
    if isPrivateName n then .privateDecl
    else if isProtected env n then .protectedDecl else .standard
  let sn p s := match s.dropPrefix? p with | some t => t.toString | none => s
  let per := cs.filterMap fun c =>
    let t := c.typeName.raw
    if c.ctors.length < 2 then none else do
    let inst? := res.find? fun (cm, _, _, ci) => isInstanceDeclSyntax cm.stx && hasBeqTy t ci
    let thms := res.filterMap fun (cm, tns, tn, ci) => do
      let .forallE _ aT (.forallE _ bT (.forallE _ hT ret .default) bB) bA := peelMData ci.type
        | none
      let retApp := peelMData ret
      let #[eqTy, eqLhs, eqRhs] := retApp.getAppArgs | none
      guard (ci matches .thmInfo _ && !isInstanceDeclSyntax cm.stx && isEligible tn
        && [aT, bT].all (isTy t) && isTy "Eq" (peelMData hT).getAppFn
        && hT.getUsedConstants.contains ``BEq.beq && retApp.isAppOfArity ``Eq 3
        && isTy t eqTy && peelMData eqLhs == .bvar 2 && peelMData eqRhs == .bvar 1)
      some (cm, tns, tn, bA, bB)
    let ns ← match inst?, thms with
      | some (_, ns, bn, _), _ => if isEligible bn then some ns else none
      | none, (_, ns, _, _, _) :: _ => if hasEnvBeq t then some ns else none
      | none, [] => none
    let isDerived := inst?.isNone
    let p := s!"{ns}."
    let ds := c.ctors
    let lf := ne (sopLeafName t)
    let ty := sn p t
    let k := ds.length
    let ls := "\n  ".intercalate <|
      (List.range (k - 1)).map fun i => s!"let f{i+1} := f{i} ∘ .inr"
    let xss := ic <| ds.map fun d =>
      let fs := d.fields.map (sn p ·.fieldTypeName.raw)
      if isDerived && fs.length ≥ 3 then
        s!"[{foldR (fun x a => s!"{sopParenTy x} × {sopParenTy a}") "" fs}]"
      else s!"[{ic fs.reverse}]"
    let toA := sp <| ds.zipIdx.map fun (d, i) =>
      let w b := if i + 1 == k then b else s!"(.inl {b})"
      let vs := (List.range d.fields.length).map (s!"v{·}")
      let tup := if isDerived && vs.length ≥ 3 then foldR (s!"({·},{·})") "()" vs
        else (vs.drop 1).foldl (s!"({·},{·})") "v0"
      if vs.isEmpty then s!"(f{i} " ++ w "()" ++ ")"
      else s!"(fun {sp vs} => f{i} " ++ w tup ++ ")"
    let ofA := match (ds.map fun d => match sopLeafName d.ctorName.raw, d.fields.length with
      | l, 0 => s!"(fun _=>.{l})"
      | l, n + 1 =>
        let vs := (List.range (n + 1)).map (s!"v{·}")
        if isDerived && n + 1 ≥ 3 then s!"(fun {foldR (s!"({·},{·})") "()" vs} => .{l} {sp vs})"
        else rep n "(Function.uncurry " ++ s!".{l}" ++ rep n ")"
      ).reverse with | [] => "PEmpty.elim" | b::bs => bs.foldl (fun a x => s!"Sum.elim {x}<|{a}") b
    let iso := ne (s!"private def {refinedIsoSymbol lf} : SopEquiv {ty} (SopNS [{xss}]) :=\n" ++
      s!"  ⟨fun f0 x =>\n  {ls}\n  {ty}.casesOn x {toA},\n  {ofA},\n" ++
      "  fun x => by cases x <;> exact ⟨rfl, fun _ => rfl⟩⟩")
    let mkCand (nm : Name) (span : ByteSpan) (ih : IsoHeaderSlot) (form : RefinedEditForm) :=
      (SopRewriteEdit.ofForm (ne nm.toString) span .beqSop ih form).toOption.map
        (⟨·, ne ns.toString, [], c.typeName, c.indexStatus⟩)
    let tyText := ne ty
    let mkThm (ih : IsoHeaderSlot) (cm : ParsedCommand) (tn : Name) (bA bB : BinderInfo) :=
      let hd : TheoremHeader := ⟨.plain, visOf tn, ne (sn p (userName tn).toString)⟩
      mkCand tn cm.anchor.span ih (.beqSopEqOfBeqThm lf hd
        ⟨bA, .ofLiteral "a", tyText⟩ ⟨bB, .ofLiteral "b", tyText⟩ (.ofLiteral "h"))
    let restEdits (xs : List _) := xs.filterMap fun (cm, _, tn, bA, bB) => mkThm .none cm tn bA bB
    match inst?, thms.filter (·.2.1 == ns) with
    | some (bc, _, bn, _), ts =>
      (mkCand bn bc.anchor.span (.prepend iso) (.beqSopInst lf (visOf bn) tyText)).map
        (· :: restEdits ts)
    | none, (cm, _, tn, bA, bB) :: ts =>
      (mkThm (.prepend iso) cm tn bA bB).map (· :: restEdits ts)
    | none, [] => none
  if per.length ≥ 2 then (assemblePlansForFamily .beqSop src cst per.flatten fun _ => lib).1 else []
