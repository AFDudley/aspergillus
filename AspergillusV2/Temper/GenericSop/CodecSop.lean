import AspergillusV2.Temper.GenericSop.RefinedPlan

/-!
  Pure flat nullary-enum tag-codec SOP factoring planner (`GenericSop.CodecSop`).

  Factors `>= 2` flat nullary-constructor enum types in a module carrying matching injective
  `(encode : T → String, decode : String → Option T, roundTrip : ∀ x, decode (encode x) = some x)`
  triples through a shared `EnumCodec` table helper with zero wildcards.
-/

namespace AspergillusV2.Temper.GenericSop

open Lean Types.Values KernelEnv SyntaxPatch ShellSupport

private def peelLam : Expr → Expr
  | .lam _ _ b _ | .mdata _ b => peelLam b
  | e => e

/-- Plan `EnumCodec` factoring for `>= 2` flat nullary-constructor enums in `m`. -/
def planCodecSop (env : Environment) (m : String) (src : SourceBytes) (cst : Nat)
    (cs : List SopInductiveCode) (res : List (ParsedCommand × Name × Name × ConstantInfo))
    (pr ex : Std.HashSet String) : List GenericSopPlan :=
  if moduleHasConstLeaf env m "EnumCodec" then [] else
  let lib := NonEmptyText.prependLiteral "private def EnumCodec "
    "{T} (e : T → String) (f : Nat → T) n :=
  (e, fun s => (List.range n).foldr (fun i r =>
    if h : s = e (f i) then Eq.ndrec_symm (motive := fun _ => Option T) (some (f i)) h else r)
    none)
private abbrev EnumCodec.rt {T} (c : (T → String) × (String → Option T)) x
    (h : c.2 (c.1 x) = some x := by cases x <;> rfl) := h

"
  let ne := NonEmptyText.ofOr "x"
  let vis n :=
    if isPrivateName n then .privateDecl
    else if isProtected env n then .protectedDecl else .standard
  let decls := res.filter fun (cm, _, nm, _) =>
    !isInstanceDeclSyntax cm.stx && !pr.contains nm.toString && !ex.contains nm.toString
  let per := cs.filterMap fun c => do
    let k := c.ctors.length
    guard (k ≥ 2 && c.ctors.all (·.fields.isEmpty))
    let (ec, ns, en, dom, tags) ← decls.findSome? fun (cm, ns, nm, ci) => do
      let .defnInfo edv := ci | none
      let .forallE _ (.const dom _) (.const ``String _) _ := peelMData edv.type | none
      guard (dom.toString == c.typeName.raw)
      let args := (peelLam edv.value).getAppArgs
      guard (args.size == 2 + k)
      let tags ← (args.toList.drop 2).mapM fun br =>
        match peelLam br with | .lit (.strVal s) => some s | _ => none
      guard (tags.eraseDups.length == k)
      some (cm, ns, nm, dom, tags)
    let domE := mkConst dom
    let (dc, dn) ← decls.findSome? fun (cm, dns, nm, ci) => do
      let .defnInfo ddv := ci | none
      let .forallE _ (.const ``String _) codT _ := peelMData ddv.type | none
      guard (dns == ns && codT == .app (.const ``Option [.zero]) domE)
      some (cm, nm)
    let (rc, rn) ← decls.findSome? fun (cm, rns, nm, ci) => do
      let .thmInfo rtv := ci | none
      let .forallE _ aT ret .default := peelMData rtv.type | none
      let #[_, lhs, rhs] := ret.getAppArgs | none
      guard (rns == ns && aT == domE && ret.getAppFn.isConstOf ``Eq &&
        lhs == .app (mkConst dn) (.app (mkConst en) (.bvar 0)) &&
        rhs == .app (.app (.const ``Option.some [.zero]) domE) (.bvar 0))
      some (cm, nm)
    let loc n :=
      let s := (userName n).toString
      ne <| match s.dropPrefix? s!"{ns}." with | some r => r.toString | none => s
    let lf := ne (sopLeafName c.typeName.raw)
    let ty := loc dom
    let iso := ne (s!"private def {refinedIsoSymbol lf} := EnumCodec " ++
      s!"({ty}.casesOn · {" ".intercalate (tags.map reprStr)}) {ty}.ofNat {k}")
    let mk nm (cm : ParsedCommand) (pre : Bool) f :=
      (SopRewriteEdit.ofForm (ne nm.toString) cm.anchor.span .codecSop
        (if pre then .prepend iso else .none) (f (vis nm) (loc nm))).toOption.map
        (⟨·, ne ns.toString, [], c.typeName, c.indexStatus⟩)
    let ef := Nat.ble ec.anchor.span.startByte.val dc.anchor.span.startByte.val
    some [
      ← mk en ec ef (.codecEncode lf),
      ← mk dn dc (!ef) (.codecDecode lf),
      ← mk rn rc false fun v n => .codecRoundTrip lf ⟨.plain, v, n⟩ (loc en) (loc dn)
    ]
  if per.length ≥ 2 then (assemblePlansForFamily .codecSop src cst per.flatten fun _ => lib).1
  else []

end AspergillusV2.Temper.GenericSop
