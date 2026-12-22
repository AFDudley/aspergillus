import AspergillusV2.Types.Values
import AspergillusV2.Temper.GenericSop.Types

/-! Pure emitted `private structure SopRefinedEquiv` combinator library
    (`AspergillusV2.Temper.GenericSop.RefinedLib`). -/

namespace AspergillusV2.Temper.GenericSop

open AspergillusV2.Types.Values

/-- Closed flag recording which optional `SopRefinedEquiv` combinators a module plan uses. -/
inductive RefinedHelperNeed where
  | hashable
  | lawfulHashable
  | ord
  | byteArrayDecEq
  | parseCombinator
  deriving Repr, BEq, DecidableEq

/-- Minimal `private` `SopRefinedEquiv` combinator library containing only the combinators
    requested by `needs`, returned as a non-empty `SopLibraryDecl`. -/
def refinedHelperLibSrc (needs : List RefinedHelperNeed) : SopLibraryDecl :=
  let has (n : RefinedHelperNeed) := needs.contains n
  let (useP, pBind, pApp) := if has .parseCombinator then (true, " {P : B → Prop}", " P") else (false, "", "")
  let headerTail := if useP then "  toV  : T → B\n  okV  : ∀ x, P (toV x)\n  mkV  : ∀ b, P b → T\n  etaV : ∀ x, mkV (toV x) (okV x) = x\n  toMk : ∀ b h, toV (mkV b h) = b\n"
    else "  toV  : T → B\n  extV : ∀ {a b : T}, toV a = toV b → a = b\n"
  let hHash :=
    if has .hashable || has .lawfulHashable then
      s!"@[instance_reducible] private def rHash \{T B : Type}{pBind} [Hashable B] (e : SopRefinedEquiv T B{pApp}) : Hashable T := ⟨fun x => hash (e.toV x)⟩\n"
    else ""
  let hLawfulHash :=
    if has .lawfulHashable then
      s!"private theorem rLHash \{T B : Type}{pBind} [BEq T] [LawfulBEq T] [Hashable B] (e : SopRefinedEquiv T B{pApp}) : @LawfulHashable T _ (rHash e) := @LawfulHashable.mk T _ (rHash e) (fun _ _ h => congrArg (rHash e).hash (eq_of_beq h))\n"
    else ""
  let hOrd :=
    if has .ord then
      s!"@[instance_reducible] private def rOrd \{T B : Type}{pBind} [Ord B] (e : SopRefinedEquiv T B{pApp}) : Ord T := ⟨fun a b => compare (e.toV a) (e.toV b)⟩\n"
    else ""
  let hDecEq :=
    if has .byteArrayDecEq then
      let extProof := if useP then "by rw [← e.etaV a, ← e.etaV b]; simp [ByteArray.ext h]" else "e.extV (ByteArray.ext h)"
      s!"@[instance_reducible] private def rBaDecEq \{T : Type}{if useP then " {P : ByteArray → Prop}" else ""} (e : SopRefinedEquiv T ByteArray{pApp}) : DecidableEq T := fun a b => if h : (e.toV a).data = (e.toV b).data then isTrue ({extProof}) else isFalse fun he => h (congrArg (fun x => (e.toV x).data) he)\n"
    else ""
  let hParse :=
    if has .parseCombinator then
      "private def rParse {T B E : Type} {P : B → Prop} [DecidablePred P] (e : SopRefinedEquiv T B P) (err : E) (b : B) : Except E T := if h : P b then .ok (e.mkV b h) else .error err\n" ++
      "private theorem rParse_self {T B E : Type} {P : B → Prop} [DecidablePred P] (e : SopRefinedEquiv T B P) (err : E) (x : T) : rParse e err (e.toV x) = .ok x := by simp [rParse, e.okV x, e.etaV x]\n" ++
      "private theorem rParse_ok {T B E : Type} {P : B → Prop} [DecidablePred P] (e : SopRefinedEquiv T B P) (err : E) {b : B} {x : T} (h : rParse e err b = .ok x) : e.toV x = b := by unfold rParse at h; split at h <;> cases h; exact e.toMk _ _\n"
    else ""
  { symbolName := NonEmptyText.ofLiteral "rIso_"
    source := NonEmptyText.prependLiteral
      "private structure SopRefinedEquiv (T B : Type)"
      ((if useP then " (P : B → Prop)" else "") ++ " where\n" ++ headerTail ++ hHash ++ hLawfulHash ++ hOrd ++ hDecEq ++ hParse ++ "\n") }

end AspergillusV2.Temper.GenericSop
