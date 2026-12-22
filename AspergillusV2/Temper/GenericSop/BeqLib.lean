import AspergillusV2.Temper.GenericSop.Types
/-! Emitted datatype-generic SOP equality combinator library (`AspergillusV2.Temper.GenericSop.BeqLib`). -/
namespace AspergillusV2.Temper.GenericSop
open AspergillusV2.Types.Values

/-- Emit the datatype-generic `SopBeq` / `SopBeqAll` library built over `SopNP`/`SopNS`/`SopEquiv`. -/
def sopBeqLibDecl (isPrivate : Bool) : SopLibraryDecl :=
  let p := if isPrivate then "private " else ""
  let head :=
    if isPrivate then NonEmptyText.ofLiteral "private structure SopBeq (T : Type) where\n"
    else NonEmptyText.ofLiteral "structure SopBeq (T : Type) where\n"
  let body :=
    "  inst : BEq T\n  eq_of_eqb : ∀ a b, inst.beq a b = true → a = b\n  eqb_refl : ∀ a, inst.beq a a = true\n" ++
    s!"{p}inductive SopBeqAll : List (List Type) → Type 1 where\n" ++
    "  | nil : SopBeqAll []\n" ++
    "  | cons : {xs : List Type} → {xss : List (List Type)} → SopNP SopBeq xs → SopBeqAll xss → SopBeqAll (xs :: xss)\n" ++
    s!"{p}def sopNP_beq \{xs : List Type} : SopNP SopBeq xs → SopNP id xs → SopNP id xs → Bool\n" ++
    "  | .nil, .nil, .nil => true\n  | .cons c cs, .cons a as, .cons b bs => c.inst.beq a b && sopNP_beq cs as bs\n" ++
    s!"{p}theorem sopNP_eq_of_beq \{xs : List Type} : (cs : SopNP SopBeq xs) → (a b : SopNP id xs) → sopNP_beq cs a b = true → a = b\n" ++
    "  | .nil, .nil, .nil, _ => rfl\n" ++
    "  | .cons c cs, .cons a as, .cons b bs, h =>\n" ++
    "    have h' := Bool.and_eq_true_iff.mp h\n" ++
    "    congr (congrArg SopNP.cons (c.eq_of_eqb a b h'.1)) (sopNP_eq_of_beq cs as bs h'.2)\n" ++
    s!"{p}theorem sopNP_beq_refl \{xs : List Type} : (cs : SopNP SopBeq xs) → (a : SopNP id xs) → sopNP_beq cs a a = true\n" ++
    "  | .nil, .nil => rfl\n  | .cons c cs, .cons a as => Bool.and_eq_true_iff.mpr ⟨c.eqb_refl a, sopNP_beq_refl cs as⟩\n" ++
    s!"{p}def sopNS_beq \{xss : List (List Type)} : SopBeqAll xss → SopNS (SopNP id) xss → SopNS (SopNP id) xss → Bool\n" ++
    "  | .cons c _, .here a, .here b => sopNP_beq c a b\n  | .cons _ _, .here _, .there _ => false\n" ++
    "  | .cons _ _, .there _, .here _ => false\n  | .cons _ cs, .there a, .there b => sopNS_beq cs a b\n" ++
    s!"{p}theorem sopNS_eq_of_beq \{xss : List (List Type)} : (cs : SopBeqAll xss) → (a b : SopNS (SopNP id) xss) → sopNS_beq cs a b = true → a = b\n" ++
    "  | .cons c _, .here a, .here b, h => congrArg SopNS.here (sopNP_eq_of_beq c a b h)\n" ++
    "  | .cons _ _, .here _, .there _, h => Bool.noConfusion h\n  | .cons _ _, .there _, .here _, h => Bool.noConfusion h\n" ++
    "  | .cons _ cs, .there a, .there b, h => congrArg SopNS.there (sopNS_eq_of_beq cs a b h)\n" ++
    s!"{p}theorem sopNS_beq_refl \{xss : List (List Type)} : (cs : SopBeqAll xss) → (a : SopNS (SopNP id) xss) → sopNS_beq cs a a = true\n" ++
    "  | .cons c _, .here a => sopNP_beq_refl c a\n  | .cons _ cs, .there a => sopNS_beq_refl cs a\n" ++
    s!"{p}def sopEquiv_beq \{T : Type} \{code : List (List Type)} (e : SopEquiv T code) (cs : SopBeqAll code) (a b : T) : Bool := sopNS_beq cs (e.toRep a) (e.toRep b)\n" ++
    s!"{p}theorem sopEquiv_eq_of_beq \{T : Type} \{code : List (List Type)} (e : SopEquiv T code) (cs : SopBeqAll code) (a b : T) (h : sopEquiv_beq e cs a b = true) : a = b := (e.left_inv a).symm.trans ((congrArg e.ofRep (sopNS_eq_of_beq cs (e.toRep a) (e.toRep b) h)).trans (e.left_inv b))\n" ++
    s!"{p}theorem sopEquiv_beq_refl \{T : Type} \{code : List (List Type)} (e : SopEquiv T code) (cs : SopBeqAll code) (a : T) : sopEquiv_beq e cs a a = true := sopNS_beq_refl cs (e.toRep a)\n"
  { symbolName := NonEmptyText.ofLiteral "SopBeq", source := head.prepend body }
end AspergillusV2.Temper.GenericSop
