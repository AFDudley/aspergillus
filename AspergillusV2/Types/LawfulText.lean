import AspergillusV2.Types.Values

/-!
  `LawfulBEq NonEmptyText` (`AspergillusV2.Types.LawfulText`): `NonEmptyText`'s `BEq` compares
  `raw`, so it agrees with `=`. This gives `a ∈ l` its `Decidable` instance for certificate and
  module-graph predicates.
-/

namespace AspergillusV2.Types.Values

instance : LawfulBEq NonEmptyText where
  eq_of_beq {a b} h := by
    have h' : (a.raw == b.raw) = true := h
    have := eq_of_beq h'
    cases a; cases b
    simp_all
  rfl {a} := by
    show (a.raw == a.raw) = true
    simp

end AspergillusV2.Types.Values
