/-!
  Validated finite count (`AspergillusV2.Types.Values.FiniteCount`).
  Lives in `*.Types.Values.*`, a recognized value-wrapper module: `val < UInt64.size`
  is the validation, so every count is exactly representable as a JSON/CBOR integer.
-/

namespace AspergillusV2.Types.Values

/-- Non-negative count below `2^64` (`val < UInt64.size` holds by construction). -/
structure FiniteCount where
  private mk ::
  val   : Nat
  valid : val < UInt64.size
  deriving Repr, DecidableEq

namespace FiniteCount

def parse (n : Nat) : Except String FiniteCount :=
  if h : n < UInt64.size then .ok ⟨n, h⟩
  else .error s!"count exceeds uint64 range: {n}"

def ofLiteral (n : Nat) (h : n < UInt64.size := by decide) : FiniteCount :=
  ⟨n, h⟩

@[simp] theorem parse_eq_ok_iff (n : Nat) (c : FiniteCount) :
    parse n = .ok c ↔ c.val = n := by
  rcases c with ⟨v, hv⟩
  unfold parse
  split <;> simp_all <;> omega

@[simp] theorem ofLiteral_val (n : Nat) (h : n < UInt64.size := by decide) :
    (ofLiteral n h).val = n := rfl

instance : BEq FiniteCount := ⟨fun a b => a.val == b.val⟩

end FiniteCount

end AspergillusV2.Types.Values
