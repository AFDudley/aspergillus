/-!
  Validated count value wrappers (`AspergillusV2.Types.Values.FiniteCount`,
  `AspergillusV2.Types.Values.PosNat`).
  Lives in `*.Types.Values.*`, a recognized value-wrapper module:
  - `FiniteCount`: `val < UInt64.size`, so every count is exactly representable as a JSON/CBOR integer.
  - `PosNat`: `0 < val`, so every strictly positive count is non-zero by construction.
-/

namespace AspergillusV2.Types.Values

/-- Non-negative count below `2^64` (`val < UInt64.size` holds by construction). -/
structure FiniteCount where
  private mk ::
  val   : Nat
  valid : val < UInt64.size
  deriving Repr, DecidableEq

namespace FiniteCount

def zero : FiniteCount := ⟨0, by decide⟩

def parse (n : Nat) : Except String FiniteCount :=
  if h : n < UInt64.size then .ok ⟨n, h⟩
  else .error s!"count exceeds uint64 range: {n}"

def ofProof (n : Nat) (h : n < UInt64.size) : FiniteCount :=
  ⟨n, h⟩

def ofLiteral (n : Nat) (h : n < UInt64.size := by decide) : FiniteCount :=
  ⟨n, h⟩

/-- Lossless conversion from `UInt64` into `FiniteCount`. -/
def ofUInt64 (u : UInt64) : FiniteCount :=
  ⟨u.toNat, UInt64.toNat_lt_size u⟩

/-- Total saturating conversion into `FiniteCount`, preserving exact values below `2^64`. -/
def saturate (n : Nat) : FiniteCount :=
  if h : n < UInt64.size then ⟨n, h⟩
  else ⟨UInt64.size - 1, by decide⟩

@[simp] theorem zero_val : zero.val = 0 := rfl

@[simp] theorem ofProof_val (n : Nat) (h : n < UInt64.size) :
    (ofProof n h).val = n := rfl

@[simp] theorem ofUInt64_val (u : UInt64) : (ofUInt64 u).val = u.toNat := rfl

@[simp] theorem parse_eq_ok_iff (n : Nat) (c : FiniteCount) :
    parse n = .ok c ↔ c.val = n := by
  rcases c with ⟨v, hv⟩
  unfold parse
  split <;> simp_all <;> omega

@[simp] theorem ofLiteral_val (n : Nat) (h : n < UInt64.size := by decide) :
    (ofLiteral n h).val = n := rfl

@[simp] theorem saturate_val_eq_min (n : Nat) :
    (saturate n).val = min n (UInt64.size - 1) := by
  unfold saturate
  split
  · dsimp only; omega
  · dsimp only; omega

theorem saturate_le (n : Nat) : (saturate n).val ≤ n := by
  rw [saturate_val_eq_min]
  exact Nat.min_le_left _ _

instance : BEq FiniteCount := ⟨fun a b => a.val == b.val⟩
instance : Ord FiniteCount := ⟨fun a b => compare a.val b.val⟩
instance : ToString FiniteCount := ⟨fun c => toString c.val⟩

end FiniteCount

/-- Strictly positive natural number (`0 < val` holds by construction). -/
structure PosNat where
  private mk ::
  val   : Nat
  valid : 0 < val
  deriving Repr, DecidableEq

namespace PosNat

def one : PosNat := ⟨1, by decide⟩

def parse (n : Nat) : Except String PosNat :=
  if h : 0 < n then .ok ⟨n, h⟩
  else .error "PosNat requires a strictly positive integer (> 0)"

def ofProof (n : Nat) (h : 0 < n) : PosNat :=
  ⟨n, h⟩

def ofLiteral (n : Nat) (h : 0 < n := by decide) : PosNat :=
  ⟨n, h⟩

def succ (n : Nat) : PosNat :=
  ⟨n + 1, Nat.succ_pos n⟩

@[simp] theorem one_val : one.val = 1 := rfl

@[simp] theorem ofProof_val (n : Nat) (h : 0 < n) :
    (ofProof n h).val = n := rfl

@[simp] theorem ofLiteral_val (n : Nat) (h : 0 < n := by decide) :
    (ofLiteral n h).val = n := rfl

@[simp] theorem succ_val (n : Nat) : (succ n).val = n + 1 := rfl

@[simp] theorem parse_eq_ok_iff (n : Nat) (p : PosNat) :
    parse n = .ok p ↔ p.val = n := by
  rcases p with ⟨v, hv⟩
  unfold parse
  split <;> simp_all <;> omega

instance : BEq PosNat := ⟨fun a b => a.val == b.val⟩
instance : Ord PosNat := ⟨fun a b => compare a.val b.val⟩

end PosNat

end AspergillusV2.Types.Values
