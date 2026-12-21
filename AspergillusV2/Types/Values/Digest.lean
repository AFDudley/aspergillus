/-!
  Proof-carrying SHA-256 content digest leaf wrapper (`AspergillusV2.Types.Values.Digest`).
  Lives in `*.Types.Values.*`, a recognized value-wrapper module (`INV-ARCH-03`):
  - `ContentDigest`: `raw.length = 64 ∧ raw.toList.all isLowerHexChar = true` holds by
    construction via `private mk ::`.
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero arbitrary fuel,
    and standard axioms only.
-/

namespace AspergillusV2.Types.Values

/-- True iff `c` is a lowercase ASCII hexadecimal digit (`0`-`9` or `a`-`f`). -/
def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Validated lowercase 64-character SHA-256 hexadecimal digest. -/
structure ContentDigest where
  private mk ::
  raw   : String
  valid : raw.length = 64 ∧ raw.toList.all isLowerHexChar = true
  deriving Repr, DecidableEq

namespace ContentDigest

/-- Parse a raw string into a validated lowercase 64-hex-character `ContentDigest`. -/
def parse (s : String) : Except String ContentDigest :=
  if h : s.length = 64 ∧ s.toList.all isLowerHexChar = true then .ok ⟨s, h⟩
  else .error "content digest must be exactly 64 lowercase hexadecimal characters"

/-- Construct a `ContentDigest` from a compile-time literal checked by kernel `decide`. -/
def ofLiteral (s : String)
    (h : s.length = 64 ∧ s.toList.all isLowerHexChar = true := by decide) : ContentDigest :=
  ⟨s, h⟩

/-- Construct a `ContentDigest` directly from a proof of exact length and lowercase hex digits. -/
def ofProof (s : String) (h : s.length = 64 ∧ s.toList.all isLowerHexChar = true) :
    ContentDigest :=
  ⟨s, h⟩

theorem raw_length (d : ContentDigest) : d.raw.length = 64 := d.valid.1

theorem raw_all_hex (d : ContentDigest) : d.raw.toList.all isLowerHexChar = true := d.valid.2

theorem raw_ne_empty (d : ContentDigest) : d.raw ≠ "" := by
  intro heq
  have hlen := d.valid.1
  rw [heq] at hlen
  exact absurd hlen (by decide)

@[ext] theorem ext {a b : ContentDigest} (h : a.raw = b.raw) : a = b := by
  cases a; cases b; simp_all

@[simp] theorem ofProof_raw (s : String) (h : s.length = 64 ∧ s.toList.all isLowerHexChar = true) :
    (ofProof s h).raw = s := rfl

@[simp] theorem ofLiteral_raw (s : String)
    (h : s.length = 64 ∧ s.toList.all isLowerHexChar = true := by decide) :
    (ofLiteral s h).raw = s := rfl

@[simp] theorem parse_eq_ok_iff (s : String) (d : ContentDigest) :
    parse s = .ok d ↔ d.raw = s := by
  rcases d with ⟨r, hr⟩
  unfold parse
  split
  · simp [eq_comm]
  · rename_i hneg
    simp only [false_iff, reduceCtorEq]
    intro heq
    subst heq
    exact hneg hr

instance : ToString ContentDigest := ⟨fun d => d.raw⟩
instance : BEq ContentDigest := ⟨fun a b => a.raw == b.raw⟩
instance : Ord ContentDigest := ⟨fun a b => compare a.raw b.raw⟩
instance : Hashable ContentDigest := ⟨fun d => hash d.raw⟩

end ContentDigest

end AspergillusV2.Types.Values
