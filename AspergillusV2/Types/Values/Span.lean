/-!
  Validated half-open byte interval `[start, stop)` (`AspergillusV2.Types.Values.ByteSpan`).
  Lives in `*.Types.Values.*`, a recognized value-wrapper module: the `start ≤ stop`
  proof is the validation, and `private mk` forces construction through the smart
  constructors below. Consumed by `AspergillusV2.Syntax.Edit` and `AspergillusV2.Syntax.Cst`.
-/

namespace AspergillusV2.Types.Values

/-- Half-open byte interval `[start, stop)`; `start ≤ stop` holds by construction. -/
structure ByteSpan where
  private mk ::
  start : Nat
  stop  : Nat
  valid : start ≤ stop
  deriving Repr, DecidableEq

namespace ByteSpan

def parse (start stop : Nat) : Except String ByteSpan :=
  if h : start ≤ stop then .ok ⟨start, stop, h⟩
  else .error s!"invalid byte span: start {start} > stop {stop}"

def ofProof (start stop : Nat) (h : start ≤ stop) : ByteSpan :=
  ⟨start, stop, h⟩

/-- Zero-width span at `pos` (an insertion point). -/
def empty (pos : Nat) : ByteSpan :=
  ⟨pos, pos, Nat.le_refl pos⟩

def length (s : ByteSpan) : Nat := s.stop - s.start

/-- `a` ends at or before `b` begins. -/
def precedes (a b : ByteSpan) : Prop := a.stop ≤ b.start

def disjoint (a b : ByteSpan) : Prop := a.stop ≤ b.start ∨ b.stop ≤ a.start

/-- `inner` lies within `outer`. -/
def contains (outer inner : ByteSpan) : Prop :=
  outer.start ≤ inner.start ∧ inner.stop ≤ outer.stop

instance (a b : ByteSpan) : Decidable (a.precedes b) := by unfold precedes; infer_instance
instance (a b : ByteSpan) : Decidable (a.disjoint b) := by unfold disjoint; infer_instance
instance (outer inner : ByteSpan) : Decidable (outer.contains inner) := by
  unfold contains; infer_instance

@[ext] theorem ext {a b : ByteSpan} (hs : a.start = b.start) (he : a.stop = b.stop) : a = b := by
  cases a; cases b; simp_all

@[simp] theorem start_ofProof (start stop : Nat) (h : start ≤ stop) :
    (ofProof start stop h).start = start := rfl

@[simp] theorem stop_ofProof (start stop : Nat) (h : start ≤ stop) :
    (ofProof start stop h).stop = stop := rfl

@[simp] theorem start_empty (pos : Nat) : (empty pos).start = pos := rfl
@[simp] theorem stop_empty (pos : Nat) : (empty pos).stop = pos := rfl

/-- Parsing yields exactly the span with the given endpoints. -/
@[simp] theorem parse_eq_ok_iff (start stop : Nat) (s : ByteSpan) :
    parse start stop = .ok s ↔ s.start = start ∧ s.stop = stop := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · injection h with h; subst h; exact ⟨rfl, rfl⟩
    · cases h
  · rintro ⟨rfl, rfl⟩
    cases s
    simp [parse, *]

/-- Parsing succeeds exactly on well-ordered endpoints. -/
@[simp] theorem parse_isOk_iff (start stop : Nat) : (parse start stop).isOk = true ↔ start ≤ stop := by
  unfold parse
  split
  · simp_all [Except.isOk, Except.toBool]
  · rename_i h
    simp only [Except.isOk, Except.toBool, Bool.false_eq_true, false_iff]
    omega

@[simp] theorem length_eq (s : ByteSpan) : s.length = s.stop - s.start := rfl

@[simp] theorem length_empty (pos : Nat) : (empty pos).length = 0 := by simp [length]

theorem length_add (s : ByteSpan) : s.start + s.length = s.stop := by
  have := s.valid; simp [length]; omega

@[simp] theorem length_eq_zero_iff (s : ByteSpan) : s.length = 0 ↔ s.start = s.stop := by
  have := s.valid; simp [length]; omega

theorem length_pos (s : ByteSpan) (h : s.start < s.stop) : 0 < s.length := by
  simp [length]; omega

/-- A positive-width span does not precede itself. -/
theorem precedes_irrefl_pos (s : ByteSpan) (h : 0 < s.length) : ¬ s.precedes s := by
  simp [precedes, length] at *; omega

@[simp] theorem precedes_empty_self (pos : Nat) : (empty pos).precedes (empty pos) := by
  simp [precedes]

theorem precedes_trans {a b c : ByteSpan} (hab : a.precedes b) (hbc : b.precedes c) :
    a.precedes c := by
  have := b.valid; simp [precedes] at *; omega

theorem precedes_disjoint {a b : ByteSpan} (h : a.precedes b) : a.disjoint b := Or.inl h

theorem disjoint_symm {a b : ByteSpan} : a.disjoint b ↔ b.disjoint a := by
  simp [disjoint, or_comm]

@[simp] theorem contains_refl (s : ByteSpan) : s.contains s := by simp [contains]

theorem contains_trans {a b c : ByteSpan} (hab : a.contains b) (hbc : b.contains c) :
    a.contains c := by
  simp [contains] at *; omega

theorem length_le_of_contains {outer inner : ByteSpan} (h : outer.contains inner) :
    inner.length ≤ outer.length := by
  simp [contains, length] at *; omega

end ByteSpan

end AspergillusV2.Types.Values
