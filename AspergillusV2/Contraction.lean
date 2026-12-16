import AspergillusV2.Types.Values

/-!
  Pure deterministic HDD/Perses byte-span contraction engine (`AspergillusV2.Contraction`).
  - Enforces `INV-LIFT-04` (`SubtreeAnchor`), `INV-TEMP-04` (`SpanEdit.strictlyShrinks` +
    `applySpanEdit_strictly_shrinks`), and `INV-TEMP-03` (`stepContraction_rank_decreases` +
    `contraction_terminates`) structurally and in the Lean kernel.
  - Zero `import Lean`, zero `IO`, zero `partial`, zero `unsafe`, zero `sorry`, zero raw
    primitives in any domain `structure` or `inductive` field, standard axioms only.
-/

namespace AspergillusV2.Contraction

open AspergillusV2.Types.Values

/-- Half-open UTF-8 byte span `[startByte, endByte)` with `startByte ≤ endByte` by construction. -/
structure ByteSpan where
  startByte : ByteOffset
  endByte   : ByteOffset
  valid     : startByte.val ≤ endByte.val
  deriving Repr, DecidableEq

namespace ByteSpan

def len (s : ByteSpan) : Nat := s.endByte.val - s.startByte.val

def parse (startOff endOff : ByteOffset) : Except String ByteSpan :=
  if h : startOff.val ≤ endOff.val then .ok ⟨startOff, endOff, h⟩
  else .error s!"invalid byte span: start {startOff.val} > end {endOff.val}"

def ofProof (startOff endOff : ByteOffset) (h : startOff.val ≤ endOff.val) : ByteSpan :=
  ⟨startOff, endOff, h⟩

@[simp] theorem len_eq (s : ByteSpan) : s.len = s.endByte.val - s.startByte.val := rfl

instance : BEq ByteSpan := ⟨fun a b => a.startByte == b.startByte && a.endByte == b.endByte⟩

end ByteSpan

/-- Byte span anchored to a named concrete syntax subtree (`INV-LIFT-04`). -/
structure SubtreeAnchor where
  nodeKind : NonEmptyText
  span     : ByteSpan
  deriving Repr, BEq, DecidableEq

/-- Strictly shrinking byte-span edit anchored to a CST subtree (`INV-TEMP-04`). -/
structure SpanEdit where
  anchor          : SubtreeAnchor
  replacement     : SourceBytes
  strictlyShrinks : replacement.size < anchor.span.len
  deriving Repr, DecidableEq

namespace SpanEdit

def delete (anchor : SubtreeAnchor) (hPos : 0 < anchor.span.len) : SpanEdit :=
  ⟨anchor, SourceBytes.empty, hPos⟩

def parse (anchor : SubtreeAnchor) (replacement : SourceBytes) : Except String SpanEdit :=
  if h : replacement.size < anchor.span.len then .ok ⟨anchor, replacement, h⟩
  else .error s!"span edit does not strictly shrink: replacement {replacement.size} >= span {anchor.span.len}"

instance : BEq SpanEdit := ⟨fun a b => a.anchor == b.anchor && a.replacement == b.replacement⟩

end SpanEdit

/-- Adjacent edits are sorted by byte offset and non-overlapping (`a.endByte ≤ b.startByte`). -/
def DisjointSpans : List SpanEdit → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
    a.anchor.span.endByte.val ≤ b.anchor.span.startByte.val ∧ DisjointSpans (b :: rest)

instance decDisjointSpans : (edits : List SpanEdit) → Decidable (DisjointSpans edits)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | a :: b :: rest =>
    have := decDisjointSpans (b :: rest)
    inferInstanceAs
      (Decidable (a.anchor.span.endByte.val ≤ b.anchor.span.startByte.val ∧ DisjointSpans (b :: rest)))

@[simp] theorem disjointSpans_nil : DisjointSpans [] := trivial
@[simp] theorem disjointSpans_singleton (e : SpanEdit) : DisjointSpans [e] := trivial

/-- Every earlier edit in a `DisjointSpans` list ends at or before every later edit begins. -/
theorem DisjointSpans.pairwise : ∀ {edits : List SpanEdit}, DisjointSpans edits →
    edits.Pairwise (fun a b => a.anchor.span.endByte.val ≤ b.anchor.span.startByte.val)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    have ih := DisjointSpans.pairwise hrest
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab
    · have hbx := (List.pairwise_cons.mp ih).1 x hx
      have hbv := b.anchor.span.valid
      omega

/-- Sorted, pairwise-disjoint batch of strictly shrinking span edits. -/
structure MultiSpanEdit where
  edits    : List SpanEdit
  disjoint : DisjointSpans edits
  deriving Repr

namespace MultiSpanEdit

def empty : MultiSpanEdit := ⟨[], trivial⟩

def singleton (edit : SpanEdit) : MultiSpanEdit := ⟨[edit], trivial⟩

private def offsetOrder (a b : SpanEdit) : Bool :=
  a.anchor.span.startByte.val < b.anchor.span.startByte.val ||
    (a.anchor.span.startByte.val == b.anchor.span.startByte.val &&
      a.anchor.span.endByte.val ≤ b.anchor.span.endByte.val)

def fromList (edits : List SpanEdit) : Except String MultiSpanEdit :=
  let sorted := edits.mergeSort offsetOrder
  if h : DisjointSpans sorted then .ok ⟨sorted, h⟩
  else .error "overlapping span edits"

end MultiSpanEdit

/-- Deterministic HDD/Perses candidate priority: largest byte span first, then earliest `startByte`. -/
def candidateOrder (a b : SpanEdit) : Bool :=
  a.anchor.span.len > b.anchor.span.len ||
    (a.anchor.span.len == b.anchor.span.len &&
      a.anchor.span.startByte.val ≤ b.anchor.span.startByte.val)

def sortCandidatesDescending (edits : List SpanEdit) : List SpanEdit :=
  edits.mergeSort candidateOrder

/-- Splice `[0, startByte) ++ replacement ++ [endByte, src.size)` into `src`. -/
def applySpanEdit (src : ByteArray) (edit : SpanEdit)
    (_hInBounds : edit.anchor.span.endByte.val ≤ src.size) : ByteArray :=
  src.extract 0 edit.anchor.span.startByte.val ++
  edit.replacement.raw ++
  src.extract edit.anchor.span.endByte.val src.size

/-- Exact resulting byte length after applying an in-bounds `SpanEdit`. -/
theorem applySpanEdit_size (src : ByteArray) (edit : SpanEdit)
    (hInBounds : edit.anchor.span.endByte.val ≤ src.size) :
    (applySpanEdit src edit hInBounds).size =
      edit.anchor.span.startByte.val + edit.replacement.size +
        (src.size - edit.anchor.span.endByte.val) := by
  have hStart : edit.anchor.span.startByte.val ≤ edit.anchor.span.endByte.val :=
    edit.anchor.span.valid
  simp only [applySpanEdit, ByteArray.size_append, ByteArray.size_extract, SourceBytes.size_eq]
  omega

/-- Every in-bounds `SpanEdit` strictly decreases byte length (`INV-TEMP-04`). -/
theorem applySpanEdit_strictly_shrinks (src : ByteArray) (edit : SpanEdit)
    (hInBounds : edit.anchor.span.endByte.val ≤ src.size) :
    (applySpanEdit src edit hInBounds).size < src.size := by
  have hSize := applySpanEdit_size src edit hInBounds
  have hStart : edit.anchor.span.startByte.val ≤ edit.anchor.span.endByte.val :=
    edit.anchor.span.valid
  have hShrink : edit.replacement.size < edit.anchor.span.endByte.val - edit.anchor.span.startByte.val :=
    edit.strictlyShrinks
  omega

/-- Apply a strictly shrinking `SpanEdit` to a bounded `SourceBytes`, preserving `size ≤ maxFileBytes`
    purely from `applySpanEdit_strictly_shrinks` (zero runtime re-validation). -/
def applySpanEditSource (src : SourceBytes) (edit : SpanEdit)
    (hInBounds : edit.anchor.span.endByte.val ≤ src.size) : SourceBytes :=
  let hValid : (applySpanEdit src.raw edit hInBounds).size ≤ maxFileBytes :=
    Nat.le_trans (Nat.le_of_lt (applySpanEdit_strictly_shrinks src.raw edit hInBounds)) src.valid
  SourceBytes.ofProof (applySpanEdit src.raw edit hInBounds) hValid

@[simp] theorem applySpanEditSource_raw (src : SourceBytes) (edit : SpanEdit)
    (hInBounds : edit.anchor.span.endByte.val ≤ src.size) :
    (applySpanEditSource src edit hInBounds).raw = applySpanEdit src.raw edit hInBounds := rfl

theorem applySpanEditSource_strictly_shrinks (src : SourceBytes) (edit : SpanEdit)
    (hInBounds : edit.anchor.span.endByte.val ≤ src.size) :
    (applySpanEditSource src edit hInBounds).size < src.size := by
  simpa [SourceBytes.size_eq, applySpanEditSource_raw] using
    applySpanEdit_strictly_shrinks src.raw edit hInBounds

/-- Closed state of the HDD/Perses contraction queue. -/
structure ContractionState where
  currentSource       : SourceBytes
  remainingCandidates : List SpanEdit
  acceptedEdits       : List SpanEdit
  rejectedEdits       : List SpanEdit
  deriving Repr, BEq

namespace ContractionState

def init (src : SourceBytes) (candidates : List SpanEdit) : ContractionState where
  currentSource       := src
  remainingCandidates := candidates
  acceptedEdits       := []
  rejectedEdits       := []

@[simp] theorem init_currentSource (src : SourceBytes) (candidates : List SpanEdit) :
    (init src candidates).currentSource = src := rfl

@[simp] theorem init_remainingCandidates (src : SourceBytes) (candidates : List SpanEdit) :
    (init src candidates).remainingCandidates = candidates := rfl

@[simp] theorem init_acceptedEdits (src : SourceBytes) (candidates : List SpanEdit) :
    (init src candidates).acceptedEdits = [] := rfl

end ContractionState

/-- Outcome of a single contraction transition. -/
inductive StepOutcome where
  | done    (finalState : ContractionState)
  | stepped (nextState  : ContractionState)
  deriving Repr, BEq

/-- Well-founded lexicographic measure `(currentSource.size, remainingCandidates.length)`. -/
def contractionRank (st : ContractionState) : Nat × Nat :=
  (st.currentSource.size, st.remainingCandidates.length)

@[simp] theorem contractionRank_def (st : ContractionState) :
    contractionRank st = (st.currentSource.size, st.remainingCandidates.length) := rfl

/-- Single HDD/Perses contraction step: try the head candidate against `oracle`, committing
    the strictly smaller buffer on acceptance and advancing the candidate queue on rejection. -/
def stepContraction (oracle : SourceBytes → Bool) (st : ContractionState) : StepOutcome :=
  match st.remainingCandidates with
  | [] => .done st
  | edit :: rest =>
    if hInBounds : edit.anchor.span.endByte.val ≤ st.currentSource.size then
      let shrunk := applySpanEditSource st.currentSource edit hInBounds
      match oracle shrunk with
      | true =>
        .stepped {
          currentSource       := shrunk
          remainingCandidates := rest
          acceptedEdits       := edit :: st.acceptedEdits
          rejectedEdits       := st.rejectedEdits
        }
      | false =>
        .stepped {
          currentSource       := st.currentSource
          remainingCandidates := rest
          acceptedEdits       := st.acceptedEdits
          rejectedEdits       := edit :: st.rejectedEdits
        }
    else
      .stepped {
        currentSource       := st.currentSource
        remainingCandidates := rest
        acceptedEdits       := st.acceptedEdits
        rejectedEdits       := edit :: st.rejectedEdits
      }

/-- Re-harvesting any fresh candidate queue after a strict source shrink still strictly
    decreases the well-founded lexicographic rank (`INV-TEMP-03`). -/
theorem reharvest_rank_decreases (st : ContractionState) (shrunk : SourceBytes)
    (freshCandidates : List SpanEdit) (accepted rejected : List SpanEdit)
    (hShrink : shrunk.size < st.currentSource.size) :
    Prod.Lex (· < ·) (· < ·)
      (contractionRank {
        currentSource       := shrunk
        remainingCandidates := freshCandidates
        acceptedEdits       := accepted
        rejectedEdits       := rejected
      })
      (contractionRank st) :=
  Prod.Lex.left _ _ hShrink

/-- Every non-terminal contraction step strictly decreases the well-founded lexicographic rank
    (`INV-TEMP-03`). -/
theorem stepContraction_rank_decreases (oracle : SourceBytes → Bool)
    (st next : ContractionState) (hStep : stepContraction oracle st = .stepped next) :
    Prod.Lex (· < ·) (· < ·) (contractionRank next) (contractionRank st) := by
  unfold stepContraction at hStep
  cases hRem : st.remainingCandidates with
  | nil =>
    simp [hRem] at hStep
  | cons edit rest =>
    simp only [hRem] at hStep
    split at hStep
    · rename_i hInBounds
      cases hOracle : oracle (applySpanEditSource st.currentSource edit hInBounds) with
      | true =>
        simp only [hOracle, StepOutcome.stepped.injEq] at hStep
        subst hStep
        exact Prod.Lex.left _ _ (applySpanEditSource_strictly_shrinks st.currentSource edit hInBounds)
      | false =>
        simp only [hOracle, StepOutcome.stepped.injEq] at hStep
        subst hStep
        simp only [contractionRank, hRem]
        exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)
    · simp only [StepOutcome.stepped.injEq] at hStep
      subst hStep
      simp only [contractionRank, hRem]
      exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)

private theorem stepContraction_progress (oracle : SourceBytes → Bool)
    (st next : ContractionState) (hStep : stepContraction oracle st = .stepped next) :
    next.remainingCandidates.length + 1 = st.remainingCandidates.length ∧
    next.currentSource.size ≤ st.currentSource.size ∧
    (next.acceptedEdits.length > st.acceptedEdits.length → next.currentSource.size < st.currentSource.size) ∧
    (next.acceptedEdits.length = st.acceptedEdits.length ∨ next.acceptedEdits.length = st.acceptedEdits.length + 1) := by
  unfold stepContraction at hStep
  cases hRem : st.remainingCandidates with
  | nil => simp [hRem] at hStep
  | cons edit rest =>
    simp only [hRem] at hStep
    split at hStep
    · rename_i hInBounds
      cases hOracle : oracle (applySpanEditSource st.currentSource edit hInBounds) with
      | true =>
        simp only [hOracle, StepOutcome.stepped.injEq] at hStep
        subst hStep
        have hlt := applySpanEditSource_strictly_shrinks st.currentSource edit hInBounds
        exact ⟨rfl, Nat.le_of_lt hlt, fun _ => hlt, Or.inr rfl⟩
      | false =>
        simp only [hOracle, StepOutcome.stepped.injEq] at hStep
        subst hStep
        refine ⟨by simp, Nat.le_refl _, ?_, Or.inl rfl⟩
        intro hgt; dsimp only at hgt; omega
    · simp only [StepOutcome.stepped.injEq] at hStep
      subst hStep
      refine ⟨by simp, Nat.le_refl _, ?_, Or.inl rfl⟩
      intro hgt; dsimp only at hgt; omega

/-- Execute the contraction queue to termination via well-founded recursion on `contractionRank`
    (zero fuel, zero `partial`). -/
def runContraction (oracle : SourceBytes → Bool) (st : ContractionState) : ContractionState :=
  match _h : stepContraction oracle st with
  | .done finalState => finalState
  | .stepped next => runContraction oracle next
termination_by contractionRank st
decreasing_by
  exact stepContraction_rank_decreases oracle st next _h

/-- Exact number of contraction transitions executed by `runContraction`. -/
def contractionSteps (oracle : SourceBytes → Bool) (st : ContractionState) : Nat :=
  match _h : stepContraction oracle st with
  | .done _ => 0
  | .stepped next => 1 + contractionSteps oracle next
termination_by contractionRank st
decreasing_by
  exact stepContraction_rank_decreases oracle st next _h

private theorem runContraction_spec (oracle : SourceBytes → Bool) (st : ContractionState) :
    contractionSteps oracle st ≤ st.remainingCandidates.length ∧
    (runContraction oracle st).currentSource.size ≤ st.currentSource.size ∧
    ((runContraction oracle st).acceptedEdits.length > st.acceptedEdits.length →
      (runContraction oracle st).currentSource.size < st.currentSource.size) := by
  fun_induction runContraction oracle st with
  | case1 st finalState hDone =>
    have hEq : finalState = st := by
      unfold stepContraction at hDone
      cases hRem : st.remainingCandidates with
      | nil => simp [hRem] at hDone; exact hDone.symm
      | cons e r =>
        simp only [hRem] at hDone
        split at hDone
        · rename_i hInBounds
          cases hO : oracle (applySpanEditSource st.currentSource e hInBounds) <;> simp [hO] at hDone
        · simp at hDone
    subst finalState
    have hSteps : contractionSteps oracle st = 0 := by
      unfold contractionSteps
      split
      · rfl
      · simp_all
    refine ⟨by omega, Nat.le_refl _, ?_⟩
    intro hgt; omega
  | case2 st next hStep ih =>
    obtain ⟨hRemLen, hSizeLe, hStrict, hAccEqOrSucc⟩ := stepContraction_progress oracle st next hStep
    obtain ⟨ihSteps, ihSizeLe, ihStrict⟩ := ih
    have hSteps : contractionSteps oracle st = 1 + contractionSteps oracle next := by
      conv => lhs; unfold contractionSteps
      split
      · simp_all
      · rename_i next' hStep'
        have hEq : next' = next := by
          have : StepOutcome.stepped next' = StepOutcome.stepped next := hStep'.symm.trans hStep
          exact StepOutcome.stepped.inj this
        subst hEq
        rfl
    refine ⟨by omega, Nat.le_trans ihSizeLe hSizeLe, ?_⟩
    intro hAccGt
    rcases hAccEqOrSucc with hEq | hSucc
    · have hNextGt : (runContraction oracle next).acceptedEdits.length > next.acceptedEdits.length := by
        omega
      exact Nat.lt_of_lt_of_le (ihStrict hNextGt) hSizeLe
    · have hStepStrict : next.currentSource.size < st.currentSource.size :=
        hStrict (by omega)
      exact Nat.lt_of_le_of_lt ihSizeLe hStepStrict

/-- Contraction terminates in at most `src.size + candidates.length` steps, never increases source
    byte size, and strictly shrinks source byte size whenever any edit is accepted
    (`INV-TEMP-03`, `INV-TEMP-04`). -/
theorem contraction_terminates (oracle : SourceBytes → Bool) (src : SourceBytes)
    (candidates : List SpanEdit) :
    let init := ContractionState.init src candidates
    let result := runContraction oracle init
    contractionSteps oracle init ≤ src.size + candidates.length ∧
    result.currentSource.size ≤ src.size ∧
    (result.acceptedEdits ≠ [] → result.currentSource.size < src.size) := by
  obtain ⟨hSteps, hSizeLe, hStrict⟩ := runContraction_spec oracle (ContractionState.init src candidates)
  refine ⟨by simp at hSteps; omega, hSizeLe, ?_⟩
  intro hNe
  cases hAcc : (runContraction oracle (ContractionState.init src candidates)).acceptedEdits with
  | nil => exact absurd hAcc hNe
  | cons _ _ => exact hStrict (by simp [hAcc])

/-- Exact summary of a verified file contraction run (zero raw primitives). -/
structure ContractionReport where
  beforeBytes   : ByteOffset
  afterBytes    : ByteOffset
  acceptedEdits : List SpanEdit
  rejectedEdits : List SpanEdit
  deriving Repr, BEq

end AspergillusV2.Contraction
