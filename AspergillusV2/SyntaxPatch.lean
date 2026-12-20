import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count

/-!
  Pure shared non-overlapping byte-span splicer (`AspergillusV2.SyntaxPatch`).
  - Factors `ByteSpan`, `SubtreeAnchor`, `RawSpanPatch` (unconstrained replacement size so
    multi-site refactorings can insert hoisted helpers or bundled structures), `DisjointPatches`
    (sorted, pairwise non-overlapping patch list), and `ChangeSet` (per-file `DisjointPatches`
    paired with a change-set-wide monotonicity proof).
  - Enforces `INV-LIFT-04` (`SubtreeAnchor`) and `INV-TEMP-05` (`ChangeSet` monotonicity,
    bounds safety, exact deterministic byte-length accounting, and untouched-prefix preservation).
  - Zero `import Lean`, zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`,
    zero raw primitives in any domain `structure` or `inductive` field, standard axioms only.
-/

namespace AspergillusV2.SyntaxPatch

open AspergillusV2.Types.Values

/-! ### Section 1: Validated Byte Spans & Anchors (`INV-LIFT-04`) -/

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

/-! ### Section 2: General Non-Shrinking Byte-Span Patches -/

/-- Byte-span replacement patch anchored to a CST subtree. Unlike `Contraction.SpanEdit`,
    carries NO per-span shrink requirement so multi-site refactorings may insert hoisted helpers
    or bundled structures at one site while shrinking other sites. -/
structure RawSpanPatch where
  anchor      : SubtreeAnchor
  replacement : SourceBytes
  deriving Repr, DecidableEq

namespace RawSpanPatch

def delete (anchor : SubtreeAnchor) : RawSpanPatch :=
  ⟨anchor, SourceBytes.empty⟩

def insert (anchor : SubtreeAnchor) (content : SourceBytes) : RawSpanPatch :=
  ⟨anchor, content⟩

instance : BEq RawSpanPatch := ⟨fun a b => a.anchor == b.anchor && a.replacement == b.replacement⟩

end RawSpanPatch

/-- Adjacent patches are sorted by byte offset and non-overlapping (`a.endByte ≤ b.startByte`). -/
def DisjointRawSpans : List RawSpanPatch → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
    a.anchor.span.endByte.val ≤ b.anchor.span.startByte.val ∧ DisjointRawSpans (b :: rest)

instance decDisjointRawSpans : (patches : List RawSpanPatch) → Decidable (DisjointRawSpans patches)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | a :: b :: rest =>
    have := decDisjointRawSpans (b :: rest)
    inferInstanceAs
      (Decidable (a.anchor.span.endByte.val ≤ b.anchor.span.startByte.val ∧ DisjointRawSpans (b :: rest)))

@[simp] theorem disjointRawSpans_nil : DisjointRawSpans [] := trivial
@[simp] theorem disjointRawSpans_singleton (p : RawSpanPatch) : DisjointRawSpans [p] := trivial

theorem DisjointRawSpans.tail {p : RawSpanPatch} {rest : List RawSpanPatch}
    (h : DisjointRawSpans (p :: rest)) : DisjointRawSpans rest := by
  cases rest with
  | nil => trivial
  | cons _ _ => exact h.2

/-- Every earlier patch in a `DisjointRawSpans` list ends at or before every later patch begins. -/
theorem DisjointRawSpans.pairwise : ∀ {patches : List RawSpanPatch}, DisjointRawSpans patches →
    patches.Pairwise (fun a b => a.anchor.span.endByte.val ≤ b.anchor.span.startByte.val)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    have ih := DisjointRawSpans.pairwise hrest
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab
    · have hbx := (List.pairwise_cons.mp ih).1 x hx
      have hbv := b.anchor.span.valid
      omega

/-- Every patch in `patches` lies within `[0, len]`. -/
def AllInBounds : List RawSpanPatch → Nat → Prop
  | [], _ => True
  | p :: rest, len => p.anchor.span.endByte.val ≤ len ∧ AllInBounds rest len

instance decAllInBounds : (patches : List RawSpanPatch) → (len : Nat) → Decidable (AllInBounds patches len)
  | [], _ => isTrue trivial
  | p :: rest, len =>
    have := decAllInBounds rest len
    inferInstanceAs (Decidable (p.anchor.span.endByte.val ≤ len ∧ AllInBounds rest len))

/-- Sorted, pairwise-disjoint batch of `RawSpanPatch`es. -/
structure DisjointPatches where
  patches  : List RawSpanPatch
  disjoint : DisjointRawSpans patches
  deriving Repr

namespace DisjointPatches

def empty : DisjointPatches := ⟨[], trivial⟩

def singleton (patch : RawSpanPatch) : DisjointPatches := ⟨[patch], trivial⟩

private def offsetOrder (a b : RawSpanPatch) : Bool :=
  a.anchor.span.startByte.val < b.anchor.span.startByte.val ||
    (a.anchor.span.startByte.val == b.anchor.span.startByte.val &&
      a.anchor.span.endByte.val ≤ b.anchor.span.endByte.val)

def fromList (patches : List RawSpanPatch) : Except String DisjointPatches :=
  let sorted := patches.mergeSort offsetOrder
  if h : DisjointRawSpans sorted then .ok ⟨sorted, h⟩
  else .error "overlapping byte-span patches"

instance : BEq DisjointPatches := ⟨fun a b => a.patches == b.patches⟩

end DisjointPatches

/-! ### Section 3: Total Byte-Length Accounting & Splicing -/

/-- Total original byte length removed by `patches`. -/
def totalRemovedBytes : List RawSpanPatch → Nat
  | [] => 0
  | p :: rest => p.anchor.span.len + totalRemovedBytes rest

/-- Total replacement byte length inserted by `patches`. -/
def totalInsertedBytes : List RawSpanPatch → Nat
  | [] => 0
  | p :: rest => p.replacement.size + totalInsertedBytes rest

/-- Splice `[0, startByte) ++ replacement ++ [endByte, src.size)` into `src`. -/
def applyRawSpanPatch (src : ByteArray) (patch : RawSpanPatch)
    (_hInBounds : patch.anchor.span.endByte.val ≤ src.size) : ByteArray :=
  src.extract 0 patch.anchor.span.startByte.val ++
  patch.replacement.raw ++
  src.extract patch.anchor.span.endByte.val src.size

/-- Exact resulting byte length after applying an in-bounds `RawSpanPatch`. -/
theorem applyRawSpanPatch_size (src : ByteArray) (patch : RawSpanPatch)
    (hInBounds : patch.anchor.span.endByte.val ≤ src.size) :
    (applyRawSpanPatch src patch hInBounds).size =
      patch.anchor.span.startByte.val + patch.replacement.size +
        (src.size - patch.anchor.span.endByte.val) := by
  have hStart : patch.anchor.span.startByte.val ≤ patch.anchor.span.endByte.val :=
    patch.anchor.span.valid
  simp only [applyRawSpanPatch, ByteArray.size_append, ByteArray.size_extract, SourceBytes.size_eq]
  omega

/-- Every byte strictly before `patch.anchor.span.startByte` is preserved byte-for-byte. -/
theorem applyRawSpanPatch_get_lt (src : ByteArray) (patch : RawSpanPatch)
    (hInBounds : patch.anchor.span.endByte.val ≤ src.size)
    (i : Nat) (hi : i < patch.anchor.span.startByte.val) :
    (applyRawSpanPatch src patch hInBounds)[i]'(by
      rw [applyRawSpanPatch_size]; omega) =
    src[i]'(by
      have := patch.anchor.span.valid; omega) := by
  unfold applyRawSpanPatch
  have hStart : patch.anchor.span.startByte.val ≤ patch.anchor.span.endByte.val :=
    patch.anchor.span.valid
  have hExtrSz : (src.extract 0 patch.anchor.span.startByte.val).size = patch.anchor.span.startByte.val := by
    simp only [ByteArray.size_extract]; omega
  rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append, hExtrSz]; omega)]
  rw [ByteArray.getElem_append_left (by rw [hExtrSz]; exact hi)]
  simp [ByteArray.getElem_extract]

/-- Helper: every byte after `patch.anchor.span.endByte` is preserved byte-for-byte at the shifted offset. -/
theorem applyRawSpanPatch_get_ge (src : ByteArray) (patch : RawSpanPatch)
    (hInBounds : patch.anchor.span.endByte.val ≤ src.size)
    (i : Nat) (hiLo : patch.anchor.span.endByte.val ≤ i) (hiHi : i < src.size) :
    (applyRawSpanPatch src patch hInBounds)[patch.anchor.span.startByte.val + patch.replacement.size + (i - patch.anchor.span.endByte.val)]'(by
      rw [applyRawSpanPatch_size]; omega) =
    src[i]'hiHi := by
  unfold applyRawSpanPatch
  have hStart : patch.anchor.span.startByte.val ≤ patch.anchor.span.endByte.val :=
    patch.anchor.span.valid
  have hExtrSz : (src.extract 0 patch.anchor.span.startByte.val).size = patch.anchor.span.startByte.val := by
    simp only [ByteArray.size_extract]; omega
  have hLeftSz : (src.extract 0 patch.anchor.span.startByte.val ++ patch.replacement.raw).size =
      patch.anchor.span.startByte.val + patch.replacement.size := by
    simp only [ByteArray.size_append, hExtrSz, SourceBytes.size_eq]
  rw [ByteArray.getElem_append_right (by rw [hLeftSz]; omega)]
  simp only [hLeftSz, ByteArray.getElem_extract]
  congr 1
  omega

/-- Helper: applying a single patch preserves prefix length and bytes up to `lo ≤ startByte`. -/
private theorem applyRawSpanPatch_prefix_spec (src : ByteArray) (patch : RawSpanPatch)
    (hInBounds : patch.anchor.span.endByte.val ≤ src.size) (lo : Nat)
    (hLo : lo ≤ patch.anchor.span.startByte.val) :
    lo ≤ (applyRawSpanPatch src patch hInBounds).size ∧
    ∀ (i : Nat) (hi : i < lo),
      (applyRawSpanPatch src patch hInBounds)[i]'(by
        rw [applyRawSpanPatch_size]; omega) =
      src[i]'(by
        have := patch.anchor.span.valid; omega) := by
  refine ⟨by rw [applyRawSpanPatch_size]; omega, fun i hi => ?_⟩
  exact applyRawSpanPatch_get_lt src patch hInBounds i (Nat.lt_of_lt_of_le hi hLo)

/-- Apply a sorted, pairwise-disjoint, in-bounds list of `RawSpanPatch`es right-to-left so
    every earlier patch keeps its exact original byte offsets, with kernel-proved size accounting
    and prefix preservation. -/
private def spliceDisjointRightToLeft (src : ByteArray) :
    (patches : List RawSpanPatch) →
    DisjointRawSpans patches →
    AllInBounds patches src.size →
    { out : ByteArray //
      out.size + totalRemovedBytes patches = src.size + totalInsertedBytes patches ∧
      ∀ (lo : Nat), lo ≤ src.size →
        (∀ q ∈ patches, lo ≤ q.anchor.span.startByte.val) →
        lo ≤ out.size ∧
        ∀ (i : Nat) (_hi : i < lo) (hOut : i < out.size) (hSrc : i < src.size),
          out[i]'hOut = src[i]'hSrc }
  | [], _, _ =>
    ⟨src, by simp [totalRemovedBytes, totalInsertedBytes],
      fun lo hLo _ => ⟨hLo, fun _ _ _ _ => rfl⟩⟩
  | p :: rest, hDisj, ⟨hpBound, hRestBound⟩ =>
    let ⟨mid, hMidSize, hMidPrefix⟩ :=
      spliceDisjointRightToLeft src rest hDisj.tail hRestBound
    let hPEndLeAll : ∀ q ∈ rest, p.anchor.span.endByte.val ≤ q.anchor.span.startByte.val := by
      have hp := DisjointRawSpans.pairwise hDisj
      exact (List.pairwise_cons.mp hp).1
    let ⟨hPEndLeMid, hMidEqSrc⟩ := hMidPrefix p.anchor.span.endByte.val hpBound hPEndLeAll
    let out := applyRawSpanPatch mid p hPEndLeMid
    ⟨out,
      by
        have hOutSize : out.size =
            p.anchor.span.startByte.val + p.replacement.size +
              (mid.size - p.anchor.span.endByte.val) :=
          applyRawSpanPatch_size mid p hPEndLeMid
        have hPValid := p.anchor.span.valid
        simp only [totalRemovedBytes, totalInsertedBytes, ByteSpan.len_eq]
        omega,
      fun lo hLo hLoAll => by
        have hLoP : lo ≤ p.anchor.span.startByte.val := hLoAll p (by simp)
        have hLoRest : ∀ q ∈ rest, lo ≤ q.anchor.span.startByte.val :=
          fun q hq => hLoAll q (by simp [hq])
        have ⟨hLoMid, hMidLoEq⟩ := hMidPrefix lo hLo hLoRest
        have ⟨hLoOut, hOutEqMid⟩ := applyRawSpanPatch_prefix_spec mid p hPEndLeMid lo hLoP
        refine ⟨hLoOut, fun i hi hOut hSrc => ?_⟩
        have hMidLt : i < mid.size := Nat.lt_of_lt_of_le hi hLoMid
        exact (hOutEqMid i hi).trans (hMidLoEq i hi hMidLt hSrc)⟩

/-- Apply a sorted, pairwise-disjoint, in-bounds `DisjointPatches` batch to `src`
    right-to-left so every patch hits its exact original byte offsets. -/
def applyDisjointPatches (src : ByteArray) (dp : DisjointPatches)
    (hAllInBounds : AllInBounds dp.patches src.size) : ByteArray :=
  (spliceDisjointRightToLeft src dp.patches dp.disjoint hAllInBounds).val

/-- Exact deterministic byte-length accounting across a disjoint multi-site patch batch
    (`INV-TEMP-05`). -/
theorem applyDisjointPatches_size (src : ByteArray) (dp : DisjointPatches)
    (hAllInBounds : AllInBounds dp.patches src.size) :
    (applyDisjointPatches src dp hAllInBounds).size + totalRemovedBytes dp.patches =
      src.size + totalInsertedBytes dp.patches :=
  (spliceDisjointRightToLeft src dp.patches dp.disjoint hAllInBounds).property.1

/-- Every byte strictly before all patches in `dp` is preserved byte-for-byte. -/
theorem applyDisjointPatches_prefix_preserved (src : ByteArray) (dp : DisjointPatches)
    (hAllInBounds : AllInBounds dp.patches src.size)
    (lo : Nat) (hLo : lo ≤ src.size)
    (hBefore : ∀ q ∈ dp.patches, lo ≤ q.anchor.span.startByte.val) :
    lo ≤ (applyDisjointPatches src dp hAllInBounds).size ∧
    ∀ (i : Nat) (_hi : i < lo)
      (hOut : i < (applyDisjointPatches src dp hAllInBounds).size) (hSrc : i < src.size),
      (applyDisjointPatches src dp hAllInBounds)[i]'hOut = src[i]'hSrc :=
  (spliceDisjointRightToLeft src dp.patches dp.disjoint hAllInBounds).property.2 lo hLo hBefore

/-- Boundary helper: check that every patch in `dp` lies within `src.size` and splice once. -/
def applyDisjointPatchesChecked (src : ByteArray) (dp : DisjointPatches) : Except String ByteArray :=
  if h : AllInBounds dp.patches src.size then
    .ok (applyDisjointPatches src dp h)
  else
    .error "byte-span patch extends past end of source buffer"

/-- Boundary helper: splice `dp` onto a validated `SourceBytes`, enforcing `maxFileBytes` once
    at the output boundary. -/
def applyDisjointPatchesSourceChecked (src : SourceBytes) (dp : DisjointPatches) :
    Except String SourceBytes := do
  let spliced ← applyDisjointPatchesChecked src.raw dp
  SourceBytes.parse spliced

/-! ### Section 4: Multi-File `ChangeSet` with Monotonicity Proof (`INV-TEMP-05`) -/

/-- Validated per-file batch of disjoint byte-span patches (zero raw primitives). -/
structure FilePatchSet where
  filePath : NonEmptyText
  patches  : DisjointPatches
  deriving Repr, BEq

/-- Deterministic complexity & doctrine-finding metrics across a multi-file `ChangeSet`. -/
structure ChangeSetMetrics where
  cstNodes         : FiniteCount
  dagNodes         : FiniteCount
  doctrineFindings : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Change-set-wide monotonicity invariant (`INV-TEMP-05`):
    either total CST nodes strictly decrease with non-increasing DAG nodes,
    total DAG nodes strictly decrease with non-increasing CST nodes,
    or targeted doctrine findings strictly decrease with both CST and DAG nodes non-increasing. -/
def ChangeSetMonotonicity (before after : ChangeSetMetrics) : Prop :=
  (after.cstNodes.val < before.cstNodes.val ∧ after.dagNodes.val ≤ before.dagNodes.val) ∨
  (after.dagNodes.val < before.dagNodes.val ∧ after.cstNodes.val ≤ before.cstNodes.val) ∨
  (after.doctrineFindings.val < before.doctrineFindings.val ∧
    after.cstNodes.val ≤ before.cstNodes.val ∧
    after.dagNodes.val ≤ before.dagNodes.val)

instance decChangeSetMonotonicity (before after : ChangeSetMetrics) :
    Decidable (ChangeSetMonotonicity before after) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Strictly monotonic multi-file refactoring change set (`INV-TEMP-05`). -/
structure ChangeSet where
  filePatches : List FilePatchSet
  before      : ChangeSetMetrics
  after       : ChangeSetMetrics
  monotonic   : ChangeSetMonotonicity before after
  deriving Repr

namespace ChangeSet

def parse (filePatches : List FilePatchSet) (before after : ChangeSetMetrics) :
    Except String ChangeSet :=
  if h : ChangeSetMonotonicity before after then
    .ok ⟨filePatches, before, after, h⟩
  else
    .error "change set is not monotonic: neither CST/DAG nodes nor doctrine findings strictly decreased"

/-- Well-founded lexicographic measure `(cstNodes + dagNodes, doctrineFindings)`. -/
def metricsLexRank (m : ChangeSetMetrics) : Nat × Nat :=
  (m.cstNodes.val + m.dagNodes.val, m.doctrineFindings.val)

/-- Lexicographic rank `(cstNodes + dagNodes, doctrineFindings)` strictly decreases across every
    accepted `ChangeSet` (`INV-TEMP-05`).
    Enforces: INV-TEMP-05 -/
theorem rank_decreases (cs : ChangeSet) :
    Prod.Lex (· < ·) (· < ·) (metricsLexRank cs.after) (metricsLexRank cs.before) := by
  rcases cs.monotonic with ⟨hCst, hDag⟩ | ⟨hDag, hCst⟩ | ⟨hFind, hCst, hDag⟩
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · by_cases hSum : cs.after.cstNodes.val + cs.after.dagNodes.val <
        cs.before.cstNodes.val + cs.before.dagNodes.val
    · exact Prod.Lex.left _ _ hSum
    · have hEq : cs.after.cstNodes.val + cs.after.dagNodes.val =
          cs.before.cstNodes.val + cs.before.dagNodes.val := by omega
      simp only [metricsLexRank, hEq]
      exact Prod.Lex.right _ hFind

end ChangeSet

end AspergillusV2.SyntaxPatch
