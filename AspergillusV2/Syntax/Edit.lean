import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Span

/-!
  Atomic multi-span byte edits (`AspergillusV2.Syntax.Edit`).
  `DisjointSpans` carries a sorted, non-overlapping edit list by construction;
  `applyDisjointEdits` applies it to a source string in one pass and fails closed
  on out-of-range or non-UTF-8-boundary spans (never clips).
  Consumed by the refactoring and contraction layers; see `docs/roadmap.md` §4 Phase 1.
-/

namespace AspergillusV2.Syntax

open AspergillusV2.Types.Values

/-- Closed replacement: delete the span, or substitute non-empty text. -/
inductive ReplacementText where
  | delete
  | replace (text : NonEmptyText)
  deriving Repr, BEq, DecidableEq

namespace ReplacementText

def bytes : ReplacementText → ByteArray
  | .delete => ByteArray.empty
  | .replace t => t.raw.toByteArray

@[simp] theorem bytes_delete : bytes .delete = ByteArray.empty := rfl
@[simp] theorem bytes_replace (t : NonEmptyText) : bytes (.replace t) = t.raw.toByteArray := rfl

end ReplacementText

/-- Replace the bytes of `span` with `replacement`. -/
structure SpanEdit where
  span        : ByteSpan
  replacement : ReplacementText
  deriving Repr, BEq, DecidableEq

/-- Adjacent edits are ordered and non-overlapping (touching is allowed). -/
def SortedDisjoint : List SpanEdit → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.span.stop ≤ b.span.start ∧ SortedDisjoint (b :: rest)

instance decSortedDisjoint : (l : List SpanEdit) → Decidable (SortedDisjoint l)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | a :: b :: rest =>
    have := decSortedDisjoint (b :: rest)
    inferInstanceAs (Decidable (a.span.stop ≤ b.span.start ∧ SortedDisjoint (b :: rest)))

@[simp] theorem sortedDisjoint_nil : SortedDisjoint [] := trivial
@[simp] theorem sortedDisjoint_singleton (e : SpanEdit) : SortedDisjoint [e] := trivial

@[simp] theorem sortedDisjoint_cons_cons (a b : SpanEdit) (rest : List SpanEdit) :
    SortedDisjoint (a :: b :: rest) ↔ a.span.stop ≤ b.span.start ∧ SortedDisjoint (b :: rest) :=
  Iff.rfl

/-- Every earlier edit ends before every later edit begins. -/
theorem SortedDisjoint.pairwise : ∀ {l : List SpanEdit}, SortedDisjoint l →
    l.Pairwise (fun a b => a.span.stop ≤ b.span.start)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    have ih := SortedDisjoint.pairwise hrest
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab
    · have := (List.pairwise_cons.mp ih).1 x hx
      have := b.span.valid
      omega

/-- A sorted, non-overlapping edit list. -/
structure DisjointSpans where
  edits : List SpanEdit
  valid : SortedDisjoint edits

namespace DisjointSpans

def empty : DisjointSpans := ⟨[], trivial⟩

def singleton (e : SpanEdit) : DisjointSpans := ⟨[e], trivial⟩

private def editLe (a b : SpanEdit) : Bool :=
  a.span.start < b.span.start || (a.span.start == b.span.start && a.span.stop ≤ b.span.stop)

/-- Sort by `(start, stop)`, then refuse any overlap. -/
def fromList (edits : List SpanEdit) : Except String DisjointSpans :=
  let sorted := edits.mergeSort editLe
  if h : SortedDisjoint sorted then .ok ⟨sorted, h⟩
  else .error "overlapping edit spans"

/-- Total length of bytes removed by pure deletions. -/
def totalDeletedBytes (ds : DisjointSpans) : Nat :=
  ds.edits.foldl (fun acc e => match e.replacement with
    | .delete => acc + e.span.length
    | .replace _ => acc) 0

@[simp] theorem edits_empty : empty.edits = [] := rfl
@[simp] theorem edits_singleton (e : SpanEdit) : (singleton e).edits = [e] := rfl
@[simp] theorem totalDeletedBytes_empty : empty.totalDeletedBytes = 0 := rfl

/-- Non-overlapping edits that have both ordered; the order of `[a, b]` is irrelevant. -/
theorem fromList_rejects_overlap (a b : SpanEdit)
    (h : a.span.start < b.span.stop ∧ b.span.start < a.span.stop) :
    ∃ e, fromList [a, b] = .error e := by
  have ha := a.span.valid
  have hb := b.span.valid
  have hnot : ¬ SortedDisjoint ([a, b].mergeSort editLe) := by
    simp [editLe]
    split <;> simp [SortedDisjoint] <;> omega
  simp only [fromList, hnot, dite_false]
  exact ⟨_, rfl⟩

end DisjointSpans

/-- Bytes of `bs` from `cursor` through all edits. Total; bounds are checked by the caller. -/
private def applyFrom (bs : ByteArray) : Nat → ByteArray → List SpanEdit → ByteArray
  | cursor, acc, [] => acc ++ bs.extract cursor bs.size
  | cursor, acc, e :: es =>
    applyFrom bs e.span.stop
      (acc ++ bs.extract cursor e.span.start ++ e.replacement.bytes) es

/-- Every edit lies inside `src` with both endpoints on UTF-8 character boundaries. -/
private def editsInBounds (src : String) (es : List SpanEdit) : Bool :=
  es.all fun e =>
    e.span.stop ≤ src.utf8ByteSize
      && (String.Pos.Raw.mk e.span.start).isValid src
      && (String.Pos.Raw.mk e.span.stop).isValid src

/-- Apply all edits atomically against the original byte offsets of `src`. -/
def applyDisjointEdits (src : String) (ds : DisjointSpans) : Except String String :=
  if editsInBounds src ds.edits then
    match String.fromUTF8? (applyFrom src.toByteArray 0 ByteArray.empty ds.edits) with
    | some out => .ok out
    | none => .error "edit result is not valid UTF-8"
  else .error "edit span out of range or not on a UTF-8 boundary"

theorem applyDisjointEdits_empty (src : String) :
    applyDisjointEdits src DisjointSpans.empty = .ok src := by
  have hext : src.toByteArray.extract 0 src.utf8ByteSize = src.toByteArray := by
    apply ByteArray.ext
    simp
  simp [applyDisjointEdits, editsInBounds, DisjointSpans.empty, applyFrom, hext,
    String.fromUTF8?]
  have hs : String.fromUTF8 src.toByteArray src.isValidUTF8 = src := by
    apply String.toByteArray_inj.mp
    rfl
  have hv := src.isValidUTF8
  simp [hs, hv]

private theorem foldl_deleted_gt (es : List SpanEdit) (acc : Nat) (e : SpanEdit)
    (he : e ∈ es) (hdel : e.replacement = .delete) (hpos : 0 < e.span.length) :
    acc < es.foldl (fun acc e => match e.replacement with
      | .delete => acc + e.span.length
      | .replace _ => acc) acc := by
  induction es generalizing acc with
  | nil => simp at he
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | hx
    · have hmono : ∀ (l : List SpanEdit) (a : Nat), a ≤ l.foldl (fun acc e => match e.replacement with
          | .delete => acc + e.span.length
          | .replace _ => acc) a := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons y ys ihy =>
          intro a
          simp only [List.foldl_cons]
          refine Nat.le_trans ?_ (ihy _)
          cases y.replacement <;> simp
      refine Nat.lt_of_lt_of_le ?_ (hmono xs _)
      simp [hdel]
      have hp := hpos; simp only [ByteSpan.length_eq] at hp
      omega
    · exact Nat.lt_of_le_of_lt (by cases x.replacement <;> simp) (ih _ hx)

/-- A non-empty pure deletion contributes to the removed-byte total. -/
theorem DisjointSpans.totalDeletedBytes_pos_of_nonempty_delete (ds : DisjointSpans)
    (e : SpanEdit) (he : e ∈ ds.edits) (hdel : e.replacement = .delete)
    (hpos : 0 < e.span.length) : 0 < ds.totalDeletedBytes :=
  foldl_deleted_gt ds.edits 0 e he hdel hpos

end AspergillusV2.Syntax
