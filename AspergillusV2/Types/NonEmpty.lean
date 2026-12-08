/-!
  Non-empty collection container (`AspergillusV2.Types.NonEmpty`).
  Absorbs non-emptiness invariants directly by construction.
-/

namespace AspergillusV2.Types

/-- Non-empty list container (`length ≥ 1` by construction). -/
structure NonEmpty (α : Type) where
  head : α
  tail : List α
  deriving Repr, BEq, DecidableEq

namespace NonEmpty

def singleton {α : Type} (x : α) : NonEmpty α :=
  ⟨x, []⟩

def toList {α : Type} (xs : NonEmpty α) : List α :=
  xs.head :: xs.tail

def fromList {α : Type} : List α → Except String (NonEmpty α)
  | [] => .error "expected non-empty list"
  | x :: xs => .ok ⟨x, xs⟩

def map {α β : Type} (f : α → β) (xs : NonEmpty α) : NonEmpty β :=
  ⟨f xs.head, xs.tail.map f⟩

def mapM {m : Type → Type} [Monad m] {α β : Type} (f : α → m β) (xs : NonEmpty α) : m (NonEmpty β) := do
  let h ← f xs.head
  let t ← xs.tail.mapM f
  pure ⟨h, t⟩

def appendList {α : Type} (xs : NonEmpty α) (ys : List α) : NonEmpty α :=
  ⟨xs.head, xs.tail ++ ys⟩

def append {α : Type} (xs ys : NonEmpty α) : NonEmpty α :=
  ⟨xs.head, xs.tail ++ ys.toList⟩

def length {α : Type} (xs : NonEmpty α) : Nat :=
  1 + xs.tail.length

theorem length_pos {α : Type} (xs : NonEmpty α) : 0 < xs.length := by
  unfold length; omega

@[simp] theorem toList_ne_nil {α : Type} (xs : NonEmpty α) : xs.toList ≠ [] := by
  simp [toList]

end NonEmpty

end AspergillusV2.Types
