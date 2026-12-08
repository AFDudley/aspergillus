/-!
  Proof-carrying atomic leaf wrappers (`AspergillusV2.Types.Values`).
  These single-constructor structures (each with `private mk` and a non-trivial
  validation proof) are the sole permitted carriers of raw primitives in
  `AspergillusV2.*`, enforced structurally by `AspergillusV2.TypeDoctrine`.
-/

namespace AspergillusV2.Types.Values

/-- Validated non-empty text atom. -/
structure NonEmptyText where
  private mk ::
  raw   : String
  valid : raw ≠ ""
  deriving Repr, DecidableEq

namespace NonEmptyText

def parse (s : String) : Except String NonEmptyText :=
  if h : s ≠ "" then .ok ⟨s, h⟩
  else .error "empty text is not a valid NonEmptyText"

def ofLiteral (s : String) (h : s ≠ "" := by decide) : NonEmptyText :=
  ⟨s, h⟩

private theorem append_left_ne_empty (pfx s : String) (h : pfx ≠ "") : pfx ++ s ≠ "" := by
  intro heq
  have hsz := congrArg String.utf8ByteSize heq
  simp [String.utf8ByteSize_append] at hsz
  exact h hsz.1

/-- Prepend a non-empty prefix to an arbitrary string without proof duplication at call sites. -/
def prepend (pfx : NonEmptyText) (s : String) : NonEmptyText :=
  ⟨pfx.raw ++ s, append_left_ne_empty pfx.raw s pfx.valid⟩

/-- Prepend a compile-time non-empty string literal to an arbitrary string. -/
def prependLiteral (pfx : String) (s : String) (h : pfx ≠ "" := by decide) : NonEmptyText :=
  ⟨pfx ++ s, append_left_ne_empty pfx s h⟩

@[simp] theorem prepend_raw (pfx : NonEmptyText) (s : String) :
    (pfx.prepend s).raw = pfx.raw ++ s := rfl

@[simp] theorem prependLiteral_raw (pfx s : String) (h : pfx ≠ "" := by decide) :
    (prependLiteral pfx s h).raw = pfx ++ s := rfl

instance : ToString NonEmptyText := ⟨fun t => t.raw⟩
instance : BEq NonEmptyText := ⟨fun a b => a.raw == b.raw⟩
instance : Ord NonEmptyText := ⟨fun a b => compare a.raw b.raw⟩

end NonEmptyText

end AspergillusV2.Types.Values
