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

/-- Convert `s` to `NonEmptyText`, falling back to `fallback` (proved non-empty) if `s` is empty. -/
def ofOr (fallback s : String) (h : fallback ≠ "" := by decide) : NonEmptyText :=
  if hs : s ≠ "" then ⟨s, hs⟩ else ⟨fallback, h⟩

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

/-- Maximum supported source file size in UTF-8 bytes (64 MiB). -/
def maxFileBytes : Nat := 67108864

/-- Validated UTF-8 byte offset within a bounded source buffer (`val ≤ maxFileBytes`). -/
structure ByteOffset where
  private mk ::
  val   : Nat
  valid : val ≤ maxFileBytes
  deriving Repr, DecidableEq

namespace ByteOffset

def zero : ByteOffset := ⟨0, by decide⟩

def parse (n : Nat) : Except String ByteOffset :=
  if h : n ≤ maxFileBytes then .ok ⟨n, h⟩
  else .error s!"byte offset {n} exceeds maxFileBytes ({maxFileBytes})"

def ofProof (n : Nat) (h : n ≤ maxFileBytes) : ByteOffset :=
  ⟨n, h⟩

@[simp] theorem zero_val : zero.val = 0 := rfl

@[simp] theorem ofProof_val (n : Nat) (h : n ≤ maxFileBytes) :
    (ofProof n h).val = n := rfl

@[simp] theorem parse_eq_ok_iff (n : Nat) (o : ByteOffset) :
    parse n = .ok o ↔ o.val = n := by
  rcases o with ⟨v, hv⟩
  unfold parse
  split <;> simp_all <;> omega

instance : BEq ByteOffset := ⟨fun a b => a.val == b.val⟩
instance : Ord ByteOffset := ⟨fun a b => compare a.val b.val⟩

end ByteOffset

/-- Validated UTF-8 source or replacement byte buffer (`raw.size ≤ maxFileBytes`). -/
structure SourceBytes where
  private mk ::
  raw   : ByteArray
  valid : raw.size ≤ maxFileBytes

namespace SourceBytes

def empty : SourceBytes := ⟨ByteArray.empty, by decide⟩

def parse (bs : ByteArray) : Except String SourceBytes :=
  if h : bs.size ≤ maxFileBytes then .ok ⟨bs, h⟩
  else .error s!"source byte length {bs.size} exceeds maxFileBytes ({maxFileBytes})"

def ofProof (bs : ByteArray) (h : bs.size ≤ maxFileBytes) : SourceBytes :=
  ⟨bs, h⟩

def size (sb : SourceBytes) : Nat := sb.raw.size

@[simp] theorem size_eq (sb : SourceBytes) : sb.size = sb.raw.size := rfl

@[simp] theorem empty_raw : empty.raw = ByteArray.empty := rfl

@[simp] theorem empty_size : empty.size = 0 := rfl

@[simp] theorem ofProof_raw (bs : ByteArray) (h : bs.size ≤ maxFileBytes) :
    (ofProof bs h).raw = bs := rfl

@[simp] theorem ofProof_size (bs : ByteArray) (h : bs.size ≤ maxFileBytes) :
    (ofProof bs h).size = bs.size := rfl

@[ext] theorem ext {a b : SourceBytes} (h : a.raw = b.raw) : a = b := by
  cases a; cases b; simp_all

instance : BEq SourceBytes := ⟨fun a b => a.raw.data == b.raw.data⟩

instance : DecidableEq SourceBytes := fun a b =>
  if h : a.raw.data = b.raw.data then
    isTrue (by
      rcases a with ⟨ra, _⟩
      rcases b with ⟨rb, _⟩
      have hba : ra = rb := by
        cases ra; cases rb; simp_all
      subst hba
      rfl)
  else
    isFalse (fun heq => h (by cases heq; rfl))

instance : Repr SourceBytes :=
  ⟨fun sb prec => Repr.addAppParen (Std.Format.text s!"SourceBytes({sb.raw.size} bytes)") prec⟩

end SourceBytes

end AspergillusV2.Types.Values
