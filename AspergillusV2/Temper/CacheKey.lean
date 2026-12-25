import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Digest

/-!
  Pure content-addressed cache key engine (`AspergillusV2.Temper.CacheKey`).

  Implements:
  - Total pure FIPS 180-4 SHA-256 returning a proof-carrying `ContentDigest` (zero `IO`, zero
    `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero hardcoded fuel, zero `!`,
    zero `getD`/`headD`/`getLastD`/`getDM`/`panic*`).
  - Closed domain cache-input records (`DeclCacheRole`, `DepDigestEntry`, `ModuleCacheInputs`,
    `DeclCacheInputs`) with zero raw primitives.
  - Canonical length-prefixed injective preimage framing using base-128 self-delimiting varints
    with deterministic sorting of `depDigests` and explicit domain-separation tags.
  - Kernel-proved theorems:
    - `encodeVarNat_append_injective`
    - `encodeFieldBytes_append_injective`
    - `encodeFramedFields_injective`
    - `encodeModuleCachePreimage_injective`
    - `encodeDeclCachePreimage_injective`
    - `encodeModule_ne_decl`
    - `sha256_empty` & `sha256_abc` (NIST FIPS 180-4 test vectors).
-/

namespace AspergillusV2.Temper.CacheKey

open AspergillusV2.Types.Values

/-! ### Section 1: Pure FIPS 180-4 SHA-256 -/

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def ch32 (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

private def maj32 (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

private def bigSigma0 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

private def bigSigma1 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

private def smallSigma0 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

private def smallSigma1 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

/-- The 64 FIPS 180-4 SHA-256 round constants. -/
private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

/-- FIPS 180-4 SHA-256 working state (8 x 32-bit words as a flat tuple, zero raw struct fields). -/
private abbrev Sha256State :=
  UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32

private abbrev mkState (h0 h1 h2 h3 h4 h5 h6 h7 : UInt32) : Sha256State :=
  (h0, h1, h2, h3, h4, h5, h6, h7)

private def eqSha256State (a b : Sha256State) : Decidable (a = b) :=
  let (a0, a1, a2, a3, a4, a5, a6, a7) := a
  let (b0, b1, b2, b3, b4, b5, b6, b7) := b
  if h : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 then
    isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl)
  else
    isFalse (fun heq => h (by cases heq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

local instance : DecidableEq Sha256State := eqSha256State

private def sha256InitState : Sha256State :=
  mkState 0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a 0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19

private def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

private def wordAt (arr : Array UInt32) (i : Nat) : UInt32 :=
  if h : i < arr.size then arr[i] else 0

private def readU32BE (bs : ByteArray) (off : Nat) : UInt32 :=
  ((byteAt bs off).toUInt32 <<< 24) |||
  ((byteAt bs (off + 1)).toUInt32 <<< 16) |||
  ((byteAt bs (off + 2)).toUInt32 <<< 8) |||
  (byteAt bs (off + 3)).toUInt32

private def fillInitialWords (bs : ByteArray) (blockOff : Nat) :
    Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, w => w
  | rem + 1, idx, w =>
    let v := readU32BE bs (blockOff + idx * 4)
    let w' := if hi : idx < w.size then w.set idx v hi else w
    fillInitialWords bs blockOff rem (idx + 1) w'

private def expandSchedule : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, w => w
  | rem + 1, idx, w =>
    let s0 := smallSigma0 (wordAt w (idx - 15))
    let s1 := smallSigma1 (wordAt w (idx - 2))
    let v := wordAt w (idx - 16) + s0 + wordAt w (idx - 7) + s1
    let w' := if hi : idx < w.size then w.set idx v hi else w
    expandSchedule rem (idx + 1) w'

private def compressRounds : Nat → Nat → Array UInt32 →
    UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Sha256State
  | 0, _, _, a, b, c, d, e, f, g, h =>
    mkState a b c d e f g h
  | rem + 1, idx, w, a, b, c, d, e, f, g, h =>
    let t1 := h + bigSigma1 e + ch32 e f g + wordAt sha256K idx + wordAt w idx
    let t2 := bigSigma0 a + maj32 a b c
    compressRounds rem (idx + 1) w (t1 + t2) a b c (d + t1) e f g

private def compressBlock (st : Sha256State) (bs : ByteArray) (blockOff : Nat)
    (scratchW : Array UInt32) : Sha256State × Array UInt32 :=
  let (h0, h1, h2, h3, h4, h5, h6, h7) := st
  let w1 := fillInitialWords bs blockOff 16 0 scratchW
  let w2 := expandSchedule 48 16 w1
  let (d0, d1, d2, d3, d4, d5, d6, d7) := compressRounds 64 0 w2 h0 h1 h2 h3 h4 h5 h6 h7
  (mkState (h0 + d0) (h1 + d1) (h2 + d2) (h3 + d3) (h4 + d4) (h5 + d5) (h6 + d6) (h7 + d7), w2)

private def compressFullBlocks (bs : ByteArray) :
    Nat → Nat → Sha256State → Array UInt32 → Sha256State × Array UInt32
  | 0, _, st, scratchW => (st, scratchW)
  | rem + 1, idx, st, scratchW =>
    let (st', w') := compressBlock st bs (idx * 64) scratchW
    compressFullBlocks bs rem (idx + 1) st' w'

/-- Build the 1-or-2 final padded FIPS 180-4 blocks (64 or 128 bytes) without copying `bs`. -/
private def buildPaddedTail (bs : ByteArray) : ByteArray :=
  let msgLen := bs.size
  let fullBlocks := msgLen / 64
  let tailStart := fullBlocks * 64
  let rem := msgLen % 64
  let padLen := if rem < 56 then 64 else 128
  let bitLen : UInt64 := msgLen.toUInt64 * 8
  ByteArray.mk <| Array.ofFn fun (i : Fin padLen) =>
    if i.val < rem then
      byteAt bs (tailStart + i.val)
    else if i.val == rem then
      (0x80 : UInt8)
    else if i.val ≥ padLen - 8 then
      let shift : UInt64 := ((padLen - 1 - i.val) * 8).toUInt64
      ((bitLen >>> shift) &&& 0xFF).toUInt8
    else
      (0 : UInt8)

private def u32ToBytesBE (x : UInt32) : List UInt8 :=
  [ ((x >>> 24) &&& 0xFF).toUInt8
  , ((x >>> 16) &&& 0xFF).toUInt8
  , ((x >>> 8) &&& 0xFF).toUInt8
  , (x &&& 0xFF).toUInt8 ]

private def stateToBytes (st : Sha256State) : List UInt8 :=
  let (h0, h1, h2, h3, h4, h5, h6, h7) := st
  u32ToBytesBE h0 ++ u32ToBytesBE h1 ++
  u32ToBytesBE h2 ++ u32ToBytesBE h3 ++
  u32ToBytesBE h4 ++ u32ToBytesBE h5 ++
  u32ToBytesBE h6 ++ u32ToBytesBE h7

private theorem stateToBytes_length (st : Sha256State) : (stateToBytes st).length = 32 := by
  simp [stateToBytes, u32ToBytesBE]

private def sha256DigestBytes (bs : ByteArray) : List UInt8 :=
  let fullBlocks := bs.size / 64
  let initW := Array.replicate 64 (0 : UInt32)
  let (st1, w1) := compressFullBlocks bs fullBlocks 0 sha256InitState initW
  let tail := buildPaddedTail bs
  let tailBlocks := tail.size / 64
  let (st2, _) := compressFullBlocks tail tailBlocks 0 st1 w1
  stateToBytes st2

private theorem sha256DigestBytes_length (bs : ByteArray) :
    (sha256DigestBytes bs).length = 32 := by
  unfold sha256DigestBytes
  exact stateToBytes_length _

private def hexDigits : Array Char :=
  #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

private theorem hexDigits_size : hexDigits.size = 16 := rfl

private theorem hexDigits_all_hex : hexDigits.toList.all isLowerHexChar = true := by decide

/-- Map a 4-bit nibble (`n % 16`) to its lowercase ASCII hex digit via table lookup. -/
private def nibbleHexChar (n : Nat) : Char :=
  hexDigits[n % 16]'(by rw [hexDigits_size]; exact Nat.mod_lt n (by omega))

private theorem nibbleHexChar_valid (n : Nat) : isLowerHexChar (nibbleHexChar n) = true := by
  unfold nibbleHexChar
  have hmem : hexDigits[n % 16]'(by rw [hexDigits_size]; exact Nat.mod_lt n (by omega)) ∈
      hexDigits.toList := by
    exact Array.getElem_mem_toList _
  exact List.all_eq_true.mp hexDigits_all_hex _ hmem

private def byteToHexChars (b : UInt8) : List Char :=
  [nibbleHexChar (b.toNat / 16), nibbleHexChar (b.toNat % 16)]

private def bytesToHexChars (bs : List UInt8) : List Char :=
  bs.flatMap byteToHexChars

private theorem bytesToHexChars_length (bs : List UInt8) :
    (bytesToHexChars bs).length = bs.length * 2 := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [bytesToHexChars, List.flatMap_cons, List.length_append, byteToHexChars,
      List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem bytesToHexChars_all_hex (bs : List UInt8) :
    (bytesToHexChars bs).all isLowerHexChar = true := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [bytesToHexChars, List.flatMap_cons, List.all_append, byteToHexChars,
      List.all_cons, List.all_nil, nibbleHexChar_valid, Bool.and_true, Bool.true_and] at ih ⊢
    exact ih

/-- Compute the FIPS 180-4 SHA-256 digest of `bs` as a proof-carrying `ContentDigest`. -/
def sha256 (bs : ByteArray) : ContentDigest :=
  let rawBytes := sha256DigestBytes bs
  let chars := bytesToHexChars rawBytes
  ContentDigest.ofProof (String.ofList chars) ⟨by
    rw [String.length_ofList, bytesToHexChars_length, sha256DigestBytes_length],
    by
      rw [String.toList_ofList]
      exact bytesToHexChars_all_hex rawBytes⟩

/-! ### Section 2: Closed Domain Cache Key Input Types (Zero Raw Primitives) -/

/-- Closed role classification for declaration-level fixpoint caching. -/
inductive DeclCacheRole where
  | regular
  | protectedDecl
  | rewrittenOrBloated
  deriving Repr, BEq, DecidableEq

namespace DeclCacheRole

/-- Exhaustive list of all `DeclCacheRole` constructors. -/
def all : List DeclCacheRole := [.regular, .protectedDecl, .rewrittenOrBloated]

/-- Canonical non-empty wire/framing tag for each `DeclCacheRole`. -/
def code : DeclCacheRole → NonEmptyText
  | .regular            => NonEmptyText.ofLiteral "regular"
  | .protectedDecl      => NonEmptyText.ofLiteral "protected"
  | .rewrittenOrBloated => NonEmptyText.ofLiteral "rewrittenOrBloated"

theorem mem_all (r : DeclCacheRole) : r ∈ all := by
  cases r <;> simp [all]

theorem all_nodup : all.Nodup := by decide

theorem code_injective {a b : DeclCacheRole} (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

end DeclCacheRole

/-- Content digest of a single upstream imported module's `.olean` artifact. -/
structure DepDigestEntry where
  moduleName  : NonEmptyText
  oleanDigest : ContentDigest
  deriving Repr, BEq, DecidableEq

/-- Full closed input record for content-addressed module-level fixpoint caching. -/
structure ModuleCacheInputs where
  aspergillusBinDigest     : ContentDigest
  leanToolchainDigest      : ContentDigest
  depDigests               : List DepDigestEntry
  moduleSourceDigest       : ContentDigest
  protectedRootsDigest     : ContentDigest
  rewrittenOrBloatedDigest : ContentDigest
  glossaryDigest           : ContentDigest
  deriving Repr, BEq, DecidableEq

/-- Full closed input record for content-addressed declaration-level fixpoint caching. -/
structure DeclCacheInputs where
  moduleEnvDigest  : ContentDigest
  declName         : NonEmptyText
  declSourceDigest : ContentDigest
  declRole         : DeclCacheRole
  deriving Repr, BEq, DecidableEq

/-- Full closed input record for content-addressed repo-level fixpoint caching. -/
structure RepoCacheKeyInputs where
  aspergillusBinDigest : ContentDigest
  leanToolchainDigest  : ContentDigest
  lakefileDigest       : ContentDigest
  invariantsDigest     : ContentDigest
  glossaryDigest       : ContentDigest
  sourceFiles          : List (NonEmptyText × ContentDigest)
  deriving Repr, BEq, DecidableEq

/-! ### Section 3: Canonical Length-Prefixed Injective Preimage Framing -/

/-- Canonical unsigned base-128 self-delimiting varint encoding (`0x80` continuation bit). -/
def encodeVarNat (n : Nat) : List UInt8 :=
  if _h : n < 128 then
    [n.toUInt8]
  else
    ((n % 128) + 128).toUInt8 :: encodeVarNat (n / 128)
termination_by n
decreasing_by omega

private theorem varNat_byte_lt_128 {n : Nat} (h : n < 128) : n.toUInt8.toNat = n := by
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show n < 256 by omega)]

private theorem varNat_cont_byte_val (n : Nat) :
    ((n % 128) + 128).toUInt8.toNat = (n % 128) + 128 := by
  have hlt : (n % 128) + 128 < 256 := by omega
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]

/-- Prefix-free injectivity of `encodeVarNat`: identical concatenated encodings imply
    both the encoded natural numbers and remaining suffixes are equal. -/
theorem encodeVarNat_append_injective :
    ∀ {n m : Nat} {r₁ r₂ : List UInt8},
      encodeVarNat n ++ r₁ = encodeVarNat m ++ r₂ → n = m ∧ r₁ = r₂
  | n, m, r₁, r₂, h => by
    unfold encodeVarNat at h
    split at h <;> split at h
    · rename_i hn hm
      simp only [List.singleton_append, List.cons.injEq] at h
      have hval : n.toUInt8.toNat = m.toUInt8.toNat := congrArg UInt8.toNat h.1
      rw [varNat_byte_lt_128 hn, varNat_byte_lt_128 hm] at hval
      exact ⟨hval, h.2⟩
    · rename_i hn hm
      simp only [List.cons_append, List.cons.injEq] at h
      have hval : n.toUInt8.toNat = ((m % 128) + 128).toUInt8.toNat := congrArg UInt8.toNat h.1
      rw [varNat_byte_lt_128 hn, varNat_cont_byte_val m] at hval
      omega
    · rename_i hn hm
      simp only [List.cons_append, List.cons.injEq] at h
      have hval : ((n % 128) + 128).toUInt8.toNat = m.toUInt8.toNat := congrArg UInt8.toNat h.1
      rw [varNat_cont_byte_val n, varNat_byte_lt_128 hm] at hval
      omega
    · rename_i hn hm
      simp only [List.cons_append, List.cons.injEq] at h
      have hval : ((n % 128) + 128).toUInt8.toNat = ((m % 128) + 128).toUInt8.toNat :=
        congrArg UInt8.toNat h.1
      rw [varNat_cont_byte_val n, varNat_cont_byte_val m] at hval
      have ⟨hq, hr⟩ := encodeVarNat_append_injective h.2
      exact ⟨by omega, hr⟩
termination_by n _ _ _ _ => n
decreasing_by omega

/-- Encode a byte slice prefixed by its canonical base-128 length varint. -/
def encodeFieldBytes (bs : List UInt8) : List UInt8 :=
  encodeVarNat bs.length ++ bs

/-- Prefix-free injectivity of `encodeFieldBytes`. -/
theorem encodeFieldBytes_append_injective {a b r₁ r₂ : List UInt8}
    (h : encodeFieldBytes a ++ r₁ = encodeFieldBytes b ++ r₂) :
    a = b ∧ r₁ = r₂ := by
  unfold encodeFieldBytes at h
  simp only [List.append_assoc] at h
  have ⟨hlen, hrest⟩ := encodeVarNat_append_injective h
  exact List.append_inj hrest hlen

private theorem encodeFieldsStream_injective :
    ∀ {xs ys : List (List UInt8)},
      xs.length = ys.length →
      xs.flatMap encodeFieldBytes = ys.flatMap encodeFieldBytes →
      xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, h => by
    simp only [List.flatMap_cons] at h
    have ⟨hxy, hrest⟩ := encodeFieldBytes_append_injective h
    have htail := encodeFieldsStream_injective (Nat.succ.inj hlen) hrest
    rw [hxy, htail]

/-- Encode a list of byte fields with an outer count varint and per-field length prefixes. -/
def encodeFramedFields (fields : List (List UInt8)) : List UInt8 :=
  encodeVarNat fields.length ++ fields.flatMap encodeFieldBytes

/-- Full injectivity of `encodeFramedFields`: zero separator or boundary collisions. -/
theorem encodeFramedFields_injective {xs ys : List (List UInt8)}
    (h : encodeFramedFields xs = encodeFramedFields ys) : xs = ys := by
  unfold encodeFramedFields at h
  have ⟨hlen, hstream⟩ := encodeVarNat_append_injective h
  exact encodeFieldsStream_injective hlen hstream

private def strToBytes (s : String) : List UInt8 :=
  s.toUTF8.data.toList

private theorem strToBytes_injective {a b : String} (h : strToBytes a = strToBytes b) : a = b := by
  unfold strToBytes at h
  have hba : a.toUTF8 = b.toUTF8 := by
    cases ha : a.toUTF8; cases hb : b.toUTF8
    simp only [ha, hb] at h
    have harr : _ = _ := congrArg List.toArray h
    simpa using harr
  rw [String.toUTF8_eq_toByteArray, String.toUTF8_eq_toByteArray] at hba
  exact String.toByteArray_inj.mp hba

private theorem nonEmptyText_bytes_injective {a b : NonEmptyText}
    (h : strToBytes a.raw = strToBytes b.raw) : a = b := by
  rcases a with ⟨ra, ha⟩
  rcases b with ⟨rb, hb⟩
  have heq := strToBytes_injective h
  subst heq
  rfl

private theorem contentDigest_bytes_injective {a b : ContentDigest}
    (h : strToBytes a.raw = strToBytes b.raw) : a = b :=
  ContentDigest.ext (strToBytes_injective h)

private def depDigestEntryLe (a b : DepDigestEntry) : Bool :=
  a.moduleName.raw < b.moduleName.raw ||
  (a.moduleName.raw == b.moduleName.raw && a.oleanDigest.raw ≤ b.oleanDigest.raw)

/-- Deterministically sort upstream module dependency digests by `(moduleName, oleanDigest)`. -/
def sortDepDigests (deps : List DepDigestEntry) : List DepDigestEntry :=
  deps.mergeSort depDigestEntryLe

/-- Normalize `ModuleCacheInputs` by canonically sorting `depDigests`. -/
def normalizeModuleCacheInputs (inp : ModuleCacheInputs) : ModuleCacheInputs :=
  { inp with depDigests := sortDepDigests inp.depDigests }

private def moduleDomainTag : List UInt8 := strToBytes "aspergillus-temper-mod-v1"
private def declDomainTag : List UInt8 := strToBytes "aspergillus-temper-decl-v1"
private def repoDomainTag : List UInt8 := strToBytes "aspergillus.temper.repo.v1"

private def repoSourceEntryLe (a b : NonEmptyText × ContentDigest) : Bool :=
  a.1.raw < b.1.raw || (a.1.raw == b.1.raw && a.2.raw ≤ b.2.raw)

/-- Deterministically sort repo source file entries by `(relativePath, contentDigest)`. -/
def sortRepoSourceFiles (files : List (NonEmptyText × ContentDigest)) :
    List (NonEmptyText × ContentDigest) :=
  files.mergeSort repoSourceEntryLe

/-- Normalize `RepoCacheKeyInputs` by canonically sorting `sourceFiles`. -/
def normalizeRepoCacheKeyInputs (inp : RepoCacheKeyInputs) : RepoCacheKeyInputs :=
  { inp with sourceFiles := sortRepoSourceFiles inp.sourceFiles }

private def encodeRepoSourcesBytes (files : List (NonEmptyText × ContentDigest)) : List UInt8 :=
  encodeFramedFields (files.flatMap fun (p, d) => [strToBytes p.raw, strToBytes d.raw])

private theorem repoSourcePairList_injective :
    ∀ {xs ys : List (NonEmptyText × ContentDigest)},
      xs.flatMap (fun (p, d) => [strToBytes p.raw, strToBytes d.raw]) =
      ys.flatMap (fun (p, d) => [strToBytes p.raw, strToBytes d.raw]) →
      xs = ys
  | [], [], _ => rfl
  | (xp, xd) :: xs, (yp, yd) :: ys, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    have hp := nonEmptyText_bytes_injective h.1
    have hd := contentDigest_bytes_injective h.2.1
    have hxs := repoSourcePairList_injective h.2.2
    rw [hp, hd, hxs]

private theorem encodeRepoSourcesBytes_injective {xs ys : List (NonEmptyText × ContentDigest)}
    (h : encodeRepoSourcesBytes xs = encodeRepoSourcesBytes ys) : xs = ys :=
  repoSourcePairList_injective (encodeFramedFields_injective h)

private def encodeDepsBytes (deps : List DepDigestEntry) : List UInt8 :=
  encodeFramedFields (deps.flatMap fun d => [strToBytes d.moduleName.raw, strToBytes d.oleanDigest.raw])

private theorem depPairList_injective :
    ∀ {xs ys : List DepDigestEntry},
      xs.flatMap (fun d => [strToBytes d.moduleName.raw, strToBytes d.oleanDigest.raw]) =
      ys.flatMap (fun d => [strToBytes d.moduleName.raw, strToBytes d.oleanDigest.raw]) →
      xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    have hm := nonEmptyText_bytes_injective h.1
    have hd := contentDigest_bytes_injective h.2.1
    have hxs := depPairList_injective h.2.2
    rcases x with ⟨xm, xd⟩; rcases y with ⟨ym, yd⟩
    dsimp only at hm hd
    rw [hm, hd, hxs]

private theorem encodeDepsBytes_injective {xs ys : List DepDigestEntry}
    (h : encodeDepsBytes xs = encodeDepsBytes ys) : xs = ys :=
  depPairList_injective (encodeFramedFields_injective h)

private def moduleCacheFields (inp : ModuleCacheInputs) : List (List UInt8) :=
  let norm := normalizeModuleCacheInputs inp
  [ moduleDomainTag
  , strToBytes norm.aspergillusBinDigest.raw
  , strToBytes norm.leanToolchainDigest.raw
  , encodeDepsBytes norm.depDigests
  , strToBytes norm.moduleSourceDigest.raw
  , strToBytes norm.protectedRootsDigest.raw
  , strToBytes norm.rewrittenOrBloatedDigest.raw
  , strToBytes norm.glossaryDigest.raw ]

private def declCacheFields (inp : DeclCacheInputs) : List (List UInt8) :=
  [ declDomainTag
  , strToBytes inp.moduleEnvDigest.raw
  , strToBytes inp.declName.raw
  , strToBytes inp.declSourceDigest.raw
  , strToBytes inp.declRole.code.raw ]

private def repoCacheFields (inp : RepoCacheKeyInputs) : List (List UInt8) :=
  let norm := normalizeRepoCacheKeyInputs inp
  [ repoDomainTag
  , strToBytes norm.aspergillusBinDigest.raw
  , strToBytes norm.leanToolchainDigest.raw
  , strToBytes norm.lakefileDigest.raw
  , strToBytes norm.invariantsDigest.raw
  , strToBytes norm.glossaryDigest.raw
  , encodeRepoSourcesBytes norm.sourceFiles ]

private theorem list_toByteArray_injective {xs ys : List UInt8}
    (h : xs.toByteArray = ys.toByteArray) : xs = ys := by
  have hd : xs.toByteArray.data.toList = ys.toByteArray.data.toList :=
    congrArg (fun b : ByteArray => b.data.toList) h
  simpa using hd

/-- Canonical length-prefixed preimage bytes for a module-level cache key. -/
def encodeModuleCachePreimage (inp : ModuleCacheInputs) : ByteArray :=
  (encodeFramedFields (moduleCacheFields inp)).toByteArray

/-- Canonical length-prefixed preimage bytes for a declaration-level cache key. -/
def encodeDeclCachePreimage (inp : DeclCacheInputs) : ByteArray :=
  (encodeFramedFields (declCacheFields inp)).toByteArray

/-- Canonical length-prefixed preimage bytes for a repo-level fixpoint cache key. -/
def encodeRepoCachePreimage (inp : RepoCacheKeyInputs) : ByteArray :=
  (encodeFramedFields (repoCacheFields inp)).toByteArray

/-- Injectivity of `encodeModuleCachePreimage` up to `normalizeModuleCacheInputs`:
    if two inputs encode to the same bytes, every normalized field is identical. -/
theorem encodeModuleCachePreimage_injective {a b : ModuleCacheInputs}
    (h : encodeModuleCachePreimage a = encodeModuleCachePreimage b) :
    normalizeModuleCacheInputs a = normalizeModuleCacheInputs b := by
  have hfields := encodeFramedFields_injective (list_toByteArray_injective h)
  simp only [moduleCacheFields, List.cons.injEq, and_true, true_and] at hfields
  have hbin := contentDigest_bytes_injective hfields.1
  have htc  := contentDigest_bytes_injective hfields.2.1
  have hdep := encodeDepsBytes_injective hfields.2.2.1
  have hsrc := contentDigest_bytes_injective hfields.2.2.2.1
  have hprt := contentDigest_bytes_injective hfields.2.2.2.2.1
  have hrew := contentDigest_bytes_injective hfields.2.2.2.2.2.1
  have hglo := contentDigest_bytes_injective hfields.2.2.2.2.2.2
  cases na : normalizeModuleCacheInputs a
  cases nb : normalizeModuleCacheInputs b
  simp only [na, nb] at hbin htc hdep hsrc hprt hrew hglo
  simp [hbin, htc, hdep, hsrc, hprt, hrew, hglo]

/-- Unconditional injectivity of `encodeDeclCachePreimage`. -/
theorem encodeDeclCachePreimage_injective {a b : DeclCacheInputs}
    (h : encodeDeclCachePreimage a = encodeDeclCachePreimage b) : a = b := by
  have hfields := encodeFramedFields_injective (list_toByteArray_injective h)
  simp only [declCacheFields, List.cons.injEq, and_true, true_and] at hfields
  have henv := contentDigest_bytes_injective hfields.1
  have hnm  := nonEmptyText_bytes_injective hfields.2.1
  have hsrc := contentDigest_bytes_injective hfields.2.2.1
  have hrol := DeclCacheRole.code_injective (nonEmptyText_bytes_injective hfields.2.2.2)
  cases a; cases b
  dsimp only at henv hnm hsrc hrol
  rw [henv, hnm, hsrc, hrol]

/-- Domain separation: no module-level cache preimage ever collides with a declaration-level one. -/
theorem encodeModule_ne_decl (m : ModuleCacheInputs) (d : DeclCacheInputs) :
    encodeModuleCachePreimage m ≠ encodeDeclCachePreimage d := by
  intro h
  have hfields := encodeFramedFields_injective (list_toByteArray_injective h)
  simp only [moduleCacheFields, declCacheFields, List.cons.injEq] at hfields
  exact absurd hfields.1 (by decide)

/-- Injectivity of `encodeRepoCachePreimage` up to `normalizeRepoCacheKeyInputs`:
    if two inputs encode to the same bytes, every normalized field is identical. -/
theorem encodeRepoCachePreimage_injective {a b : RepoCacheKeyInputs}
    (h : encodeRepoCachePreimage a = encodeRepoCachePreimage b) :
    normalizeRepoCacheKeyInputs a = normalizeRepoCacheKeyInputs b := by
  have hfields := encodeFramedFields_injective (list_toByteArray_injective h)
  simp only [repoCacheFields, List.cons.injEq, and_true, true_and] at hfields
  have hbin := contentDigest_bytes_injective hfields.1
  have htc  := contentDigest_bytes_injective hfields.2.1
  have hlk  := contentDigest_bytes_injective hfields.2.2.1
  have hinv := contentDigest_bytes_injective hfields.2.2.2.1
  have hglo := contentDigest_bytes_injective hfields.2.2.2.2.1
  have hsrc := encodeRepoSourcesBytes_injective hfields.2.2.2.2.2
  cases na : normalizeRepoCacheKeyInputs a
  cases nb : normalizeRepoCacheKeyInputs b
  simp only [na, nb] at hbin htc hlk hinv hglo hsrc
  simp [hbin, htc, hlk, hinv, hglo, hsrc]

/-- Domain separation: no repo-level cache preimage ever collides with a module-level one. -/
theorem encodeRepo_ne_module (r : RepoCacheKeyInputs) (m : ModuleCacheInputs) :
    encodeRepoCachePreimage r ≠ encodeModuleCachePreimage m := by
  intro h
  have hfields := encodeFramedFields_injective (list_toByteArray_injective h)
  simp only [repoCacheFields, moduleCacheFields, List.cons.injEq] at hfields
  exact absurd hfields.1 (by decide)

/-- Domain separation: no repo-level cache preimage ever collides with a declaration-level one. -/
theorem encodeRepo_ne_decl (r : RepoCacheKeyInputs) (d : DeclCacheInputs) :
    encodeRepoCachePreimage r ≠ encodeDeclCachePreimage d := by
  intro h
  have hfields := encodeFramedFields_injective (list_toByteArray_injective h)
  simp only [repoCacheFields, declCacheFields, List.cons.injEq] at hfields
  exact absurd hfields.1 (by decide)

/-! ### Section 4: Cache Key Computation & Stamp Layout Constants -/

/-- Compute the content-addressed SHA-256 cache key for a module fixpoint check. -/
def computeModuleCacheKey (inp : ModuleCacheInputs) : ContentDigest :=
  sha256 (encodeModuleCachePreimage inp)

/-- Compute the content-addressed SHA-256 cache key for a declaration fixpoint check. -/
def computeDeclCacheKey (inp : DeclCacheInputs) : ContentDigest :=
  sha256 (encodeDeclCachePreimage inp)

/-- Compute the content-addressed SHA-256 cache key for a repo-level fixpoint check. -/
def computeRepoCacheKey (inp : RepoCacheKeyInputs) : ContentDigest :=
  sha256 (encodeRepoCachePreimage inp)

/-- Canonical length-prefixed preimage bytes for a per-module Merkle kernel-replay cache key. -/
def encodeReplayModulePreimage (leanVersion modName oleanHash : String)
    (depDigests : List String) : ByteArray :=
  (encodeFramedFields
    [ strToBytes "aspergillus-mod-replay-v1", strToBytes leanVersion, strToBytes modName
    , strToBytes oleanHash, encodeFramedFields ((depDigests.mergeSort (· ≤ ·)).map strToBytes) ]
  ).toByteArray

/-- Injectivity of `encodeReplayModulePreimage` up to sorting `depDigests`. -/
theorem encodeReplayModulePreimage_injective {v₁ v₂ m₁ m₂ h₁ h₂ : String} {d₁ d₂ : List String}
    (h : encodeReplayModulePreimage v₁ m₁ h₁ d₁ = encodeReplayModulePreimage v₂ m₂ h₂ d₂) :
    v₁ = v₂ ∧ m₁ = m₂ ∧ h₁ = h₂ ∧ d₁.mergeSort (· ≤ ·) = d₂.mergeSort (· ≤ ·) := by
  have hf := encodeFramedFields_injective (list_toByteArray_injective h)
  simp only [List.cons.injEq, and_true, true_and] at hf
  have hds := encodeFramedFields_injective hf.2.2.2
  refine ⟨strToBytes_injective hf.1, strToBytes_injective hf.2.1, strToBytes_injective hf.2.2.1,
    List.ext_getElem (by simpa using congrArg List.length hds) fun i a b => ?_⟩
  apply strToBytes_injective
  simpa [List.getElem?_eq_getElem a, List.getElem?_eq_getElem b] using congrArg (·[i]?) hds

/-- Compute the Merkle SHA-256 kernel-replay cache key for a single module. -/
def computeReplayModuleKey (leanVersion modName oleanHash : String)
    (depDigests : List String) : ContentDigest :=
  sha256 (encodeReplayModulePreimage leanVersion modName oleanHash depDigests)
def encodeCheckVerdictPreimage (binId leanVer lakeBin pkgScope replayPol : String)
    (entries : List String) : ByteArray :=
  (encodeFramedFields ((["aspergillus-check-verdict-v1", binId, leanVer, lakeBin, pkgScope,
    replayPol] ++ entries.mergeSort (· ≤ ·)).map strToBytes)).toByteArray
theorem encodeCheckVerdictPreimage_injective {a b c d e f g h i j : String} {x y}
    (H : encodeCheckVerdictPreimage a c e g i x = encodeCheckVerdictPreimage b d f h j y) :
    a = b ∧ c = d ∧ e = f ∧ g = h ∧ i = j ∧ x.mergeSort (· ≤ ·) = y.mergeSort (· ≤ ·) := by
  have hL : ∀ {u v : List String}, u.map strToBytes = v.map strToBytes → u = v := fun h =>
    List.ext_getElem (by simpa using congrArg List.length h) fun k p q => strToBytes_injective
      (by simpa [List.getElem?_eq_getElem p, List.getElem?_eq_getElem q] using congrArg (·[k]?) h)
  simpa using hL (encodeFramedFields_injective (list_toByteArray_injective H))
def computeCheckVerdictKey (b v l s r : String) (e : List String) : ContentDigest :=
  sha256 (encodeCheckVerdictPreimage b v l s r e)

/-- Hash a canonically sorted list of strings using injective length-prefixed framing. -/
def digestSortedStrings (xs : List String) : ContentDigest :=
  let sorted := xs.mergeSort (· ≤ ·)
  sha256 (encodeFramedFields (sorted.map strToBytes)).toByteArray

/-- Hash sorted protected closure declaration names into a canonical `ContentDigest`. -/
def computeProtectedRootsDigest (protectedNames : List String) : ContentDigest :=
  digestSortedStrings protectedNames

/-- Hash per-module hoist/bundle flags together with sorted bloat hotspot names. -/
def computeRewrittenOrBloatedDigest (hasHoist hasBundle : Bool)
    (bloatHotspots : List String) : ContentDigest :=
  let flags := [
    if hasHoist then "hoist=1" else "hoist=0",
    if hasBundle then "bundle=1" else "bundle=0"
  ]
  digestSortedStrings (flags ++ bloatHotspots)

/-- Hash the module-level environment inputs shared by all declaration-level cache keys. -/
def computeModuleEnvDigest (binDigest tcDigest glossaryDigest : ContentDigest)
    (depDigests : List DepDigestEntry) : ContentDigest :=
  let sortedDeps := sortDepDigests depDigests
  let depFields := sortedDeps.flatMap fun d =>
    [strToBytes d.moduleName.raw, strToBytes d.oleanDigest.raw]
  let allFields :=
    [strToBytes "aspergillus-temper-modenv-v1",
     strToBytes binDigest.raw,
     strToBytes tcDigest.raw,
     strToBytes glossaryDigest.raw] ++ depFields
  sha256 (encodeFramedFields allFields).toByteArray

/-- Subdirectory under Lake's decoded `buildDir` holding temper cache stamps. -/
def temperCacheSubdirName : String := "aspergillus-temper-cache"

/-- Format tag for the fast `aspergillus` binary identity tuple digest. -/
def selfBinaryDigestFormatVersion : String := "aspergillus-bin-id-v1"

/-- True iff `nm` belongs to a Lean sysroot library (`Init`, `Std`, `Lean`, `Lake`), already
    uniquely determined by `leanToolchainDigest`. -/
def isSysrootModuleName (nm : Lean.Name) : Bool :=
  let r := nm.getRoot
  r == `Init || r == `Std || r == `Lean || r == `Lake

/-- Stamp filename for a module-level cache key. -/
def moduleStampFileName (key : ContentDigest) : String :=
  s!"mod-{key.raw}.stamp"

/-- Stamp filename for a declaration-level cache key. -/
def declStampFileName (key : ContentDigest) : String :=
  s!"decl-{key.raw}.stamp"

/-- Stamp filename for a repo-level fixpoint summary JSON cache entry. -/
def repoStampFileName (key : ContentDigest) : String :=
  s!"repo-{key.raw}.json"

/-! ### Section 5: Kernel-Verified NIST FIPS 180-4 SHA-256 Test Vectors -/

private theorem expand_add (a b idx : Nat) (w : Array UInt32) :
    expandSchedule (a + b) idx w = expandSchedule b (idx + a) (expandSchedule a idx w) := by
  induction a generalizing idx w with
  | zero => simp [expandSchedule]
  | succ a ih =>
    simp only [Nat.succ_add, expandSchedule, ih, show idx + 1 + a = idx + (a + 1) by omega]

private theorem rounds_add (a b idx : Nat) (w : Array UInt32)
    (s0 s1 s2 s3 s4 s5 s6 s7 : UInt32) :
    compressRounds (a + b) idx w s0 s1 s2 s3 s4 s5 s6 s7 =
      let (d0, d1, d2, d3, d4, d5, d6, d7) := compressRounds a idx w s0 s1 s2 s3 s4 s5 s6 s7
      compressRounds b (idx + a) w d0 d1 d2 d3 d4 d5 d6 d7 := by
  induction a generalizing idx s0 s1 s2 s3 s4 s5 s6 s7 with
  | zero => simp [compressRounds, mkState]
  | succ a ih =>
    simp only [Nat.succ_add, compressRounds, ih, show idx + 1 + a = idx + (a + 1) by omega]

private theorem fill_add (bs : ByteArray) (off a b idx : Nat) (w : Array UInt32) :
    fillInitialWords bs off (a + b) idx w =
      fillInitialWords bs off b (idx + a) (fillInitialWords bs off a idx w) := by
  induction a generalizing idx w with
  | zero => simp [fillInitialWords]
  | succ a ih =>
    simp only [Nat.succ_add, fillInitialWords, ih, show idx + 1 + a = idx + (a + 1) by omega]

private theorem buildPaddedTail_size_short (bs : ByteArray) (hshort : bs.size < 56) :
    (buildPaddedTail bs).size = 64 := by
  unfold buildPaddedTail
  have hrem : bs.size % 64 = bs.size := Nat.mod_eq_of_lt (by omega)
  change (Array.ofFn fun (i : Fin (if bs.size % 64 < 56 then 64 else 128)) => _).size = 64
  rw [Array.size_ofFn, hrem]
  simp [hshort]

private theorem byteAt_buildPaddedTail_short (bs : ByteArray) (i : Nat)
    (hshort : bs.size < 56) (hi : i < 64) :
    byteAt (buildPaddedTail bs) i =
      if i < bs.size then byteAt bs i
      else if i == bs.size then 0x80
      else if i ≥ 56 then (((bs.size.toUInt64 * 8) >>> ((63 - i) * 8).toUInt64) &&& 0xFF).toUInt8
      else 0 := by
  unfold byteAt
  have hsz : (buildPaddedTail bs).size = 64 := buildPaddedTail_size_short bs hshort
  have hrem : bs.size % 64 = bs.size := Nat.mod_eq_of_lt (by omega)
  have hdiv : bs.size / 64 = 0 := Nat.div_eq_of_lt (by omega)
  have hlt : i < (buildPaddedTail bs).size := by rw [hsz]; exact hi
  simp only [hlt, dite_true]
  change (Array.ofFn fun (j : Fin (if bs.size % 64 < 56 then 64 else 128)) =>
      if j.val < bs.size % 64 then byteAt bs (bs.size / 64 * 64 + j.val)
      else if j.val == bs.size % 64 then (0x80 : UInt8)
      else if j.val ≥ (if bs.size % 64 < 56 then 64 else 128) - 8 then
        (((bs.size.toUInt64 * 8) >>> (((if bs.size % 64 < 56 then 64 else 128) - 1 - j.val) * 8).toUInt64) &&& 0xFF).toUInt8
      else (0 : UInt8))[i]'(by rw [Array.size_ofFn, hrem]; simp [hshort, hi]) = _
  rw [Array.getElem_ofFn]
  simp only [hrem, hdiv, Nat.zero_mul, Nat.zero_add, hshort, ite_true,
    show (64 - 8 : Nat) = 56 by rfl, show (64 - 1 : Nat) = 63 by rfl]
  rfl

private theorem fill_short_zero (bs : ByteArray) (hshort : bs.size < 56)
    (rem idx : Nat) (w : Array UInt32)
    (hlo : bs.size < idx * 4) (hhi : (idx + rem) * 4 ≤ 56)
    (hw : ∀ j, idx ≤ j → j < idx + rem → (hj : j < w.size) → w[j] = 0) :
    fillInitialWords (buildPaddedTail bs) 0 rem idx w = w := by
  induction rem generalizing idx w with
  | zero => rfl
  | succ rem ih =>
    unfold fillInitialWords
    have hbyte : ∀ k < 4, byteAt (buildPaddedTail bs) (idx * 4 + k) = 0 := by
      intro k hk
      rw [byteAt_buildPaddedTail_short bs (idx * 4 + k) hshort (by omega)]
      have h1 : ¬ (idx * 4 + k < bs.size) := by omega
      have h2 : (idx * 4 + k == bs.size) = false := by simp; omega
      have h3 : ¬ (idx * 4 + k ≥ 56) := by omega
      simp [h1, h2, h3]
    have hword : readU32BE (buildPaddedTail bs) (0 + idx * 4) = 0 := by
      unfold readU32BE
      have h0 : byteAt (buildPaddedTail bs) (idx * 4) = 0 := by simpa using hbyte 0 (by omega)
      simp only [Nat.zero_add, h0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega)]
      rfl
    have hset : (if hi : idx < w.size then w.set idx 0 hi else w) = w := by
      split
      · rename_i hi
        have hz : w[idx] = 0 := hw idx (Nat.le_refl _) (by omega) hi
        exact Array.ext (by simp) fun j hja hjb => by
          simp only [Array.getElem_set]
          split
          · rename_i heq; subst heq; exact hz.symm
          · rfl
      · rfl
    simp only [hword, hset]
    exact ih (idx + 1) w (by omega) (by omega) (fun j h1 h2 hj => hw j (by omega) (by omega) hj)

private theorem fill_buildPaddedTail_short_eq (bs : ByteArray) (hshort : bs.size < 4) :
    fillInitialWords (buildPaddedTail bs) 0 16 0 (Array.replicate 64 0) =
      ((Array.replicate 64 (0 : UInt32)).set 0 (readU32BE (buildPaddedTail bs) 0) (by simp)).set
        15 (readU32BE (buildPaddedTail bs) 60) (by simp) := by
  have h1 : fillInitialWords (buildPaddedTail bs) 0 16 0 (Array.replicate 64 0) =
      fillInitialWords (buildPaddedTail bs) 0 15 1
        (fillInitialWords (buildPaddedTail bs) 0 1 0 (Array.replicate 64 0)) := by
    rw [show (16 : Nat) = 1 + 15 by rfl, fill_add]
  rw [h1]
  let wMid := (Array.replicate 64 (0 : UInt32)).set 0 (readU32BE (buildPaddedTail bs) 0) (by simp)
  have hstep0 : fillInitialWords (buildPaddedTail bs) 0 1 0 (Array.replicate 64 0) = wMid := by
    simp [fillInitialWords, wMid]
  rw [hstep0]
  have h2 : fillInitialWords (buildPaddedTail bs) 0 15 1 wMid =
      fillInitialWords (buildPaddedTail bs) 0 2 14
        (fillInitialWords (buildPaddedTail bs) 0 13 1 wMid) := by
    rw [show (15 : Nat) = 13 + 2 by rfl, fill_add]
  rw [h2]
  have hzero : fillInitialWords (buildPaddedTail bs) 0 13 1 wMid = wMid := by
    apply fill_short_zero bs (by omega) 13 1 wMid (by omega) (by omega)
    intro j hj1 _ hj
    simp only [wMid, Array.getElem_set, Array.getElem_replicate]
    have hne : (0 = j) = False := by simp; omega
    simp [hne]
  rw [hzero]
  have h14 : readU32BE (buildPaddedTail bs) 56 = 0 := by
    have hb : ∀ k < 4, byteAt (buildPaddedTail bs) (56 + k) = 0 := by
      intro k hk
      rw [byteAt_buildPaddedTail_short bs (56 + k) (by omega) (by omega)]
      have hlt : ¬ (56 + k < bs.size) := by omega
      have heq : (56 + k == bs.size) = false := by simp; omega
      have hge : 56 + k ≥ 56 := by omega
      simp only [hlt, ite_false, heq, Bool.false_eq_true, hge, ite_true]
      match k with
      | 0 | 1 | 2 | 3 =>
        match hsz : bs.size with
        | 0 | 1 | 2 | 3 => decide
        | n + 4 => omega
      | m + 4 => omega
    unfold readU32BE
    simp only [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
    rfl
  unfold fillInitialWords
  simp only [Nat.zero_add, show (14 * 4 : Nat) = 56 by rfl, h14]
  have hset14 : (if hi : 14 < wMid.size then wMid.set 14 0 hi else wMid) = wMid := by
    have hi : 14 < wMid.size := by simp [wMid]
    simp only [hi, dite_true]
    exact Array.ext (by simp) fun j hja hjb => by
      simp only [Array.getElem_set]
      split
      · rename_i heq; subst heq; simp [wMid]
      · rfl
  simp only [show (14 + 1 : Nat) = 15 by rfl, hset14]
  have hi15 : 15 < wMid.size := by simp [wMid]
  simp only [hi15, dite_true, fillInitialWords, Nat.zero_add, show (15 * 4 : Nat) = 60 by rfl, wMid]

private theorem fill_buildPaddedTail_empty :
    fillInitialWords (buildPaddedTail ByteArray.empty) 0 16 0 (Array.replicate 64 0) =
      #[2147483648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  have hw0 : readU32BE (buildPaddedTail ByteArray.empty) 0 = 2147483648 := by
    unfold readU32BE
    rw [byteAt_buildPaddedTail_short _ 0 (by decide) (by omega),
        byteAt_buildPaddedTail_short _ 1 (by decide) (by omega),
        byteAt_buildPaddedTail_short _ 2 (by decide) (by omega),
        byteAt_buildPaddedTail_short _ 3 (by decide) (by omega)]
    decide
  have hw15 : readU32BE (buildPaddedTail ByteArray.empty) 60 = 0 := by
    unfold readU32BE
    rw [byteAt_buildPaddedTail_short _ 60 (by decide) (by omega),
        byteAt_buildPaddedTail_short _ 61 (by decide) (by omega),
        byteAt_buildPaddedTail_short _ 62 (by decide) (by omega),
        byteAt_buildPaddedTail_short _ 63 (by decide) (by omega)]
    decide
  rw [fill_buildPaddedTail_short_eq ByteArray.empty (by decide), hw0, hw15]
  rfl

private theorem fill_buildPaddedTail_abc :
    fillInitialWords (buildPaddedTail "abc".toUTF8) 0 16 0 (Array.replicate 64 0) =
      #[1633837952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  have hw0 : readU32BE (buildPaddedTail "abc".toUTF8) 0 = 1633837952 := by
    unfold readU32BE
    rw [byteAt_buildPaddedTail_short _ 0 (by decide) (by omega),
        byteAt_buildPaddedTail_short _ 1 (by decide) (by omega),
        byteAt_buildPaddedTail_short _ 2 (by decide) (by omega),
        byteAt_buildPaddedTail_short _ 3 (by decide) (by omega)]
    decide
  have hw15 : readU32BE (buildPaddedTail "abc".toUTF8) 60 = 24 := by
    unfold readU32BE
    rw [byteAt_buildPaddedTail_short _ 60 (by decide) (by omega),
        byteAt_buildPaddedTail_short _ 61 (by decide) (by omega),
        byteAt_buildPaddedTail_short _ 62 (by decide) (by omega),
        byteAt_buildPaddedTail_short _ 63 (by decide) (by omega)]
    decide
  rw [fill_buildPaddedTail_short_eq "abc".toUTF8 (by decide), hw0, hw15]
  rfl

private theorem rounds_4_step (n idx : Nat) (w : Array UInt32)
    (s0 s1 s2 s3 s4 s5 s6 s7 : UInt32) :
    compressRounds (4 + n) idx w s0 s1 s2 s3 s4 s5 s6 s7 =
      let (d0, d1, d2, d3, d4, d5, d6, d7) := compressRounds 4 idx w s0 s1 s2 s3 s4 s5 s6 s7
      compressRounds n (idx + 4) w d0 d1 d2 d3 d4 d5 d6 d7 :=
  rounds_add 4 n idx w s0 s1 s2 s3 s4 s5 s6 s7

private theorem compressRounds_4_eq (idx : Nat) (w : Array UInt32)
    (a b c d e f g h : UInt32) :
    compressRounds 4 idx w a b c d e f g h =
      let t1 := h + bigSigma1 e + ch32 e f g + wordAt sha256K idx + wordAt w idx
      let t2 := bigSigma0 a + maj32 a b c
      let t1' := g + bigSigma1 (d + t1) + ch32 (d + t1) e f +
        wordAt sha256K (idx + 1) + wordAt w (idx + 1)
      let t2' := bigSigma0 (t1 + t2) + maj32 (t1 + t2) a b
      let t1'' := f + bigSigma1 (c + t1') + ch32 (c + t1') (d + t1) e +
        wordAt sha256K (idx + 2) + wordAt w (idx + 2)
      let t2'' := bigSigma0 (t1' + t2') + maj32 (t1' + t2') (t1 + t2) a
      let t1''' := e + bigSigma1 (b + t1'') + ch32 (b + t1'') (c + t1') (d + t1) +
        wordAt sha256K (idx + 3) + wordAt w (idx + 3)
      let t2''' := bigSigma0 (t1'' + t2'') + maj32 (t1'' + t2'') (t1' + t2') (t1 + t2)
      mkState (t1''' + t2''') (t1'' + t2'') (t1' + t2') (t1 + t2)
        (a + t1''') (b + t1'') (c + t1') (d + t1) := by
  unfold compressRounds
  unfold compressRounds
  unfold compressRounds
  rw [show idx + 1 + 1 = idx + 2 by omega]
  unfold compressRounds
  rw [show idx + 2 + 1 = idx + 3 by omega]
  rfl

@[simp] theorem sha256_empty :
    (sha256 ByteArray.empty).raw =
      "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by
  let wEmpty : Array UInt32 := Array.mk
    [2147483648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     2147483648, 0, 2117632, 0, 570427392, 0, 84448578, 2147483648,
     1476919296, 4235264, 1451269, 1711282176, 3592562048, 337794312, 3594910044, 3374850048,
     3287351444, 676112230, 109604294, 2742808854, 1904000662, 4274181962, 2813755136, 2165675682,
     2561075048, 62000258, 1562224585, 2975250741, 3286092305, 614207615, 3297584367, 1575308336,
     3741240933, 748767245, 1008022316, 30329261, 369937616, 195877528, 907775968, 3526495142,
     43741191, 1967544444, 133517113, 4161330627, 3704256008, 1581412744, 1153231965, 996066459]
  have hExpand :
      expandSchedule 48 16
        #[2147483648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = wEmpty := by
    rw [show (48 : Nat) = 16 + 32 by rfl, expand_add 16 32 16]
    rw [show expandSchedule 16 16 _ =
      #[2147483648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        2147483648, 0, 2117632, 0, 570427392, 0, 84448578, 2147483648,
        1476919296, 4235264, 1451269, 1711282176, 3592562048, 337794312, 3594910044, 3374850048,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by rfl]
    rw [show (32 : Nat) = 16 + 16 by rfl, expand_add 16 16 32]
    rw [show expandSchedule 16 32 _ =
      #[2147483648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        2147483648, 0, 2117632, 0, 570427392, 0, 84448578, 2147483648,
        1476919296, 4235264, 1451269, 1711282176, 3592562048, 337794312, 3594910044, 3374850048,
        3287351444, 676112230, 109604294, 2742808854, 1904000662, 4274181962, 2813755136,
        2165675682, 2561075048, 62000258, 1562224585, 2975250741, 3286092305, 614207615,
        3297584367, 1575308336,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by rfl]
    rfl
  have hRounds :
      compressRounds 64 0 wEmpty
        0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
        0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19 =
        mkState 2040978907 3717492111 1586299222 4095722474
          3600805733 3382061760 2232532848 477227836 := by
    have h0 : compressRounds 4 0 wEmpty 0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a 0x510e527f
        0x9b05688c 0x1f83d9ab 0x5be0cd19 = mkState 1277422283 3299628326 2632279248 2080933965
        808968629 1876632314 536982102 415752866 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 0 = 2147483648 by decide,
        show wordAt wEmpty (0 + 1) = 0 by decide, show wordAt wEmpty (0 + 2) = 0 by decide,
        show wordAt wEmpty (0 + 3) = 0 by decide]; decide
    have h1 : compressRounds 4 4 wEmpty 1277422283 3299628326 2632279248 2080933965 808968629
        1876632314 536982102 415752866 = mkState 2060825014 4028650896 690895682 1130821424
        1408847307 2196627567 1332035834 3889194014 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 4 = 0 by decide,
        show wordAt wEmpty (4 + 1) = 0 by decide, show wordAt wEmpty (4 + 2) = 0 by decide,
        show wordAt wEmpty (4 + 3) = 0 by decide]; decide
    have h2 : compressRounds 4 8 wEmpty 2060825014 4028650896 690895682 1130821424 1408847307
        2196627567 1332035834 3889194014 = mkState 4114828352 361478433 4025007953 4113392549
        3621813394 3795207118 1392976521 2058339864 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 8 = 0 by decide,
        show wordAt wEmpty (8 + 1) = 0 by decide, show wordAt wEmpty (8 + 2) = 0 by decide,
        show wordAt wEmpty (8 + 3) = 0 by decide]; decide
    have h3 : compressRounds 4 12 wEmpty 4114828352 361478433 4025007953 4113392549 3621813394
        3795207118 1392976521 2058339864 = mkState 3019933109 3096116699 1170215847 553833165
        1555621987 483372089 725774998 3455974994 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 12 = 0 by decide,
        show wordAt wEmpty (12 + 1) = 0 by decide, show wordAt wEmpty (12 + 2) = 0 by decide,
        show wordAt wEmpty (12 + 3) = 0 by decide]; decide
    have h4 : compressRounds 4 16 wEmpty 3019933109 3096116699 1170215847 553833165 1555621987
        483372089 725774998 3455974994 = mkState 172493064 812095850 3717831211 1192056138
        2416781228 3550010602 1619825619 1892956839 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 16 = 2147483648 by decide,
        show wordAt wEmpty (16 + 1) = 0 by decide, show wordAt wEmpty (16 + 2) = 2117632 by decide,
        show wordAt wEmpty (16 + 3) = 0 by decide]; decide
    have h5 : compressRounds 4 20 wEmpty 172493064 812095850 3717831211 1192056138 2416781228
        3550010602 1619825619 1892956839 = mkState 2556161365 1078820948 2577845017 1976037592
        741081741 2976200464 3263666206 966081741 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 20 = 570427392 by decide,
        show wordAt wEmpty (20 + 1) = 0 by decide,
        show wordAt wEmpty (20 + 2) = 84448578 by decide,
        show wordAt wEmpty (20 + 3) = 2147483648 by decide]; decide
    have h6 : compressRounds 4 24 wEmpty 2556161365 1078820948 2577845017 1976037592 741081741
        2976200464 3263666206 966081741 = mkState 1837942423 747317945 3317175470 2062996621
        1726829818 2677228163 3850028020 4116679717 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 24 = 1476919296 by decide,
        show wordAt wEmpty (24 + 1) = 4235264 by decide,
        show wordAt wEmpty (24 + 2) = 1451269 by decide,
        show wordAt wEmpty (24 + 3) = 1711282176 by decide]; decide
    have h7 : compressRounds 4 28 wEmpty 1837942423 747317945 3317175470 2062996621 1726829818
        2677228163 3850028020 4116679717 = mkState 300352095 2696613087 1926471693 1690082844
        3151463532 1447716390 2957685293 2506713973 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 28 = 3592562048 by decide,
        show wordAt wEmpty (28 + 1) = 337794312 by decide,
        show wordAt wEmpty (28 + 2) = 3594910044 by decide,
        show wordAt wEmpty (28 + 3) = 3374850048 by decide]; decide
    have h8 : compressRounds 4 32 wEmpty 300352095 2696613087 1926471693 1690082844 3151463532
        1447716390 2957685293 2506713973 = mkState 1679812728 1151435175 2705438357 3817927606
        980442793 1769188034 197416927 3436338571 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 32 = 3287351444 by decide,
        show wordAt wEmpty (32 + 1) = 676112230 by decide,
        show wordAt wEmpty (32 + 2) = 109604294 by decide,
        show wordAt wEmpty (32 + 3) = 2742808854 by decide]; decide
    have h9 : compressRounds 4 36 wEmpty 1679812728 1151435175 2705438357 3817927606 980442793
        1769188034 197416927 3436338571 = mkState 1234768305 2656625711 1457773646 2694206301
        1902882853 2242319396 3892832895 4206914285 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 36 = 1904000662 by decide,
        show wordAt wEmpty (36 + 1) = 4274181962 by decide,
        show wordAt wEmpty (36 + 2) = 2813755136 by decide,
        show wordAt wEmpty (36 + 3) = 2165675682 by decide]; decide
    have h10 : compressRounds 4 40 wEmpty 1234768305 2656625711 1457773646 2694206301 1902882853
        2242319396 3892832895 4206914285 = mkState 3907209042 3686090155 580450446 4270245939
        692219050 3762306745 4123364073 2224585183 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 40 = 2561075048 by decide,
        show wordAt wEmpty (40 + 1) = 62000258 by decide,
        show wordAt wEmpty (40 + 2) = 1562224585 by decide,
        show wordAt wEmpty (40 + 3) = 2975250741 by decide]; decide
    have h11 : compressRounds 4 44 wEmpty 3907209042 3686090155 580450446 4270245939 692219050
        3762306745 4123364073 2224585183 = mkState 911881421 1419259244 855262251 2752082644
        3417569515 2322236082 3531982457 2855016464 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 44 = 3286092305 by decide,
        show wordAt wEmpty (44 + 1) = 614207615 by decide,
        show wordAt wEmpty (44 + 2) = 3297584367 by decide,
        show wordAt wEmpty (44 + 3) = 1575308336 by decide]; decide
    have h12 : compressRounds 4 48 wEmpty 911881421 1419259244 855262251 2752082644 3417569515
        2322236082 3531982457 2855016464 = mkState 3579709122 3244542753 2543384045 1655188062
        2710884687 906398686 3909789552 1286303114 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 48 = 3741240933 by decide,
        show wordAt wEmpty (48 + 1) = 748767245 by decide,
        show wordAt wEmpty (48 + 2) = 1008022316 by decide,
        show wordAt wEmpty (48 + 3) = 30329261 by decide]; decide
    have h13 : compressRounds 4 52 wEmpty 3579709122 3244542753 2543384045 1655188062 2710884687
        906398686 3909789552 1286303114 = mkState 23298068 749689034 974034039 2981272720
        2918796810 3850954136 4254700398 1134943992 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 52 = 369937616 by decide,
        show wordAt wEmpty (52 + 1) = 195877528 by decide,
        show wordAt wEmpty (52 + 2) = 907775968 by decide,
        show wordAt wEmpty (52 + 3) = 3526495142 by decide]; decide
    have h14 : compressRounds 4 56 wEmpty 23298068 749689034 974034039 2981272720 2918796810
        3850954136 4254700398 1134943992 = mkState 71572494 3911429062 3891021244 2126991890
        2867830852 148956906 3802734300 2035393328 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 56 = 43741191 by decide,
        show wordAt wEmpty (56 + 1) = 1967544444 by decide,
        show wordAt wEmpty (56 + 2) = 133517113 by decide,
        show wordAt wEmpty (56 + 3) = 4161330627 by decide]; decide
    have h15 : compressRounds 4 60 wEmpty 71572494 3911429062 3891021244 2126991890 2867830852
        148956906 3802734300 2035393328 = mkState 2040978907 3717492111 1586299222 4095722474
        3600805733 3382061760 2232532848 477227836 := by
      rw [compressRounds_4_eq, show wordAt wEmpty 60 = 3704256008 by decide,
        show wordAt wEmpty (60 + 1) = 1581412744 by decide,
        show wordAt wEmpty (60 + 2) = 1153231965 by decide,
        show wordAt wEmpty (60 + 3) = 996066459 by decide]; decide
    rw [show (64 : Nat) = 4 + 60 by rfl, rounds_4_step 60 0 wEmpty, h0]; dsimp only
    rw [show (60 : Nat) = 4 + 56 by rfl, rounds_4_step 56 4 wEmpty, h1]; dsimp only
    rw [show (56 : Nat) = 4 + 52 by rfl, rounds_4_step 52 8 wEmpty, h2]; dsimp only
    rw [show (52 : Nat) = 4 + 48 by rfl, rounds_4_step 48 12 wEmpty, h3]; dsimp only
    rw [show (48 : Nat) = 4 + 44 by rfl, rounds_4_step 44 16 wEmpty, h4]; dsimp only
    rw [show (44 : Nat) = 4 + 40 by rfl, rounds_4_step 40 20 wEmpty, h5]; dsimp only
    rw [show (40 : Nat) = 4 + 36 by rfl, rounds_4_step 36 24 wEmpty, h6]; dsimp only
    rw [show (36 : Nat) = 4 + 32 by rfl, rounds_4_step 32 28 wEmpty, h7]; dsimp only
    rw [show (32 : Nat) = 4 + 28 by rfl, rounds_4_step 28 32 wEmpty, h8]; dsimp only
    rw [show (28 : Nat) = 4 + 24 by rfl, rounds_4_step 24 36 wEmpty, h9]; dsimp only
    rw [show (24 : Nat) = 4 + 20 by rfl, rounds_4_step 20 40 wEmpty, h10]; dsimp only
    rw [show (20 : Nat) = 4 + 16 by rfl, rounds_4_step 16 44 wEmpty, h11]; dsimp only
    rw [show (16 : Nat) = 4 + 12 by rfl, rounds_4_step 12 48 wEmpty, h12]; dsimp only
    rw [show (12 : Nat) = 4 + 8 by rfl, rounds_4_step 8 52 wEmpty, h13]; dsimp only
    rw [show (8 : Nat) = 4 + 4 by rfl, rounds_4_step 4 56 wEmpty, h14]; dsimp only
    exact h15
  unfold sha256
  simp only [ContentDigest.ofProof_raw]
  unfold sha256DigestBytes
  rw [show ByteArray.empty.size / 64 = 0 by rfl]; dsimp only [compressFullBlocks]
  rw [show (buildPaddedTail ByteArray.empty).size / 64 = 1 by
    rw [buildPaddedTail_size_short _ (by decide)]]
  simp only [compressFullBlocks, compressBlock, Nat.zero_mul, fill_buildPaddedTail_empty,
    hExpand, sha256InitState, mkState, hRounds]
  rfl

@[simp] theorem sha256_abc :
    (sha256 "abc".toUTF8).raw =
      "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by
  let wAbc : Array UInt32 := Array.mk
    [1633837952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24,
     1633837952, 983040, 2108187653, 1610613702, 1050508152, 25426944, 316456923, 3806512014,
     3357629466, 3073800610, 3854317833, 845560923, 2636160359, 3968280267, 1881225380,
     3552024379, 2482346367, 996719219, 2952069057, 4043988066, 176896406, 1924104970,
     2483675966, 610538786, 2672279444, 4037431130, 1042573945, 657669027, 206005234,
     2215296807, 2049510749, 106709978, 4215179723, 3430291419, 3118885940, 2845390439,
     2226839261, 3256115900, 344409900, 2987358873, 4015503821, 3957764664, 2682456414,
     2025622859, 2755645205, 1720397816, 4004225740, 313650667]
  have hExpand :
      expandSchedule 48 16
        #[1633837952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = wAbc := by
    rw [show (48 : Nat) = 16 + 32 by rfl, expand_add 16 32 16]
    rw [show expandSchedule 16 16 _ =
      #[1633837952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24,
        1633837952, 983040, 2108187653, 1610613702, 1050508152, 25426944, 316456923, 3806512014,
        3357629466, 3073800610, 3854317833, 845560923, 2636160359, 3968280267, 1881225380,
        3552024379,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by rfl]
    rw [show (32 : Nat) = 16 + 16 by rfl, expand_add 16 16 32]
    rw [show expandSchedule 16 32 _ =
      #[1633837952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24,
        1633837952, 983040, 2108187653, 1610613702, 1050508152, 25426944, 316456923, 3806512014,
        3357629466, 3073800610, 3854317833, 845560923, 2636160359, 3968280267, 1881225380,
        3552024379, 2482346367, 996719219, 2952069057, 4043988066, 176896406, 1924104970,
        2483675966, 610538786, 2672279444, 4037431130, 1042573945, 657669027, 206005234,
        2215296807, 2049510749, 106709978,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by rfl]
    rfl
  have hRounds :
      compressRounds 64 0 wAbc
        0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
        0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19 =
        mkState 1349398616 3550093669 80891244 3093179625
          1593118500 4212265488 2492278198 2518632596 := by
    have h0 : compressRounds 4 0 wAbc 0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a 0x510e527f
        0x9b05688c 0x1f83d9ab 0x5be0cd19 = mkState 3578852966 3368241063 1516951981 1567288269
        618661968 4180228587 2026797449 4197074466 := by
      rw [compressRounds_4_eq, show wordAt wAbc 0 = 1633837952 by decide,
        show wordAt wAbc (0 + 1) = 0 by decide, show wordAt wAbc (0 + 2) = 0 by decide,
        show wordAt wAbc (0 + 3) = 0 by decide]; decide
    have h1 : compressRounds 4 4 wAbc 3578852966 3368241063 1516951981 1567288269 618661968
        4180228587 2026797449 4197074466 = mkState 2241887071 3842179968 725748213 71342698
        207977081 2603066369 1900175533 1135452741 := by
      rw [compressRounds_4_eq, show wordAt wAbc 4 = 0 by decide,
        show wordAt wAbc (4 + 1) = 0 by decide, show wordAt wAbc (4 + 2) = 0 by decide,
        show wordAt wAbc (4 + 3) = 0 by decide]; decide
    have h2 : compressRounds 4 8 wAbc 2241887071 3842179968 725748213 71342698 207977081
        2603066369 1900175533 1135452741 = mkState 4146054569 1201185780 2357671019 2382687417
        2171590377 1131095016 482944406 852110732 := by
      rw [compressRounds_4_eq, show wordAt wAbc 8 = 0 by decide,
        show wordAt wAbc (8 + 1) = 0 by decide, show wordAt wAbc (8 + 2) = 0 by decide,
        show wordAt wAbc (8 + 3) = 0 by decide]; decide
    have h3 : compressRounds 4 12 wAbc 4146054569 1201185780 2357671019 2382687417 2171590377
        1131095016 482944406 852110732 = mkState 2969183118 3227803614 3643992854 2274437520
        123276749 194179596 1952073950 509051416 := by
      rw [compressRounds_4_eq, show wordAt wAbc 12 = 0 by decide,
        show wordAt wAbc (12 + 1) = 0 by decide, show wordAt wAbc (12 + 2) = 0 by decide,
        show wordAt wAbc (12 + 3) = 24 by decide]; decide
    have h4 : compressRounds 4 16 wAbc 2969183118 3227803614 3643992854 2274437520 123276749
        194179596 1952073950 509051416 = mkState 3790736435 4269243327 3271285201 567974555
        2959311225 3431569761 2221859924 2150900380 := by
      rw [compressRounds_4_eq, show wordAt wAbc 16 = 1633837952 by decide,
        show wordAt wAbc (16 + 1) = 983040 by decide,
        show wordAt wAbc (16 + 2) = 2108187653 by decide,
        show wordAt wAbc (16 + 3) = 1610613702 by decide]; decide
    have h5 : compressRounds 4 20 wAbc 3790736435 4269243327 3271285201 567974555 2959311225
        3431569761 2221859924 2150900380 = mkState 3319086477 2812502591 3261099373 2647034723
        2856829767 1240797514 3777329520 2329577776 := by
      rw [compressRounds_4_eq, show wordAt wAbc 20 = 1050508152 by decide,
        show wordAt wAbc (20 + 1) = 25426944 by decide,
        show wordAt wAbc (20 + 2) = 316456923 by decide,
        show wordAt wAbc (20 + 3) = 3806512014 by decide]; decide
    have h6 : compressRounds 4 24 wAbc 3319086477 2812502591 3261099373 2647034723 2856829767
        1240797514 3777329520 2329577776 = mkState 2010346792 3056518332 3454534525 472655928
        3992961016 3343672598 339230094 673443729 := by
      rw [compressRounds_4_eq, show wordAt wAbc 24 = 3357629466 by decide,
        show wordAt wAbc (24 + 1) = 3073800610 by decide,
        show wordAt wAbc (24 + 2) = 3854317833 by decide,
        show wordAt wAbc (24 + 3) = 845560923 by decide]; decide
    have h7 : compressRounds 4 28 wAbc 2010346792 3056518332 3454534525 472655928 3992961016
        3343672598 339230094 673443729 = mkState 1941126133 3935906338 2684750640 909411017
        3126399250 17410874 2917635127 1628611511 := by
      rw [compressRounds_4_eq, show wordAt wAbc 28 = 2636160359 by decide,
        show wordAt wAbc (28 + 1) = 3968280267 by decide,
        show wordAt wAbc (28 + 2) = 1881225380 by decide,
        show wordAt wAbc (28 + 3) = 3552024379 by decide]; decide
    have h8 : compressRounds 4 32 wAbc 1941126133 3935906338 2684750640 909411017 3126399250
        17410874 2917635127 1628611511 = mkState 1705037796 2846323596 4267724277 2564891911
        4105175766 140458035 1495571923 2631529974 := by
      rw [compressRounds_4_eq, show wordAt wAbc 32 = 2482346367 by decide,
        show wordAt wAbc (32 + 1) = 996719219 by decide,
        show wordAt wAbc (32 + 2) = 2952069057 by decide,
        show wordAt wAbc (32 + 3) = 4043988066 by decide]; decide
    have h9 : compressRounds 4 36 wAbc 1705037796 2846323596 4267724277 2564891911 4105175766
        140458035 1495571923 2631529974 = mkState 2045405306 1841658506 887035396 1101421745
        519815328 4034403272 2768741693 124953195 := by
      rw [compressRounds_4_eq, show wordAt wAbc 36 = 176896406 by decide,
        show wordAt wAbc (36 + 1) = 1924104970 by decide,
        show wordAt wAbc (36 + 2) = 2483675966 by decide,
        show wordAt wAbc (36 + 3) = 610538786 by decide]; decide
    have h10 : compressRounds 4 40 wAbc 2045405306 1841658506 887035396 1101421745 519815328
        4034403272 2768741693 124953195 = mkState 2638983059 397020670 3745932591 3597076326
        4255271982 3737995029 2206934801 641019235 := by
      rw [compressRounds_4_eq, show wordAt wAbc 40 = 2672279444 by decide,
        show wordAt wAbc (40 + 1) = 4037431130 by decide,
        show wordAt wAbc (40 + 2) = 1042573945 by decide,
        show wordAt wAbc (40 + 3) = 657669027 by decide]; decide
    have h11 : compressRounds 4 44 wAbc 2638983059 397020670 3745932591 3597076326 4255271982
        3737995029 2206934801 641019235 = mkState 1098003085 2706117808 1923828625 643991573
        4274981830 3581645993 3077922209 2819559920 := by
      rw [compressRounds_4_eq, show wordAt wAbc 44 = 206005234 by decide,
        show wordAt wAbc (44 + 1) = 2215296807 by decide,
        show wordAt wAbc (44 + 2) = 2049510749 by decide,
        show wordAt wAbc (44 + 3) = 106709978 by decide]; decide
    have h12 : compressRounds 4 48 wAbc 1098003085 2706117808 1923828625 643991573 4274981830
        3581645993 3077922209 2819559920 = mkState 2288941602 2047150241 4045142696 91585771
        1227037726 1391578359 1851537676 3178315832 := by
      rw [compressRounds_4_eq, show wordAt wAbc 48 = 4215179723 by decide,
        show wordAt wAbc (48 + 1) = 3430291419 by decide,
        show wordAt wAbc (48 + 2) = 3118885940 by decide,
        show wordAt wAbc (48 + 3) = 2845390439 by decide]; decide
    have h13 : compressRounds 4 52 wAbc 2288941602 2047150241 4045142696 91585771 1227037726
        1391578359 1851537676 3178315832 = mkState 952932627 1053056219 4117770203 270520975
        1422599787 3842906959 2672265155 1386118400 := by
      rw [compressRounds_4_eq, show wordAt wAbc 52 = 2226839261 by decide,
        show wordAt wAbc (52 + 1) = 3256115900 by decide,
        show wordAt wAbc (52 + 2) = 344409900 by decide,
        show wordAt wAbc (52 + 3) = 2987358873 by decide]; decide
    have h14 : compressRounds 4 56 wAbc 952932627 1053056219 4117770203 270520975 1422599787
        3842906959 2672265155 1386118400 = mkState 3064893439 4290184306 3227702383 4241590395
        2988158269 1837350854 2118385806 2606665836 := by
      rw [compressRounds_4_eq, show wordAt wAbc 56 = 4015503821 by decide,
        show wordAt wAbc (56 + 1) = 3957764664 by decide,
        show wordAt wAbc (56 + 2) = 2682456414 by decide,
        show wordAt wAbc (56 + 3) = 2025622859 by decide]; decide
    have h15 : compressRounds 4 60 wAbc 3064893439 4290184306 3227702383 4241590395 2988158269
        1837350854 2118385806 2606665836 = mkState 1349398616 3550093669 80891244 3093179625
        1593118500 4212265488 2492278198 2518632596 := by
      rw [compressRounds_4_eq, show wordAt wAbc 60 = 2755645205 by decide,
        show wordAt wAbc (60 + 1) = 1720397816 by decide,
        show wordAt wAbc (60 + 2) = 4004225740 by decide,
        show wordAt wAbc (60 + 3) = 313650667 by decide]; decide
    rw [show (64 : Nat) = 4 + 60 by rfl, rounds_4_step 60 0 wAbc, h0]; dsimp only
    rw [show (60 : Nat) = 4 + 56 by rfl, rounds_4_step 56 4 wAbc, h1]; dsimp only
    rw [show (56 : Nat) = 4 + 52 by rfl, rounds_4_step 52 8 wAbc, h2]; dsimp only
    rw [show (52 : Nat) = 4 + 48 by rfl, rounds_4_step 48 12 wAbc, h3]; dsimp only
    rw [show (48 : Nat) = 4 + 44 by rfl, rounds_4_step 44 16 wAbc, h4]; dsimp only
    rw [show (44 : Nat) = 4 + 40 by rfl, rounds_4_step 40 20 wAbc, h5]; dsimp only
    rw [show (40 : Nat) = 4 + 36 by rfl, rounds_4_step 36 24 wAbc, h6]; dsimp only
    rw [show (36 : Nat) = 4 + 32 by rfl, rounds_4_step 32 28 wAbc, h7]; dsimp only
    rw [show (32 : Nat) = 4 + 28 by rfl, rounds_4_step 28 32 wAbc, h8]; dsimp only
    rw [show (28 : Nat) = 4 + 24 by rfl, rounds_4_step 24 36 wAbc, h9]; dsimp only
    rw [show (24 : Nat) = 4 + 20 by rfl, rounds_4_step 20 40 wAbc, h10]; dsimp only
    rw [show (20 : Nat) = 4 + 16 by rfl, rounds_4_step 16 44 wAbc, h11]; dsimp only
    rw [show (16 : Nat) = 4 + 12 by rfl, rounds_4_step 12 48 wAbc, h12]; dsimp only
    rw [show (12 : Nat) = 4 + 8 by rfl, rounds_4_step 8 52 wAbc, h13]; dsimp only
    rw [show (8 : Nat) = 4 + 4 by rfl, rounds_4_step 4 56 wAbc, h14]; dsimp only
    exact h15
  unfold sha256
  simp only [ContentDigest.ofProof_raw]
  unfold sha256DigestBytes
  rw [show "abc".toUTF8.size / 64 = 0 by rfl]; dsimp only [compressFullBlocks]
  rw [show (buildPaddedTail "abc".toUTF8).size / 64 = 1 by
    rw [buildPaddedTail_size_short _ (by decide)]]
  simp only [compressFullBlocks, compressBlock, Nat.zero_mul, fill_buildPaddedTail_abc,
    hExpand, sha256InitState, mkState, hRounds]
  rfl

/-- Maximum directory traversal depth for content-addressed repo-fixpoint hashing. -/
def maxRepoScanDepth : Nat := 64

/-- Repository directories excluded from content-addressed source hashing. -/
def isSkippedRepoDir (name : String) : Bool :=
  name == ".lake" || name == ".git" || name == ".scratch"

end AspergillusV2.Temper.CacheKey
