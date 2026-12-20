/-!
  Proof-carrying 64-bit packed bitset leaf wrapper (`AspergillusV2.Types.Values.BitSet`).
  Lives in `*.Types.Values.*`, a recognized value-wrapper module (`INV-ARCH-03`):
  - `PackedBitSet`: `words.size = (universeBits + 63) / 64 ∧ tailMasked words universeBits`
    holds by construction via `private mk ::`.
  - Every operation is total and bounds-checked with zero `!`, zero `getD`/`headD`/`panic*`,
    zero `partial`, zero `unsafe`, zero arbitrary fuel, and standard axioms only.
-/

namespace AspergillusV2.Types.Values

/-- Number of 64-bit words required to hold `universeBits` bits. -/
def wordCount (universeBits : Nat) : Nat := (universeBits + 63) / 64

/-- Low-bit mask keeping strictly bits `0 .. r - 1` (for `r < 64`). -/
def lowBitMask (r : Nat) : UInt64 := ((1 : UInt64) <<< r.toUInt64) - 1

/-- Mask retaining only valid bits in the final 64-bit word for `universeBits`. -/
def tailMask (universeBits : Nat) : UInt64 :=
  let rem := universeBits % 64
  if rem == 0 then 0xFFFFFFFFFFFFFFFF
  else lowBitMask rem

/-- Single-bit mask at position `i % 64` inside word `i / 64`. -/
def singleBitMask (i : Nat) : UInt64 := (1 : UInt64) <<< (i % 64).toUInt64

/-- Invariant asserting that unused tail bits above `universeBits` in the last word are zero. -/
def tailMasked (words : Array UInt64) (universeBits : Nat) : Prop :=
  if h : 0 < words.size then
    words[words.size - 1] &&& tailMask universeBits = words[words.size - 1]
  else True

instance (words : Array UInt64) (universeBits : Nat) : Decidable (tailMasked words universeBits) := by
  unfold tailMasked
  split <;> infer_instance

/-- Compact 64-bit packed bitset over a fixed universe `0 .. universeBits - 1`.
    Invariant enforced by `private mk ::`: exact word count and zeroed unused tail bits. -/
structure PackedBitSet where
  private mk ::
  words        : Array UInt64
  universeBits : Nat
  valid        : words.size = wordCount universeBits ∧ tailMasked words universeBits

namespace PackedBitSet

@[ext] theorem ext {a b : PackedBitSet}
    (hu : a.universeBits = b.universeBits) (hw : a.words = b.words) : a = b := by
  cases a; cases b; simp_all

theorem words_size (b : PackedBitSet) : b.words.size = wordCount b.universeBits := b.valid.1

theorem words_tailMasked (b : PackedBitSet) : tailMasked b.words b.universeBits := b.valid.2

/-! ### Bitwise helper lemmas (isolated once; zero downstream bit-blasting) -/

private theorem ui64_and_all_ones (x : UInt64) : x &&& (0xFFFFFFFFFFFFFFFF : UInt64) = x := by
  apply UInt64.eq_of_toBitVec_eq
  change x.toBitVec &&& BitVec.allOnes 64 = x.toBitVec
  exact BitVec.and_allOnes

private theorem ui64_and_idem (x : UInt64) : x &&& x = x := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.and_self

private theorem ui64_zero_and (x : UInt64) : (0 : UInt64) &&& x = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.zero_and

private theorem ui64_and_assoc (x y z : UInt64) : (x &&& y) &&& z = x &&& (y &&& z) := by
  apply UInt64.eq_of_toBitVec_eq
  simp [UInt64.toBitVec_and, BitVec.and_assoc]

private theorem ui64_and_comm (x y : UInt64) : x &&& y = y &&& x := by
  apply UInt64.eq_of_toBitVec_eq
  simp [UInt64.toBitVec_and, BitVec.and_comm]

private theorem ui64_or_and_distrib (x y z : UInt64) :
    (x ||| y) &&& z = (x &&& z) ||| (y &&& z) := by
  apply UInt64.eq_of_toBitVec_eq
  simp [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.and_or_distrib_right]

private theorem ui64_and_of_and_eq {x y m : UInt64} (h : y &&& m = y) :
    (x &&& y) &&& m = x &&& y := by
  rw [ui64_and_assoc, h]

private theorem getLsbD_singleBitMask (i k : Nat) (hk : k < 64) :
    (singleBitMask i).toBitVec.getLsbD k = (k == i % 64) := by
  have hi : i % 64 < 64 := Nat.mod_lt _ (by omega)
  have hshift : (i % 64).toUInt64.toNat % 64 = i % 64 := by
    simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i % 64 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hi]
  unfold singleBitMask
  rw [UInt64.toBitVec_shiftLeft]
  change (1#64 <<< (((i % 64).toUInt64).toNat % 64)).getLsbD k = (k == i % 64)
  rw [hshift, BitVec.getLsbD_shiftLeft]
  by_cases hlt : k < i % 64
  · have hne : (k == i % 64) = false := by simp; omega
    simp [hlt, hne]
  · by_cases heq : k = i % 64
    · subst heq; simp [hk]
    · have hpos : 0 < k - i % 64 := by omega
      have hne : (k == i % 64) = false := by simp [heq]
      have hbit : (1#64).getLsbD (k - i % 64) = false := by
        simp [BitVec.getLsbD_one]
        omega
      simp [hk, hlt, hbit, hne]

private theorem getLsbD_lowBitMask (r k : Nat) (hr : r < 64) :
    (lowBitMask r).toBitVec.getLsbD k = decide (k < r) := by
  unfold lowBitMask
  have hval : ((1 : UInt64) <<< r.toUInt64 - 1).toNat = 2 ^ r - 1 := by
    have hr64 : r < 2 ^ 64 := by omega
    have hpow_lt : 2 ^ r < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hr
    have h1 : ((1 : UInt64) <<< r.toUInt64).toNat = 2 ^ r := by
      rw [UInt64.toNat_shiftLeft]
      simp [Nat.mod_eq_of_lt hr64, Nat.mod_eq_of_lt hr, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt hpow_lt]
    rw [UInt64.toNat_sub_of_le]
    · rw [h1]; rfl
    · change (1 : Nat) ≤ ((1 : UInt64) <<< r.toUInt64).toNat
      rw [h1]; exact Nat.one_le_two_pow
  change (((1 : UInt64) <<< r.toUInt64 - 1).toNat).testBit k = decide (k < r)
  rw [hval, Nat.testBit_two_pow_sub_one]

private theorem getLsbD_allOnes (k : Nat) (hk : k < 64) :
    (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD k = true := by
  have h : (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 := rfl
  rw [h, BitVec.getLsbD_allOnes]
  exact decide_eq_true hk

private theorem getLsbD_tailMask (n k : Nat) (hk : k < 64) :
    (tailMask n).toBitVec.getLsbD k = decide (n % 64 = 0 ∨ k < n % 64) := by
  unfold tailMask
  by_cases hrem : n % 64 = 0
  · simp only [hrem, beq_self_eq_true, ite_true, true_or, decide_true]
    exact getLsbD_allOnes k hk
  · have hlt : n % 64 < 64 := Nat.mod_lt _ (by omega)
    have hbeq : (n % 64 == 0) = false := by simp [hrem]
    simp [hbeq, getLsbD_lowBitMask (n % 64) k hlt, hrem]

/-- UInt64 extensionality via LSB bits (isolated once to keep downstream proofs free of bit-blasting). -/
private theorem ui64_eq_of_getLsbD {x y : UInt64}
    (h : ∀ k < 64, x.toBitVec.getLsbD k = y.toBitVec.getLsbD k) : x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq h)

private theorem bit_and_eq_left_iff_imp (x y : UInt64) :
    x &&& y = x ↔ ∀ k < 64, x.toBitVec.getLsbD k = true → y.toBitVec.getLsbD k = true := by
  constructor
  · intro h k hk hx
    have := congrArg (fun u : UInt64 => u.toBitVec.getLsbD k) h
    simp [UInt64.toBitVec_and, BitVec.getLsbD_and, hx] at this
    exact this
  · intro h
    apply ui64_eq_of_getLsbD
    intro k hk
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
    cases hx : x.toBitVec.getLsbD k
    · simp
    · simp [h k hk hx]

private theorem testBit_word_iff (w m : UInt64) (k : Nat) (hk : k < 64)
    (hm : m.toBitVec.getLsbD k = true) (hother : ∀ j < 64, j ≠ k → m.toBitVec.getLsbD j = false) :
    (w &&& m != 0) = w.toBitVec.getLsbD k := by
  cases hw : w.toBitVec.getLsbD k
  · have hz : w &&& m = 0 := by
      apply ui64_eq_of_getLsbD
      intro j hj
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, show (0 : UInt64).toBitVec = 0#64 from rfl,
        BitVec.getLsbD_zero]
      by_cases hjk : j = k
      · subst hjk; simp [hw]
      · simp [hother j hj hjk]
    simp [hz]
  · have hnz : w &&& m ≠ 0 := by
      intro hz
      have := congrArg (fun u : UInt64 => u.toBitVec.getLsbD k) hz
      simp [UInt64.toBitVec_and, BitVec.getLsbD_and, hw, hm] at this
    simp [hnz]

private theorem singleBitMask_and_tailMask (n i : Nat) (hi : i < n)
    (hlast : i / 64 = wordCount n - 1) :
    singleBitMask i &&& tailMask n = singleBitMask i := by
  rw [bit_and_eq_left_iff_imp]
  intro k hk hbit
  rw [getLsbD_singleBitMask i k hk] at hbit
  have hki : k = i % 64 := eq_of_beq hbit
  rw [getLsbD_tailMask n k hk]
  apply decide_eq_true
  by_cases hrem : n % 64 = 0
  · exact .inl hrem
  · right
    have hdiv : i = 64 * (i / 64) + i % 64 := by omega
    have hwc : wordCount n = n / 64 + 1 := by unfold wordCount; omega
    have hlast' : i / 64 = n / 64 := by omega
    omega

private theorem tailMask_word_bit_lt (n i : Nat) (hn : 0 < n) (hlast : i / 64 = wordCount n - 1)
    (hbit : (tailMask n).toBitVec.getLsbD (i % 64) = true) : i < n := by
  have hk : i % 64 < 64 := Nat.mod_lt _ (by omega)
  rw [getLsbD_tailMask n (i % 64) hk] at hbit
  have hor := of_decide_eq_true hbit
  unfold wordCount at hlast
  rcases hor with hrem | hlt <;> omega

private theorem div_lt_wordCount_iff (i n : Nat) :
    i / 64 < wordCount n ↔ i < wordCount n * 64 := by
  unfold wordCount; omega

/-! ### Constructors and Basic Operations -/

/-- Empty bitset with `n` bits (all zero). -/
def empty (n : Nat) : PackedBitSet :=
  { words := Array.replicate (wordCount n) 0
    universeBits := n
    valid := by
      refine ⟨by simp, ?_⟩
      unfold tailMasked
      split <;> simp }

/-- Full bitset with every bit `0 .. n - 1` set to `1`. -/
def full (n : Nat) : PackedBitSet :=
  let w := wordCount n
  let base := Array.replicate w (0xFFFFFFFFFFFFFFFF : UInt64)
  let words :=
    if h : 0 < w then
      base.set (w - 1) (tailMask n) (by simp [base]; omega)
    else base
  { words := words
    universeBits := n
    valid := by
      refine ⟨?_, ?_⟩
      · dsimp [words]
        split <;> simp [base, w]
      · unfold tailMasked
        dsimp [words]
        by_cases hw : 0 < w
        · have hsz : base.size = w := Array.size_replicate
          have hsetSz : (base.set (w - 1) (tailMask n) (by simp [base]; omega)).size = w := by
            rw [Array.size_set, hsz]
          simp only [hw, dite_true, hsetSz, Array.getElem_set, ite_true, ui64_and_idem]
        · have hsz : base.size = w := Array.size_replicate
          simp only [hw, dite_false, hsz] }

/-- Read bit `i` (returns `false` when `i` is outside the universe). -/
def get (b : PackedBitSet) (i : Nat) : Bool :=
  if h : i / 64 < b.words.size then
    (b.words[i / 64] &&& singleBitMask i) != 0
  else false

theorem get_eq_getLsbD (b : PackedBitSet) (i : Nat) :
    b.get i =
      if h : i / 64 < b.words.size then
        b.words[i / 64].toBitVec.getLsbD (i % 64)
      else false := by
  unfold get
  split
  · rename_i h
    have hk : i % 64 < 64 := Nat.mod_lt _ (by omega)
    apply testBit_word_iff _ _ (i % 64) hk
    · simp [getLsbD_singleBitMask i (i % 64) hk]
    · intro j hj hne
      simp [getLsbD_singleBitMask i j hj, hne]
  · rfl

/-- Every set bit lies strictly within `0 .. b.universeBits - 1`. -/
theorem lt_universeBits_of_get_true (b : PackedBitSet) (i : Nat) (h : b.get i = true) :
    i < b.universeBits := by
  rw [get_eq_getLsbD] at h
  split at h
  · rename_i hw
    by_cases hlast : i / 64 = b.words.size - 1
    · have htm : tailMasked b.words b.universeBits := b.words_tailMasked
      unfold tailMasked at htm
      have hpos : 0 < b.words.size := by omega
      have hn : 0 < b.universeBits := by
        have hsz := b.words_size; unfold wordCount at hsz; omega
      simp only [hpos, dite_true] at htm
      have himp := (bit_and_eq_left_iff_imp _ _).mp htm (i % 64) (Nat.mod_lt _ (by omega))
      have hw' : b.words[i / 64] = b.words[b.words.size - 1] := by congr 1
      rw [hw'] at h
      have htmBit := himp h
      exact tailMask_word_bit_lt b.universeBits i hn (by rw [← b.words_size]; exact hlast) htmBit
    · have hsz : b.words.size = wordCount b.universeBits := b.words_size
      unfold wordCount at hsz
      omega
  · simp at h

@[simp] theorem get_eq_false_of_ge (b : PackedBitSet) (i : Nat) (hi : b.universeBits ≤ i) :
    b.get i = false := by
  cases hg : b.get i
  · rfl
  · exact absurd (b.lt_universeBits_of_get_true i hg) (by omega)

/-- Extensionality by bit membership for bitsets over the same universe. -/
theorem ext_of_get {a b : PackedBitSet} (hu : a.universeBits = b.universeBits)
    (h : ∀ i, a.get i = b.get i) : a = b := by
  apply ext hu
  have hsz : a.words.size = b.words.size := by rw [a.words_size, b.words_size, hu]
  apply Array.ext hsz
  intro w hwa hwb
  apply ui64_eq_of_getLsbD
  intro k hk
  let i := w * 64 + k
  have hdiv : i / 64 = w := by dsimp [i]; omega
  have hmod : i % 64 = k := by dsimp [i]; omega
  have hi := h i
  rw [get_eq_getLsbD, get_eq_getLsbD] at hi
  simp only [hdiv, hmod, hwa, hwb, dite_true] at hi
  exact hi

@[simp] theorem empty_universeBits (n : Nat) : (empty n).universeBits = n := rfl

@[simp] theorem get_empty (n i : Nat) : (empty n).get i = false := by
  rw [get_eq_getLsbD]
  split
  · simp [empty]
  · rfl

@[simp] theorem full_universeBits (n : Nat) : (full n).universeBits = n := rfl

@[simp] theorem get_full (n i : Nat) : (full n).get i = decide (i < n) := by
  rw [get_eq_getLsbD]
  have hsz : (full n).words.size = wordCount n := (full n).words_size
  by_cases hlt : i < n
  · have hw : i / 64 < wordCount n := by unfold wordCount; omega
    have hwPos : 0 < wordCount n := by omega
    have hw' : i / 64 < (full n).words.size := by omega
    have hword : (full n).words[i / 64] =
        if wordCount n - 1 = i / 64 then tailMask n else (0xFFFFFFFFFFFFFFFF : UInt64) := by
      have h1 : (full n).words =
          (Array.replicate (wordCount n) (0xFFFFFFFFFFFFFFFF : UInt64)).set
            (wordCount n - 1) (tailMask n) (by simp; omega) := by
        unfold full; simp [hwPos]
      simp only [h1, Array.getElem_set, Array.getElem_replicate]
    simp only [hw', dite_true, hlt, decide_true, hword]
    by_cases hlast : wordCount n - 1 = i / 64
    · simp only [hlast, ite_true]
      have hk : i % 64 < 64 := Nat.mod_lt _ (by omega)
      rw [getLsbD_tailMask n (i % 64) hk]
      apply decide_eq_true
      by_cases hrem : n % 64 = 0
      · exact .inl hrem
      · right
        unfold wordCount at hlast
        omega
    · simp only [hlast, ite_false]
      exact getLsbD_allOnes (i % 64) (Nat.mod_lt _ (by omega))
  · simp only [hlt, decide_false]
    split
    · rename_i hw'
      have hwc : i / 64 < wordCount n := by rwa [← hsz]
      have hwPos : 0 < wordCount n := by omega
      have hlast : wordCount n - 1 = i / 64 := by unfold wordCount at hwc ⊢; omega
      have h1 : (full n).words =
          (Array.replicate (wordCount n) (0xFFFFFFFFFFFFFFFF : UInt64)).set
            (wordCount n - 1) (tailMask n) (by simp; omega) := by
        simp [full, hwPos]
      have hword : (full n).words[i / 64] = tailMask n := by
        simp [h1, hlast]
      rw [hword]
      have hk : i % 64 < 64 := Nat.mod_lt _ (by omega)
      rw [getLsbD_tailMask n (i % 64) hk]
      apply decide_eq_false
      have hn : 0 < n := by unfold wordCount at hwPos; omega
      unfold wordCount at hlast
      omega
    · rfl

/-- Insert bit `i` (no-op if `i ≥ b.universeBits`). -/
def insert (b : PackedBitSet) (i : Nat) : PackedBitSet :=
  if hi : i < b.universeBits then
    have hw : i / 64 < b.words.size := by rw [b.words_size]; unfold wordCount; omega
    let newWord := b.words[i / 64] ||| singleBitMask i
    let newWords := b.words.set (i / 64) newWord hw
    { words := newWords
      universeBits := b.universeBits
      valid := by
        refine ⟨by simp [newWords, b.words_size], ?_⟩
        unfold tailMasked
        by_cases hpos : 0 < newWords.size
        · simp only [hpos, dite_true]
          have hposB : 0 < b.words.size := by simp [newWords] at hpos; exact hpos
          have htmB : b.words[b.words.size - 1] &&& tailMask b.universeBits =
              b.words[b.words.size - 1] := by
            have := b.words_tailMasked
            unfold tailMasked at this
            simp only [hposB, dite_true] at this
            exact this
          simp only [newWords, Array.size_set, Array.getElem_set]
          by_cases hlast : i / 64 = b.words.size - 1
          · simp only [hlast, ite_true]
            have hmask := singleBitMask_and_tailMask b.universeBits i hi
              (by rw [← b.words_size]; exact hlast)
            have heqWord : b.words[i / 64] = b.words[b.words.size - 1] := by congr 1
            dsimp [newWord]
            rw [heqWord, ui64_or_and_distrib, htmB, hmask]
          · simp [hlast, htmB]
        · simp only [hpos, dite_false] }
  else b

@[simp] theorem insert_universeBits (b : PackedBitSet) (i : Nat) :
    (b.insert i).universeBits = b.universeBits := by
  unfold insert; split <;> rfl

@[simp] theorem get_insert (b : PackedBitSet) (i k : Nat) :
    (b.insert i).get k = (b.get k || (decide (k = i) && decide (i < b.universeBits))) := by
  unfold insert
  by_cases hi : i < b.universeBits
  · have hw : i / 64 < b.words.size := by rw [b.words_size]; unfold wordCount; omega
    simp only [hi, dite_true, decide_true, Bool.and_true]
    rw [get_eq_getLsbD, get_eq_getLsbD]
    by_cases hk : k / 64 < b.words.size
    · simp only [Array.size_set, hk, dite_true, Array.getElem_set]
      by_cases hsame : i / 64 = k / 64
      · simp only [hsame, ite_true, UInt64.toBitVec_or, BitVec.getLsbD_or,
          getLsbD_singleBitMask i (k % 64) (Nat.mod_lt _ (by omega))]
        have heq : (k % 64 == i % 64) = decide (k = i) := by
          by_cases h : k = i
          · subst h; simp
          · simp [h]; omega
        rw [heq]
      · have hne : k ≠ i := fun h => hsame (by subst h; rfl)
        simp [hsame, hne]
    · have hne : k ≠ i := fun h => hk (by subst h; exact hw)
      simp [Array.size_set, hk, hne]
  · simp [hi]

/-- Word-by-word intersection. If universe sizes disagree, returns `empty a.universeBits`. -/
def inter (a b : PackedBitSet) : PackedBitSet :=
  if hu : a.universeBits = b.universeBits then
    let words := a.words.zipWith (· &&& ·) b.words
    { words := words
      universeBits := a.universeBits
      valid := by
        have hsz : a.words.size = b.words.size := by rw [a.words_size, b.words_size, hu]
        have hwsz : words.size = a.words.size := by
          simp [words, Array.size_zipWith, hsz]
        refine ⟨by rw [hwsz, a.words_size], ?_⟩
        unfold tailMasked
        by_cases hpos : 0 < words.size
        · simp only [hpos, dite_true]
          have hposB : 0 < b.words.size := by omega
          have htmB : b.words[b.words.size - 1] &&& tailMask b.universeBits =
              b.words[b.words.size - 1] := by
            have := b.words_tailMasked
            unfold tailMasked at this
            simp only [hposB, dite_true] at this
            exact this
          rw [hu]
          have haIdx : words.size - 1 < a.words.size := by omega
          have hbIdx : words.size - 1 < b.words.size := by omega
          have hzip : words[words.size - 1] =
              a.words[words.size - 1] &&& b.words[words.size - 1] := by
            simp [words]
          rw [hzip]
          have hlastEq : b.words[words.size - 1] = b.words[b.words.size - 1] := by
            congr 1; omega
          rw [hlastEq]
          exact ui64_and_of_and_eq htmB
        · simp only [hpos, dite_false] }
  else empty a.universeBits

@[simp] theorem inter_universeBits (a b : PackedBitSet) :
    (a.inter b).universeBits = a.universeBits := by
  unfold inter; split <;> simp

@[simp] theorem get_inter (a b : PackedBitSet) (i : Nat) :
    (a.inter b).get i = (decide (a.universeBits = b.universeBits) && a.get i && b.get i) := by
  by_cases hu : a.universeBits = b.universeBits
  · have hsz : a.words.size = b.words.size := by rw [a.words_size, b.words_size, hu]
    unfold inter
    simp only [hu, dite_true, decide_true, Bool.true_and]
    rw [get_eq_getLsbD, get_eq_getLsbD, get_eq_getLsbD]
    have hwsz : (a.words.zipWith (· &&& ·) b.words).size = a.words.size := by
      simp [Array.size_zipWith, hsz]
    by_cases hw : i / 64 < a.words.size
    · have hwb : i / 64 < b.words.size := by omega
      simp only [hwsz, hw, hwb, dite_true, Array.getElem_zipWith, UInt64.toBitVec_and,
        BitVec.getLsbD_and]
    · simp [hwsz, hw]
  · unfold inter
    simp [hu]

/-- Clear every bit at index `≥ i`, retaining strictly bits `0 .. i - 1`. -/
def clearAbove (b : PackedBitSet) (i : Nat) : PackedBitSet :=
  let cutWord := i / 64
  let cutRem := i % 64
  let words := Array.ofFn fun (j : Fin b.words.size) =>
    if j.val < cutWord then b.words[j.val]
    else if j.val == cutWord then b.words[j.val] &&& lowBitMask cutRem
    else 0
  { words := words
    universeBits := b.universeBits
    valid := by
      have hwsz : words.size = b.words.size := Array.size_ofFn
      refine ⟨by rw [hwsz, b.words_size], ?_⟩
      unfold tailMasked
      by_cases hpos : 0 < words.size
      · simp only [hpos, dite_true]
        have hposB : 0 < b.words.size := by omega
        have htmB : b.words[b.words.size - 1] &&& tailMask b.universeBits =
            b.words[b.words.size - 1] := by
          have := b.words_tailMasked
          unfold tailMasked at this
          simp only [hposB, dite_true] at this
          exact this
        have hget : words[words.size - 1] =
            if b.words.size - 1 < cutWord then b.words[b.words.size - 1]
            else if b.words.size - 1 == cutWord then b.words[b.words.size - 1] &&& lowBitMask cutRem
            else 0 := by
          simp only [words, Array.getElem_ofFn, hwsz]
        rw [hget]
        split
        · exact htmB
        · split
          · rw [ui64_and_comm (b.words[b.words.size - 1]) (lowBitMask cutRem)]
            exact ui64_and_of_and_eq htmB
          · exact ui64_zero_and _
      · simp only [hpos, dite_false] }

@[simp] theorem clearAbove_universeBits (b : PackedBitSet) (i : Nat) :
    (b.clearAbove i).universeBits = b.universeBits := rfl

@[simp] theorem get_clearAbove (b : PackedBitSet) (i k : Nat) :
    (b.clearAbove i).get k = (decide (k < i) && b.get k) := by
  rw [get_eq_getLsbD, get_eq_getLsbD]
  have hwsz : (b.clearAbove i).words.size = b.words.size := Array.size_ofFn
  by_cases hw : k / 64 < b.words.size
  · simp only [hwsz, hw, dite_true]
    have hget : (b.clearAbove i).words[k / 64] =
        if k / 64 < i / 64 then b.words[k / 64]
        else if k / 64 == i / 64 then b.words[k / 64] &&& lowBitMask (i % 64)
        else 0 := by
      simp only [clearAbove, Array.getElem_ofFn]
    rw [hget]
    by_cases hlt : k / 64 < i / 64
    · have hki : k < i := by omega
      simp [hlt, hki]
    · by_cases heq : k / 64 = i / 64
      · have hrem : i % 64 < 64 := Nat.mod_lt _ (by omega)
        have hki : decide (k < i) = decide (k % 64 < i % 64) := by
          by_cases h : k < i
          · simp [h]; omega
          · simp [h]; omega
        simp [heq, UInt64.toBitVec_and, BitVec.getLsbD_and,
          getLsbD_lowBitMask (i % 64) (k % 64) hrem, hki, Bool.and_comm]
      · have hnotlt : ¬ k < i := by omega
        have hbeq : (k / 64 == i / 64) = false := by simp [heq]
        simp [hlt, hbeq, hnotlt]
  · simp [hwsz, hw]

/-! ### Subset, Prefix Agreement, and Lectic Order -/

private def isSubsetWords (a b : Array UInt64) (hsz : a.size = b.size) (j : Nat) : Bool :=
  if h : j < a.size then
    (a[j] &&& b[j] == a[j]) && isSubsetWords a b hsz (j + 1)
  else true
termination_by a.size - j

private theorem isSubsetWords_eq_true_iff (a b : Array UInt64) (hsz : a.size = b.size) (j : Nat) :
    isSubsetWords a b hsz j = true ↔
      ∀ w (hw : w < a.size), j ≤ w → a[w] &&& b[w] = a[w] := by
  unfold isSubsetWords
  split
  · rename_i h
    rw [Bool.and_eq_true, beq_iff_eq, isSubsetWords_eq_true_iff a b hsz (j + 1)]
    constructor
    · rintro ⟨hj, hrest⟩ w hw hle
      by_cases heq : w = j
      · subst heq; exact hj
      · exact hrest w hw (by omega)
    · intro hall
      exact ⟨hall j h (Nat.le_refl _), fun w hw hle => hall w hw (by omega)⟩
  · rename_i h
    constructor
    · intro _ w hw hle; omega
    · intro _; rfl
termination_by a.size - j

/-- Word-level subset test `a ⊆ b`. Returns `false` if universe sizes differ. -/
def isSubset (a b : PackedBitSet) : Bool :=
  if hu : a.universeBits = b.universeBits then
    isSubsetWords a.words b.words (by rw [a.words_size, b.words_size, hu]) 0
  else false

/-- Semantic characterization of `isSubset` in terms of bit membership. -/
theorem isSubset_iff_get (a b : PackedBitSet) :
    a.isSubset b = true ↔ a.universeBits = b.universeBits ∧ ∀ i, a.get i = true → b.get i = true := by
  by_cases hu : a.universeBits = b.universeBits
  · have hsz : a.words.size = b.words.size := by rw [a.words_size, b.words_size, hu]
    unfold isSubset
    simp only [hu, dite_true, true_and]
    rw [isSubsetWords_eq_true_iff a.words b.words hsz 0]
    constructor
    · intro hwords i ha
      rw [get_eq_getLsbD] at ha ⊢
      split at ha
      · rename_i hw
        have hwb : i / 64 < b.words.size := by omega
        simp only [hwb, dite_true]
        exact (bit_and_eq_left_iff_imp _ _).mp (hwords (i / 64) hw (Nat.zero_le _))
          (i % 64) (Nat.mod_lt _ (by omega)) ha
      · simp at ha
    · intro hget w hw _
      rw [bit_and_eq_left_iff_imp]
      intro k hk hbit
      let i := w * 64 + k
      have hdiv : i / 64 = w := by dsimp [i]; omega
      have hmod : i % 64 = k := by dsimp [i]; omega
      have hwb : w < b.words.size := by omega
      have ha : a.get i = true := by
        rw [get_eq_getLsbD]
        simp only [hdiv, hmod, hw, dite_true]
        exact hbit
      have hb := hget i ha
      rw [get_eq_getLsbD] at hb
      simp only [hdiv, hmod, hwb, dite_true] at hb
      exact hb
  · unfold isSubset
    simp [hu]

theorem isSubset_refl (a : PackedBitSet) : a.isSubset a = true :=
  (isSubset_iff_get a a).mpr ⟨rfl, fun _ h => h⟩

theorem isSubset_antisymm {a b : PackedBitSet}
    (hab : a.isSubset b = true) (hba : b.isSubset a = true) : a = b := by
  have ⟨hu, h1⟩ := (isSubset_iff_get a b).mp hab
  have ⟨_, h2⟩ := (isSubset_iff_get b a).mp hba
  apply ext_of_get hu
  intro i
  cases ha : a.get i <;> cases hb : b.get i
  · rfl
  · exact absurd (h2 i hb) (by simp [ha])
  · exact absurd (h1 i ha) (by simp [hb])
  · rfl

theorem isSubset_trans {a b c : PackedBitSet}
    (hab : a.isSubset b = true) (hbc : b.isSubset c = true) : a.isSubset c = true := by
  have ⟨hu1, h1⟩ := (isSubset_iff_get a b).mp hab
  have ⟨hu2, h2⟩ := (isSubset_iff_get b c).mp hbc
  exact (isSubset_iff_get a c).mpr ⟨hu1.trans hu2, fun i ha => h2 i (h1 i ha)⟩

@[simp] theorem isSubset_inter_left (a b : PackedBitSet) :
    (a.inter b).isSubset a = true :=
  (isSubset_iff_get (a.inter b) a).mpr ⟨inter_universeBits a b, fun i hi => by
    simp only [get_inter, Bool.and_eq_true] at hi
    exact hi.1.2⟩

private def agreesBelowWords (a b : Array UInt64) (hsz : a.size = b.size)
    (cutWord cutRem j : Nat) : Bool :=
  if h : j < a.size then
    if j < cutWord then
      (a[j] == b[j]) && agreesBelowWords a b hsz cutWord cutRem (j + 1)
    else if j == cutWord then
      if cutRem == 0 then true
      else (a[j] &&& lowBitMask cutRem) == (b[j] &&& lowBitMask cutRem)
    else true
  else true
termination_by a.size - j

private theorem agreesBelowWords_iff (a b : Array UInt64) (hsz : a.size = b.size)
    (cutWord cutRem j : Nat) (hrem : cutRem < 64) :
    agreesBelowWords a b hsz cutWord cutRem j = true ↔
      ∀ w (hw : w < a.size), j ≤ w →
        (w < cutWord → a[w] = b[w]) ∧
        (w = cutWord → ∀ k < cutRem, a[w].toBitVec.getLsbD k = b[w].toBitVec.getLsbD k) := by
  unfold agreesBelowWords
  split
  · rename_i h
    by_cases hlt : j < cutWord
    · simp only [hlt, ite_true, Bool.and_eq_true, beq_iff_eq,
        agreesBelowWords_iff a b hsz cutWord cutRem (j + 1) hrem]
      constructor
      · rintro ⟨hj, hrest⟩ w hw hle
        by_cases heq : w = j
        · subst heq; exact ⟨fun _ => hj, fun hwc => by omega⟩
        · exact hrest w hw (by omega)
      · intro hall
        exact ⟨(hall j h (Nat.le_refl _)).1 hlt, fun w hw hle => hall w hw (by omega)⟩
    · by_cases heq : j = cutWord
      · subst heq
        simp only [hlt, ite_false, beq_self_eq_true, ite_true]
        by_cases hzero : cutRem = 0
        · subst hzero
          simp only [beq_self_eq_true, ite_true, true_iff]
          intro w hw hle
          exact ⟨fun hwc => by omega, fun _ k hk => by omega⟩
        · have hbeq : (cutRem == 0) = false := by simp [hzero]
          simp only [hbeq, Bool.false_eq_true, ite_false, beq_iff_eq]
          constructor
          · intro hmask w hw hle
            refine ⟨fun hwc => by omega, fun hweq k hk => ?_⟩
            subst hweq
            have hbit := congrArg (fun u : UInt64 => u.toBitVec.getLsbD k) hmask
            simp [UInt64.toBitVec_and, BitVec.getLsbD_and,
              getLsbD_lowBitMask cutRem k hrem, hk] at hbit
            exact hbit
          · intro hall
            have hbits := (hall j h (Nat.le_refl _)).2 rfl
            apply ui64_eq_of_getLsbD
            intro k _hk64
            simp only [UInt64.toBitVec_and, BitVec.getLsbD_and,
              getLsbD_lowBitMask cutRem k hrem]
            by_cases hk : k < cutRem
            · simp [hk, hbits k hk]
            · simp [hk]
      · have hbeq : (j == cutWord) = false := by simp [heq]
        simp only [hlt, hbeq, Bool.false_eq_true, ite_false, true_iff]
        intro w hw hle
        exact ⟨fun hwc => by omega, fun hweq => by omega⟩
  · rename_i h
    constructor
    · intro _ w hw hle; omega
    · intro _; rfl
termination_by a.size - j

/-- Word-level prefix agreement check: `a` and `b` agree on every bit `k < i`. -/
def agreesBelow (a b : PackedBitSet) (i : Nat) : Bool :=
  if hu : a.universeBits = b.universeBits then
    agreesBelowWords a.words b.words (by rw [a.words_size, b.words_size, hu]) (i / 64) (i % 64) 0
  else false

/-- Semantic characterization of `agreesBelow` in terms of bit membership. -/
theorem agreesBelow_iff_get (a b : PackedBitSet) (i : Nat) :
    a.agreesBelow b i = true ↔ a.universeBits = b.universeBits ∧ ∀ k < i, a.get k = b.get k := by
  by_cases hu : a.universeBits = b.universeBits
  · have hsz : a.words.size = b.words.size := by rw [a.words_size, b.words_size, hu]
    unfold agreesBelow
    simp only [hu, dite_true, true_and]
    rw [agreesBelowWords_iff a.words b.words hsz (i / 64) (i % 64) 0 (Nat.mod_lt _ (by omega))]
    constructor
    · intro hwords k hk
      rw [get_eq_getLsbD, get_eq_getLsbD]
      by_cases hw : k / 64 < a.words.size
      · have hwb : k / 64 < b.words.size := by omega
        simp only [hw, hwb, dite_true]
        have hspec := hwords (k / 64) hw (Nat.zero_le _)
        by_cases hlt : k / 64 < i / 64
        · rw [hspec.1 hlt]
        · have heq : k / 64 = i / 64 := by omega
          exact hspec.2 heq (k % 64) (by omega)
      · simp [hw, show ¬ k / 64 < b.words.size by omega]
    · intro hget w hw _
      have hwb : w < b.words.size := by omega
      constructor
      · intro hlt
        apply ui64_eq_of_getLsbD
        intro r hr
        let k := w * 64 + r
        have hk : k < i := by dsimp [k]; omega
        have hdiv : k / 64 = w := by dsimp [k]; omega
        have hmod : k % 64 = r := by dsimp [k]; omega
        have hkEq := hget k hk
        rw [get_eq_getLsbD, get_eq_getLsbD] at hkEq
        simp only [hdiv, hmod, hw, hwb, dite_true] at hkEq
        exact hkEq
      · intro heq r hr
        let k := w * 64 + r
        have hk : k < i := by dsimp [k]; omega
        have hdiv : k / 64 = w := by dsimp [k]; omega
        have hmod : k % 64 = r := by dsimp [k]; omega
        have hkEq := hget k hk
        rw [get_eq_getLsbD, get_eq_getLsbD] at hkEq
        simp only [hdiv, hmod, hw, hwb, dite_true] at hkEq
        exact hkEq
  · unfold agreesBelow
    simp [hu]

/-! ### Constant-time SWAR popCount -/

/-- Constant-time 64-bit Hamming weight (Hacker's Delight SWAR). -/
def popCount64 (x : UInt64) : Nat :=
  let x := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let x := (x &&& (0x3333333333333333 : UInt64)) + ((x >>> 2) &&& (0x3333333333333333 : UInt64))
  let x := (x + (x >>> 4)) &&& (0x0F0F0F0F0F0F0F0F : UInt64)
  ((x * (0x0101010101010101 : UInt64)) >>> 56).toNat

/-- Total number of set bits in `b`. -/
def popCount (b : PackedBitSet) : Nat :=
  b.words.foldl (fun acc w => acc + popCount64 w) 0

/-! ### Lectic Rank and Total Ordering (Ganter `NextClosure` Termination Measure) -/

/-- Binary rank of the first `k` bits of `b` with bit `0` most significant. -/
def bitLexRankAux (b : PackedBitSet) : Nat → Nat
  | 0     => 0
  | k + 1 => bitLexRankAux b k * 2 + (if b.get k then 1 else 0)

/-- Lectic rank of `b` in `0 .. 2^universeBits - 1` (bit `0` most significant). -/
def bitLexRank (b : PackedBitSet) : Nat :=
  bitLexRankAux b b.universeBits

theorem bitLexRankAux_lt (b : PackedBitSet) (k : Nat) :
    bitLexRankAux b k < 2 ^ k := by
  induction k with
  | zero => simp [bitLexRankAux]
  | succ k ih =>
    simp only [bitLexRankAux, Nat.pow_succ]
    cases b.get k <;> simp <;> omega

theorem bitLexRank_lt (b : PackedBitSet) :
    b.bitLexRank < 2 ^ b.universeBits :=
  bitLexRankAux_lt b b.universeBits

private theorem bitLexRankAux_eq_of_agreesBelow {a b : PackedBitSet} :
    ∀ k, (∀ j < k, a.get j = b.get j) → bitLexRankAux a k = bitLexRankAux b k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [bitLexRankAux]
    rw [bitLexRankAux_eq_of_agreesBelow k (fun j hj => h j (by omega)), h k (by omega)]

private theorem bitLexRankAux_lt_of_step {a b : PackedBitSet} {i : Nat}
    (hagree : ∀ j < i, a.get j = b.get j)
    (ha : a.get i = false) (hb : b.get i = true) :
    ∀ k, i < k → bitLexRankAux a k < bitLexRankAux b k
  | 0, h => by omega
  | k + 1, h => by
    simp only [bitLexRankAux]
    by_cases heq : k = i
    · subst heq
      rw [bitLexRankAux_eq_of_agreesBelow k hagree, ha, hb]
      simp
    · have ih := bitLexRankAux_lt_of_step hagree ha hb k (by omega)
      cases a.get k <;> cases b.get k <;> simp <;> omega

/-- Fundamental termination lemma for Ganter's `NextClosure`: if `a` and `b` share the same
    universe, agree below `i < universeBits`, `a` lacks `i`, and `b` contains `i`, then
    `a.bitLexRank < b.bitLexRank`. -/
theorem bitLexRank_lt_of_agreesBelow {a b : PackedBitSet} {i : Nat}
    (hu : a.universeBits = b.universeBits) (hi : i < a.universeBits)
    (hagree : a.agreesBelow b i = true)
    (ha : a.get i = false) (hb : b.get i = true) :
    a.bitLexRank < b.bitLexRank := by
  unfold bitLexRank
  rw [← hu]
  exact bitLexRankAux_lt_of_step ((agreesBelow_iff_get a b i).mp hagree).2 ha hb a.universeBits hi

private def firstDiffBitLt (x y : UInt64) (r : Nat) : Bool :=
  if r < 64 then
    if x.toBitVec.getLsbD r == y.toBitVec.getLsbD r then
      firstDiffBitLt x y (r + 1)
    else y.toBitVec.getLsbD r
  else false
termination_by 64 - r

private theorem firstDiffBitLt_iff (x y : UInt64) (r : Nat) :
    firstDiffBitLt x y r = true ↔
      ∃ k, r ≤ k ∧ k < 64 ∧
        (∀ j, r ≤ j → j < k → x.toBitVec.getLsbD j = y.toBitVec.getLsbD j) ∧
        x.toBitVec.getLsbD k = false ∧ y.toBitVec.getLsbD k = true := by
  unfold firstDiffBitLt
  split
  · rename_i hr
    by_cases heq : x.toBitVec.getLsbD r = y.toBitVec.getLsbD r
    · simp only [heq, beq_self_eq_true, ite_true, firstDiffBitLt_iff x y (r + 1)]
      constructor
      · rintro ⟨k, hle, hlt, hagree, hx, hy⟩
        refine ⟨k, by omega, hlt, fun j h1 h2 => ?_, hx, hy⟩
        by_cases hj : j = r
        · subst hj; exact heq
        · exact hagree j (by omega) h2
      · rintro ⟨k, hle, hlt, hagree, hx, hy⟩
        have hne : k ≠ r := by intro h; subst h; simp [hx, hy] at heq
        exact ⟨k, by omega, hlt, fun j h1 h2 => hagree j (by omega) h2, hx, hy⟩
    · have hbeq : (x.toBitVec.getLsbD r == y.toBitVec.getLsbD r) = false := by
        cases hx : x.toBitVec.getLsbD r <;> cases hy : y.toBitVec.getLsbD r <;> simp_all
      simp only [hbeq, Bool.false_eq_true, ite_false]
      constructor
      · intro hy
        have hx : x.toBitVec.getLsbD r = false := by
          cases h : x.toBitVec.getLsbD r <;> simp_all
        exact ⟨r, Nat.le_refl _, hr, fun j h1 h2 => by omega, hx, hy⟩
      · rintro ⟨k, hle, _, hagree, _, hy⟩
        by_cases hk : k = r
        · subst hk; exact hy
        · exact absurd (hagree r (Nat.le_refl _) (by omega)) heq
  · rename_i hr
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro k hk
    omega
termination_by 64 - r

private def lexLtWords (a b : Array UInt64) (hsz : a.size = b.size) (j : Nat) : Bool :=
  if h : j < a.size then
    if a[j] == b[j] then lexLtWords a b hsz (j + 1)
    else firstDiffBitLt a[j] b[j] 0
  else false
termination_by a.size - j

private theorem lexLtWords_iff (a b : Array UInt64) (hsz : a.size = b.size) (j : Nat) :
    lexLtWords a b hsz j = true ↔
      ∃ (w : Nat) (hw : w < a.size), j ≤ w ∧
        (∀ (u : Nat) (hu : u < a.size), j ≤ u → u < w → a[u] = b[u]) ∧
        firstDiffBitLt a[w] b[w] 0 = true := by
  unfold lexLtWords
  split
  · rename_i hj
    by_cases heq : a[j] = b[j]
    · simp only [heq, beq_self_eq_true, ite_true, lexLtWords_iff a b hsz (j + 1)]
      constructor
      · rintro ⟨w, hw, hle, hagree, hlt⟩
        refine ⟨w, hw, by omega, fun u hu h1 h2 => ?_, hlt⟩
        by_cases hu' : u = j
        · subst hu'; exact heq
        · exact hagree u hu (by omega) h2
      · rintro ⟨w, hw, hle, hagree, hlt⟩
        have hne : w ≠ j := by
          intro h; subst h
          rcases (firstDiffBitLt_iff a[w] b[w] 0).mp hlt with ⟨k, _, _, _, hx, hy⟩
          have : a[w].toBitVec.getLsbD k = b[w].toBitVec.getLsbD k := by rw [heq]
          rw [hx, hy] at this; cases this
        exact ⟨w, hw, by omega, fun u hu h1 h2 => hagree u hu (by omega) h2, hlt⟩
    · have hbeq : (a[j] == b[j]) = false := by simp [heq]
      simp only [hbeq, Bool.false_eq_true, ite_false]
      constructor
      · intro hlt
        exact ⟨j, hj, Nat.le_refl _, fun u _ h1 h2 => by omega, hlt⟩
      · rintro ⟨w, hw, hle, hagree, hlt⟩
        by_cases hweq : w = j
        · subst hweq; exact hlt
        · exact absurd (hagree j hj (Nat.le_refl _) (by omega)) heq
  · rename_i hj
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro w hw; omega
termination_by a.size - j

/-- Word-level strict lectic order (bit `0` most significant). -/
def lexLt (a b : PackedBitSet) : Bool :=
  if a.universeBits != b.universeBits then a.universeBits < b.universeBits
  else if hsz : a.words.size = b.words.size then lexLtWords a.words b.words hsz 0
  else false

private def findFirstDiffBitGo (a b : PackedBitSet) (i : Nat) : Option Nat :=
  if _h : i < a.universeBits then
    if a.get i != b.get i then some i
    else findFirstDiffBitGo a b (i + 1)
  else none
termination_by a.universeBits - i

private theorem findFirstDiffBitGo_spec {a b : PackedBitSet} (i : Nat) :
    match findFirstDiffBitGo a b i with
    | some k => i ≤ k ∧ k < a.universeBits ∧ a.get k ≠ b.get k ∧
                (∀ j, i ≤ j → j < k → a.get j = b.get j)
    | none => ∀ j, i ≤ j → j < a.universeBits → a.get j = b.get j := by
  by_cases hi : i < a.universeBits
  · by_cases hne : a.get i = b.get i
    · have hstep : findFirstDiffBitGo a b i = findFirstDiffBitGo a b (i + 1) := by
        rw [findFirstDiffBitGo]; simp [hi, hne]
      rw [hstep]
      have ih := findFirstDiffBitGo_spec (a := a) (b := b) (i + 1)
      cases hres : findFirstDiffBitGo a b (i + 1) with
      | some k =>
        rw [hres] at ih
        rcases ih with ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, h2, h3, fun j hj1 hj2 => ?_⟩
        by_cases hj : j = i
        · subst hj; exact hne
        · exact h4 j (by omega) hj2
      | none =>
        rw [hres] at ih
        intro j hj1 hj2
        by_cases hj : j = i
        · subst hj; exact hne
        · exact ih j (by omega) hj2
    · have hstep : findFirstDiffBitGo a b i = some i := by
        rw [findFirstDiffBitGo]; simp [hi, hne]
      rw [hstep]
      exact ⟨Nat.le_refl _, hi, hne, fun j h1 h2 => by omega⟩
  · have hstep : findFirstDiffBitGo a b i = none := by
      rw [findFirstDiffBitGo]; simp [hi]
    rw [hstep]
    intro j h1 h2; omega
termination_by a.universeBits - i

private theorem exists_first_diff_bit {a b : PackedBitSet} (hu : a.universeBits = b.universeBits)
    (hne : a ≠ b) :
    ∃ i, i < a.universeBits ∧ a.get i ≠ b.get i ∧ (∀ j < i, a.get j = b.get j) := by
  have hspec := findFirstDiffBitGo_spec (a := a) (b := b) 0
  cases hres : findFirstDiffBitGo a b 0 with
  | some k =>
    rw [hres] at hspec
    exact ⟨k, hspec.2.1, hspec.2.2.1, fun j hj => hspec.2.2.2 j (Nat.zero_le _) hj⟩
  | none =>
    rw [hres] at hspec
    exfalso
    apply hne
    apply ext_of_get hu
    intro j
    by_cases hj : j < a.universeBits
    · exact hspec j (Nat.zero_le _) hj
    · rw [a.get_eq_false_of_ge j (by omega), b.get_eq_false_of_ge j (by omega)]

theorem lexLt_iff_bitLexRank_lt {a b : PackedBitSet} (hu : a.universeBits = b.universeBits) :
    a.lexLt b = true ↔ a.bitLexRank < b.bitLexRank := by
  have hsz : a.words.size = b.words.size := by rw [a.words_size, b.words_size, hu]
  have hne : (a.universeBits != b.universeBits) = false := by simp [hu]
  unfold lexLt
  simp only [hne, Bool.false_eq_true, ite_false, hsz, dite_true]
  rw [lexLtWords_iff a.words b.words hsz 0]
  constructor
  · rintro ⟨w, hw, _, hagree, hdiff⟩
    rcases (firstDiffBitLt_iff a.words[w] b.words[w] 0).mp hdiff with ⟨k, _, hk, hbitAgree, hx, hy⟩
    let i := w * 64 + k
    have hdiv : i / 64 = w := by dsimp [i]; omega
    have hmod : i % 64 = k := by dsimp [i]; omega
    have hwb : w < b.words.size := by omega
    have haFalse : a.get i = false := by
      rw [get_eq_getLsbD]; simp only [hdiv, hmod, hw, dite_true]; exact hx
    have hbTrue : b.get i = true := by
      rw [get_eq_getLsbD]; simp only [hdiv, hmod, hwb, dite_true]; exact hy
    have hi : i < b.universeBits := b.lt_universeBits_of_get_true i hbTrue
    have hpref : a.agreesBelow b i = true := by
      apply (agreesBelow_iff_get a b i).mpr
      refine ⟨hu, fun j hj => ?_⟩
      rw [get_eq_getLsbD, get_eq_getLsbD]
      have hjw : j / 64 ≤ w := by omega
      have hja : j / 64 < a.words.size := by omega
      have hjb : j / 64 < b.words.size := by omega
      simp only [hja, hjb, dite_true]
      by_cases hlt : j / 64 < w
      · rw [hagree (j / 64) hja (Nat.zero_le _) hlt]
      · have heqw : j / 64 = w := by omega
        have hjm : j % 64 < k := by omega
        simp only [heqw]
        exact hbitAgree (j % 64) (Nat.zero_le _) hjm
    exact bitLexRank_lt_of_agreesBelow hu (hu ▸ hi) hpref haFalse hbTrue
  · intro hrank
    have hneSet : a ≠ b := fun heq => by subst heq; exact Nat.lt_irrefl _ hrank
    rcases exists_first_diff_bit hu hneSet with ⟨i, hi, hiNe, hiMin⟩
    have hlt_b : b.get i = true := by
      cases ha : a.get i <;> cases hb : b.get i
      · exact absurd (ha.trans hb.symm) hiNe
      · rfl
      · exfalso
        have hpref : b.agreesBelow a i = true :=
          (agreesBelow_iff_get b a i).mpr ⟨hu.symm, fun j hj => (hiMin j hj).symm⟩
        have := bitLexRank_lt_of_agreesBelow hu.symm (hu ▸ hi) hpref hb ha
        omega
      · exact absurd (ha.trans hb.symm) hiNe
    have haFalse : a.get i = false := by
      cases ha : a.get i
      · rfl
      · exact absurd (ha.trans hlt_b.symm) hiNe
    let w := i / 64
    let k := i % 64
    have hwb : w < b.words.size := by rw [b.words_size]; unfold wordCount; omega
    have hwa : w < a.words.size := by omega
    refine ⟨w, hwa, Nat.zero_le _, ?_, ?_⟩
    · intro u hu' _ hlt
      apply ui64_eq_of_getLsbD
      intro r hr
      let j := u * 64 + r
      have hju : j / 64 = u := by dsimp [j]; omega
      have hjm : j % 64 = r := by dsimp [j]; omega
      have hjLt : j < i := by dsimp [j]; omega
      have hjmEq := hiMin j hjLt
      rw [get_eq_getLsbD, get_eq_getLsbD] at hjmEq
      have hub : u < b.words.size := by omega
      simp only [hju, hjm, hu', hub, dite_true] at hjmEq
      exact hjmEq
    · apply (firstDiffBitLt_iff a.words[w] b.words[w] 0).mpr
      refine ⟨k, Nat.zero_le _, Nat.mod_lt _ (by omega), ?_, ?_, ?_⟩
      · intro r _ hrk
        let j := w * 64 + r
        have hjw : j / 64 = w := by dsimp [j]; omega
        have hjm : j % 64 = r := by dsimp [j]; omega
        have hjLt : j < i := by dsimp [j]; omega
        have hjmEq := hiMin j hjLt
        rw [get_eq_getLsbD, get_eq_getLsbD] at hjmEq
        simp only [hjw, hjm, hwa, hwb, dite_true] at hjmEq
        exact hjmEq
      · rw [get_eq_getLsbD] at haFalse
        have hwa' : i / 64 < a.words.size := hwa
        simp only [hwa', dite_true] at haFalse; exact haFalse
      · rw [get_eq_getLsbD] at hlt_b
        have hwb' : i / 64 < b.words.size := hwb
        simp only [hwb', dite_true] at hlt_b; exact hlt_b

theorem bitLexRank_injective {a b : PackedBitSet} (hu : a.universeBits = b.universeBits)
    (h : a.bitLexRank = b.bitLexRank) : a = b :=
  Classical.byContradiction fun hne => by
    rcases exists_first_diff_bit hu hne with ⟨i, hi, hiNe, hiMin⟩
    cases ha : a.get i <;> cases hb : b.get i
    · exact hiNe (ha.trans hb.symm)
    · have hpref : a.agreesBelow b i = true := (agreesBelow_iff_get a b i).mpr ⟨hu, hiMin⟩
      have := bitLexRank_lt_of_agreesBelow hu hi hpref ha hb
      omega
    · have hpref : b.agreesBelow a i = true :=
        (agreesBelow_iff_get b a i).mpr ⟨hu.symm, fun j hj => (hiMin j hj).symm⟩
      have := bitLexRank_lt_of_agreesBelow hu.symm (hu ▸ hi) hpref hb ha
      omega
    · exact hiNe (ha.trans hb.symm)

theorem lexLt_irrefl (a : PackedBitSet) : a.lexLt a = false := by
  cases h : a.lexLt a
  · rfl
  · have := (lexLt_iff_bitLexRank_lt rfl).mp h
    omega

theorem lexLt_trans {a b c : PackedBitSet} (hab : a.lexLt b = true) (hbc : b.lexLt c = true) :
    a.lexLt c = true := by
  by_cases hu1 : a.universeBits = b.universeBits
  · by_cases hu2 : b.universeBits = c.universeBits
    · have r1 := (lexLt_iff_bitLexRank_lt hu1).mp hab
      have r2 := (lexLt_iff_bitLexRank_lt hu2).mp hbc
      exact (lexLt_iff_bitLexRank_lt (hu1.trans hu2)).mpr (Nat.lt_trans r1 r2)
    · unfold lexLt at hbc ⊢
      have hne2 : (b.universeBits != c.universeBits) = true := by simp [hu2]
      simp only [hne2, ite_true, decide_eq_true_eq] at hbc
      have hlt : a.universeBits < c.universeBits := by omega
      have hne3 : (a.universeBits != c.universeBits) = true := by simp; omega
      simp [hne3, hlt]
  · unfold lexLt at hab ⊢
    have hne1 : (a.universeBits != b.universeBits) = true := by simp [hu1]
    simp only [hne1, ite_true, decide_eq_true_eq] at hab
    have hb_le : b.universeBits ≤ c.universeBits := by
      by_cases hu2 : b.universeBits = c.universeBits
      · omega
      · unfold lexLt at hbc
        have hne2 : (b.universeBits != c.universeBits) = true := by simp [hu2]
        simp only [hne2, ite_true, decide_eq_true_eq] at hbc
        omega
    have hlt : a.universeBits < c.universeBits := by omega
    have hne3 : (a.universeBits != c.universeBits) = true := by simp; omega
    simp [hne3, hlt]

theorem lexLt_antisymm {a b : PackedBitSet} (hab : a.lexLt b = true) : b.lexLt a = false := by
  cases hba : b.lexLt a
  · rfl
  · exact absurd (lexLt_trans hab hba) (by simp [lexLt_irrefl])

theorem lexLt_total {a b : PackedBitSet} (hne : a ≠ b) :
    a.lexLt b = true ∨ b.lexLt a = true := by
  by_cases hu : a.universeBits = b.universeBits
  · have hrNe : a.bitLexRank ≠ b.bitLexRank := fun hr => hne (bitLexRank_injective hu hr)
    rcases Nat.lt_or_gt_of_ne hrNe with h | h
    · exact .inl ((lexLt_iff_bitLexRank_lt hu).mpr h)
    · exact .inr ((lexLt_iff_bitLexRank_lt hu.symm).mpr h)
  · rcases Nat.lt_or_gt_of_ne hu with h | h
    · left; unfold lexLt; simp [show (a.universeBits != b.universeBits) = true by simp [hu], h]
    · right; unfold lexLt; simp [show (b.universeBits != a.universeBits) = true by simp; omega, h]

/-! ### Standard Typeclass Instances -/

instance : BEq PackedBitSet :=
  ⟨fun a b => a.universeBits == b.universeBits && a.words == b.words⟩

instance : LawfulBEq PackedBitSet where
  eq_of_beq {a b} h := by
    have hb : (a.universeBits == b.universeBits && a.words == b.words) = true := h
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hb
    exact ext hb.1 hb.2
  rfl {a} := by
    change (a.universeBits == a.universeBits && a.words == a.words) = true
    simp

instance : DecidableEq PackedBitSet := fun a b =>
  if hu : a.universeBits = b.universeBits then
    if hw : a.words = b.words then isTrue (ext hu hw)
    else isFalse (fun h => hw (by cases h; rfl))
  else isFalse (fun h => hu (by cases h; rfl))

instance : Hashable PackedBitSet :=
  ⟨fun b => b.words.foldl (fun h w => mixHash h w) (hash b.universeBits)⟩

instance : LawfulHashable PackedBitSet where
  hash_eq {a b} h := by
    have := eq_of_beq h
    subst this; rfl

instance : Ord PackedBitSet :=
  ⟨fun a b =>
    if a.lexLt b then .lt
    else if b.lexLt a then .gt
    else .eq⟩

instance : Repr PackedBitSet :=
  ⟨fun b prec => Repr.addAppParen (Std.Format.text s!"PackedBitSet(n={b.universeBits}, pop={b.popCount})") prec⟩

end PackedBitSet

end AspergillusV2.Types.Values
