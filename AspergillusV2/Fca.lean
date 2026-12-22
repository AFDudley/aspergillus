import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Values.BitSet
import AspergillusV2.KernelEnv

/-!
  Pure 64-bit packed-bitset Formal Concept Analysis (`AspergillusV2.Fca`).

  Ported from `lean-temper`'s `LeanTemper.Concept.{Context,Cover,Hyp,Extract}` onto
  pure, total, proof-carrying `AspergillusV2` types:
  - Uses `PackedBitSet` (zero `!`, zero out-of-bounds access, word-level `&&&`/`|||`).
  - Ganter's `NextClosure` (`allConcepts`) terminates cleanly on `2 ^ attrCount - bitLexRank`
    with zero fuel and zero `partial`.
  - Sparse incremental meet-closure (`concepts2Plus`) finds every concept with ≥ 2 objects
    and terminates cleanly on `2 ^ attrCount - seenList.length` via `bitLexRank_injective`.
  - Deterministic antichain `cover` (`mostAttributes → mostObjects → earliestSourceOrder →
    extentLex → intentLex`) with kernel-proved permutation determinism and antichain coverage.
  - Two `loadExts := false`-safe context extractors over `Lean.Environment`:
    1. `buildStructFieldContext` (non-indexed domain `structure` field stems + prefix views).
    2. `buildTheoremPremiseContext` (`And`-split, first-occurrence-bound-var canonicalized,
       `Subsingleton`-instance-erased `Prop` hypotheses with optional carrier projection stripping).

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel,
    zero `!`/`getD`/`headD`/`getLastD`/`getDM`/`panic*`/`outOfBounds`, zero raw primitives
    in any `structure` or `inductive` field, standard axioms only.
-/

namespace AspergillusV2.Fca

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv

/-! ### Section 1: Closed Domain Types (Zero Raw Primitives) -/

/-- A formal context `(G, M, I)` with `objectCount` objects and `attrCount` attributes.
    Row count and every row's attribute-universe size are enforced by construction. -/
structure FormalContext where
  objectCount : FiniteCount
  attrCount   : FiniteCount
  incidence   : Array PackedBitSet
  size_eq     : incidence.size = objectCount.val
  row_univ    : ∀ (g : Nat) (hg : g < incidence.size), incidence[g].universeBits = attrCount.val

/-- A formal concept `(extent, intent)` pairing an object bitset with an attribute bitset. -/
structure FormalConcept where
  extent : PackedBitSet
  intent : PackedBitSet
  deriving Repr, BEq, DecidableEq

/-- Attribute kind in a `StructFieldContext`. -/
inductive FieldAttrKind where
  | exactStem
  | prefixView
  deriving Repr, BEq, DecidableEq, Hashable

/-- One normalized field attribute extracted from a domain `structure`. -/
structure StructFieldAttr where
  kind     : FieldAttrKind
  stem     : NonEmptyText
  typeHash : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Labeled formal context over domain `structure`s and their normalized field attributes. -/
structure StructFieldContext where
  objects       : Array NonEmptyText
  objectModules : Array NonEmptyText
  attrs         : Array StructFieldAttr
  ctx           : FormalContext

/-- One canonicalized `Prop` premise attribute extracted from a declaration's telescope. -/
structure PremiseAttr where
  canonicalKey : NonEmptyText
  arity        : FiniteCount
  keyHash      : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Labeled formal context over theorems/defs and their canonicalized `Prop` hypotheses. -/
structure TheoremPremiseContext where
  objects       : Array NonEmptyText
  objectModules : Array NonEmptyText
  attrs         : Array PremiseAttr
  ctx           : FormalContext

/-! ### Section 2: Galois Derivation, Closure, and Kernel Theorems (`INV-DEDUPE-03`) -/

/-- Incidence relation check `g I a`: whether object `g` possesses attribute `a`. -/
def FormalContext.hasAttr (ctx : FormalContext) (g a : Nat) : Bool :=
  if h : g < ctx.incidence.size then ctx.incidence[g].get a else false

private def intentGo (ctx : FormalContext) (objs : PackedBitSet)
    (g : Nat) (acc : PackedBitSet) : PackedBitSet :=
  if h : g < ctx.incidence.size then
    let acc' := if objs.get g then acc.inter ctx.incidence[g] else acc
    intentGo ctx objs (g + 1) acc'
  else acc
termination_by ctx.incidence.size - g

private theorem intentGo_universeBits (ctx : FormalContext) (objs : PackedBitSet)
    (g : Nat) (acc : PackedBitSet) :
    (intentGo ctx objs g acc).universeBits = acc.universeBits := by
  unfold intentGo
  split
  · rw [intentGo_universeBits]
    split <;> simp
  · rfl
termination_by ctx.incidence.size - g

private theorem get_intentGo (ctx : FormalContext) (objs : PackedBitSet)
    (g : Nat) (acc : PackedBitSet) (hacc : acc.universeBits = ctx.attrCount.val) (a : Nat) :
    (intentGo ctx objs g acc).get a = true ↔
      acc.get a = true ∧
      ∀ g', g ≤ g' → g' < ctx.objectCount.val → objs.get g' = true → ctx.hasAttr g' a = true := by
  unfold intentGo
  split
  · rename_i hg
    have hrow : ctx.incidence[g].universeBits = ctx.attrCount.val := ctx.row_univ g hg
    have hu : acc.universeBits = ctx.incidence[g].universeBits := hacc.trans hrow.symm
    have hacc' : (if objs.get g then acc.inter ctx.incidence[g] else acc).universeBits =
        ctx.attrCount.val := by
      split <;> simp [hacc]
    rw [get_intentGo ctx objs (g + 1) _ hacc' a]
    cases hobj : objs.get g
    · simp only [Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨ha, hrest⟩
        refine ⟨ha, fun g' hle hlt hg' => ?_⟩
        by_cases heq : g' = g
        · subst heq; simp [hobj] at hg'
        · exact hrest g' (by omega) hlt hg'
      · rintro ⟨ha, hall⟩
        exact ⟨ha, fun g' hle hlt hg' => hall g' (by omega) hlt hg'⟩
    · simp only [ite_true, PackedBitSet.get_inter, hu, decide_true, Bool.true_and, Bool.and_eq_true]
      have hhas : ctx.hasAttr g a = ctx.incidence[g].get a := by
        unfold FormalContext.hasAttr; simp [hg]
      constructor
      · rintro ⟨⟨ha, hrowA⟩, hrest⟩
        refine ⟨ha, fun g' hle hlt hg' => ?_⟩
        by_cases heq : g' = g
        · subst heq; rw [hhas]; exact hrowA
        · exact hrest g' (by omega) hlt hg'
      · rintro ⟨ha, hall⟩
        have hgLt : g < ctx.objectCount.val := by rw [← ctx.size_eq]; exact hg
        have hcur := hall g (Nat.le_refl _) hgLt hobj
        rw [hhas] at hcur
        exact ⟨⟨ha, hcur⟩, fun g' hle hlt hg' => hall g' (by omega) hlt hg'⟩
  · rename_i hg
    have hsz : ctx.incidence.size = ctx.objectCount.val := ctx.size_eq
    constructor
    · intro ha; exact ⟨ha, fun g' hle hlt _ => by omega⟩
    · rintro ⟨ha, _⟩; exact ha
termination_by ctx.incidence.size - g

/-- Galois derivation `A′`: the set of attributes shared by every object in `objs`. -/
def FormalContext.intent (ctx : FormalContext) (objs : PackedBitSet) : PackedBitSet :=
  intentGo ctx objs 0 (PackedBitSet.full ctx.attrCount.val)

@[simp] theorem FormalContext.intent_universeBits (ctx : FormalContext) (objs : PackedBitSet) :
    (ctx.intent objs).universeBits = ctx.attrCount.val := by
  unfold FormalContext.intent
  rw [intentGo_universeBits]
  simp

theorem FormalContext.get_intent (ctx : FormalContext) (objs : PackedBitSet) (a : Nat) :
    (ctx.intent objs).get a = true ↔
      a < ctx.attrCount.val ∧
      ∀ g, g < ctx.objectCount.val → objs.get g = true → ctx.hasAttr g a = true := by
  unfold FormalContext.intent
  rw [get_intentGo ctx objs 0 (PackedBitSet.full ctx.attrCount.val) (by simp) a]
  simp only [PackedBitSet.get_full, decide_eq_true_eq, Nat.zero_le, true_implies]

private def extentGo (ctx : FormalContext) (attrs : PackedBitSet)
    (g : Nat) (acc : PackedBitSet) : PackedBitSet :=
  if h : g < ctx.incidence.size then
    let acc' := if attrs.isSubset ctx.incidence[g] then acc.insert g else acc
    extentGo ctx attrs (g + 1) acc'
  else acc
termination_by ctx.incidence.size - g

private theorem extentGo_universeBits (ctx : FormalContext) (attrs : PackedBitSet)
    (g : Nat) (acc : PackedBitSet) :
    (extentGo ctx attrs g acc).universeBits = acc.universeBits := by
  unfold extentGo
  split
  · rw [extentGo_universeBits]
    split <;> simp
  · rfl
termination_by ctx.incidence.size - g

private theorem get_extentGo_spec (ctx : FormalContext) (attrs : PackedBitSet)
    (hattrs : attrs.universeBits = ctx.attrCount.val)
    (g : Nat) (acc : PackedBitSet) (hacc : acc.universeBits = ctx.objectCount.val) (x : Nat) :
    (extentGo ctx attrs g acc).get x = true ↔
      acc.get x = true ∨ (g ≤ x ∧ x < ctx.objectCount.val ∧ ∀ a, attrs.get a = true → ctx.hasAttr x a = true) := by
  unfold extentGo
  split
  · rename_i hg
    have hgLt : g < ctx.objectCount.val := by rw [← ctx.size_eq]; exact hg
    have hrow : ctx.incidence[g].universeBits = ctx.attrCount.val := ctx.row_univ g hg
    have hu : attrs.universeBits = ctx.incidence[g].universeBits := hattrs.trans hrow.symm
    have hacc' : (if attrs.isSubset ctx.incidence[g] then acc.insert g else acc).universeBits =
        ctx.objectCount.val := by
      split <;> simp [hacc]
    rw [get_extentGo_spec ctx attrs hattrs (g + 1) _ hacc' x]
    have hsub := PackedBitSet.isSubset_iff_get attrs ctx.incidence[g]
    have hhas : ∀ a, ctx.hasAttr g a = ctx.incidence[g].get a := fun a => by
      unfold FormalContext.hasAttr; simp [hg]
    cases hs : attrs.isSubset ctx.incidence[g]
    · simp only [Bool.false_eq_true, ite_false]
      constructor
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact .inl h
        · exact .inr ⟨by omega, h2, h3⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact .inl h
        · by_cases heq : x = g
          · subst heq
            have hall : attrs.isSubset ctx.incidence[x] = true :=
              hsub.mpr ⟨hu, fun a ha => by rw [← hhas a]; exact h3 a ha⟩
            simp [hs] at hall
          · exact .inr ⟨by omega, h2, h3⟩
    · simp only [ite_true, PackedBitSet.get_insert, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, hacc, hgLt, and_true]
      have hcur : ∀ a, attrs.get a = true → ctx.hasAttr g a = true := fun a ha => by
        rw [hhas a]; exact (hsub.mp hs).2 a ha
      constructor
      · rintro ((h | heq) | ⟨h1, h2, h3⟩)
        · exact .inl h
        · subst heq; exact .inr ⟨Nat.le_refl _, hgLt, hcur⟩
        · exact .inr ⟨by omega, h2, h3⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact .inl (.inl h)
        · by_cases heq : x = g
          · exact .inl (.inr heq)
          · exact .inr ⟨by omega, h2, h3⟩
  · rename_i hg
    have hsz : ctx.incidence.size = ctx.objectCount.val := ctx.size_eq
    constructor
    · intro h; exact .inl h
    · rintro (h | ⟨h1, h2, _⟩)
      · exact h
      · omega
termination_by ctx.incidence.size - g

/-- Galois derivation `B′`: the set of objects possessing every attribute in `attrs`. -/
def FormalContext.extent (ctx : FormalContext) (attrs : PackedBitSet) : PackedBitSet :=
  extentGo ctx attrs 0 (PackedBitSet.empty ctx.objectCount.val)

@[simp] theorem FormalContext.extent_universeBits (ctx : FormalContext) (attrs : PackedBitSet) :
    (ctx.extent attrs).universeBits = ctx.objectCount.val := by
  unfold FormalContext.extent
  rw [extentGo_universeBits]
  simp

theorem FormalContext.get_extent (ctx : FormalContext) (attrs : PackedBitSet)
    (hattrs : attrs.universeBits = ctx.attrCount.val) (g : Nat) :
    (ctx.extent attrs).get g = true ↔
      g < ctx.objectCount.val ∧ ∀ a, attrs.get a = true → ctx.hasAttr g a = true := by
  unfold FormalContext.extent
  rw [get_extentGo_spec ctx attrs hattrs 0 (PackedBitSet.empty ctx.objectCount.val) (by simp) g]
  simp only [PackedBitSet.get_empty, Bool.false_eq_true, false_or, Nat.zero_le, true_and]

/-- Galois closure operator `B″ = (B′)′` on attribute bitsets. -/
def FormalContext.closure (ctx : FormalContext) (attrs : PackedBitSet) : PackedBitSet :=
  ctx.intent (ctx.extent attrs)

@[simp] theorem FormalContext.closure_universeBits (ctx : FormalContext) (attrs : PackedBitSet) :
    (ctx.closure attrs).universeBits = ctx.attrCount.val := by
  simp [FormalContext.closure]

/-- Fundamental Galois connection adjunction: `A ⊆ B′ ↔ B ⊆ A′`.
    Enforces: INV-DEDUPE-03 -/
theorem galois_connection (ctx : FormalContext) (objs attrs : PackedBitSet)
    (hobjs : objs.universeBits = ctx.objectCount.val)
    (hattrs : attrs.universeBits = ctx.attrCount.val) :
    objs.isSubset (ctx.extent attrs) = true ↔ attrs.isSubset (ctx.intent objs) = true := by
  rw [PackedBitSet.isSubset_iff_get objs (ctx.extent attrs),
      PackedBitSet.isSubset_iff_get attrs (ctx.intent objs)]
  simp only [hobjs, hattrs, FormalContext.extent_universeBits, FormalContext.intent_universeBits,
    true_and]
  constructor
  · intro h a ha
    refine (ctx.get_intent objs a).mpr ⟨hattrs ▸ attrs.lt_universeBits_of_get_true a ha, ?_⟩
    intro g _ hg
    exact ((ctx.get_extent attrs hattrs g).mp (h g hg)).2 a ha
  · intro h g hg
    refine (ctx.get_extent attrs hattrs g).mpr ⟨hobjs ▸ objs.lt_universeBits_of_get_true g hg, ?_⟩
    intro a ha
    exact ((ctx.get_intent objs a).mp (h a ha)).2 g (hobjs ▸ objs.lt_universeBits_of_get_true g hg) hg

/-- Derivation `intent` is antitone with respect to subset inclusion.
    Enforces: INV-DEDUPE-03 -/
theorem intent_antitone (ctx : FormalContext) {a₁ a₂ : PackedBitSet}
    (hsub : a₁.isSubset a₂ = true) :
    (ctx.intent a₂).isSubset (ctx.intent a₁) = true := by
  rw [PackedBitSet.isSubset_iff_get]
  refine ⟨by simp, fun attr ha => ?_⟩
  rcases (ctx.get_intent a₂ attr).mp ha with ⟨halt, hall⟩
  exact (ctx.get_intent a₁ attr).mpr ⟨halt, fun g hg hga₁ =>
    hall g hg (((PackedBitSet.isSubset_iff_get a₁ a₂).mp hsub).2 g hga₁)⟩

/-- Derivation `extent` is antitone with respect to subset inclusion.
    Enforces: INV-DEDUPE-03 -/
theorem extent_antitone (ctx : FormalContext) {b₁ b₂ : PackedBitSet}
    (hu₁ : b₁.universeBits = ctx.attrCount.val) (hu₂ : b₂.universeBits = ctx.attrCount.val)
    (hsub : b₁.isSubset b₂ = true) :
    (ctx.extent b₂).isSubset (ctx.extent b₁) = true := by
  rw [PackedBitSet.isSubset_iff_get]
  refine ⟨by simp, fun g hg => ?_⟩
  rcases (ctx.get_extent b₂ hu₂ g).mp hg with ⟨hglt, hall⟩
  exact (ctx.get_extent b₁ hu₁ g).mpr ⟨hglt, fun a ha =>
    hall a (((PackedBitSet.isSubset_iff_get b₁ b₂).mp hsub).2 a ha)⟩

/-- Extensivity of closure: `B ⊆ B″`. -/
theorem subset_closure (ctx : FormalContext) (attrs : PackedBitSet)
    (hattrs : attrs.universeBits = ctx.attrCount.val) :
    attrs.isSubset (ctx.closure attrs) = true :=
  (galois_connection ctx (ctx.extent attrs) attrs (ctx.extent_universeBits attrs) hattrs).mp
    (PackedBitSet.isSubset_refl _)

/-- Closure triple-derivation identity on extents: `extent (intent (extent B)) = extent B`.
    Enforces: INV-DEDUPE-03 -/
theorem extent_closure_eq (ctx : FormalContext) (attrs : PackedBitSet)
    (hattrs : attrs.universeBits = ctx.attrCount.val) :
    ctx.extent (ctx.intent (ctx.extent attrs)) = ctx.extent attrs := by
  apply PackedBitSet.isSubset_antisymm
  · exact extent_antitone ctx hattrs (ctx.closure_universeBits attrs) (subset_closure ctx attrs hattrs)
  · exact (galois_connection ctx (ctx.extent attrs) (ctx.intent (ctx.extent attrs))
      (ctx.extent_universeBits attrs) (ctx.intent_universeBits _)).mpr (PackedBitSet.isSubset_refl _)

/-- Closure triple-derivation identity on intents: `intent (extent (intent A)) = intent A`. -/
theorem intent_closure_eq (ctx : FormalContext) (objs : PackedBitSet)
    (hobjs : objs.universeBits = ctx.objectCount.val) :
    ctx.intent (ctx.extent (ctx.intent objs)) = ctx.intent objs := by
  apply PackedBitSet.isSubset_antisymm
  · apply intent_antitone ctx
    exact (galois_connection ctx objs (ctx.intent objs) hobjs (ctx.intent_universeBits objs)).mpr
      (PackedBitSet.isSubset_refl _)
  · exact subset_closure ctx (ctx.intent objs) (ctx.intent_universeBits objs)

/-- Closure idempotence: `closure (closure B) = closure B`.
    Enforces: INV-DEDUPE-03 -/
theorem closure_idempotent (ctx : FormalContext) (attrs : PackedBitSet)
    (hattrs : attrs.universeBits = ctx.attrCount.val) :
    ctx.closure (ctx.closure attrs) = ctx.closure attrs := by
  unfold FormalContext.closure
  rw [extent_closure_eq ctx attrs hattrs]

/-! ### Section 3: Ganter's `NextClosure` and Sparse `concepts2Plus` -/

/-- Ganter's `A ⊕ i`: closure of `(A ∩ {0 .. i - 1}) ∪ {i}`. -/
def FormalContext.oplus (ctx : FormalContext) (a : PackedBitSet) (i : Nat) : PackedBitSet :=
  ctx.closure ((a.clearAbove i).insert i)

private theorem bit_in_oplus (ctx : FormalContext) (a : PackedBitSet) (i : Nat)
    (ha : a.universeBits = ctx.attrCount.val) (hi : i < ctx.attrCount.val) :
    (ctx.oplus a i).get i = true := by
  let base := (a.clearAbove i).insert i
  have hbase_u : base.universeBits = ctx.attrCount.val := by simp [base, ha]
  have hbase_i : base.get i = true := by simp [base, ha, hi]
  have hsub := subset_closure ctx base hbase_u
  exact ((PackedBitSet.isSubset_iff_get base (ctx.closure base)).mp hsub).2 i hbase_i

private def nextClosureGo (ctx : FormalContext) (a : PackedBitSet)
    (ha : a.universeBits = ctx.attrCount.val) (k : Nat) :
    Option { b : PackedBitSet // b.universeBits = ctx.attrCount.val ∧ a.bitLexRank < b.bitLexRank } :=
  if hk : k < ctx.attrCount.val then
    let i := ctx.attrCount.val - 1 - k
    have hi : i < ctx.attrCount.val := by dsimp [i]; omega
    if hget : a.get i = false then
      let b := ctx.oplus a i
      have hb_u : b.universeBits = ctx.attrCount.val := ctx.closure_universeBits _
      if hagree : a.agreesBelow b i = true then
        have hbi : b.get i = true := bit_in_oplus ctx a i ha hi
        have hlt : a.bitLexRank < b.bitLexRank :=
          PackedBitSet.bitLexRank_lt_of_agreesBelow (ha.trans hb_u.symm) (ha.symm ▸ hi) hagree hget hbi
        some ⟨b, hb_u, hlt⟩
      else nextClosureGo ctx a ha (k + 1)
    else nextClosureGo ctx a ha (k + 1)
  else none
termination_by ctx.attrCount.val - k

/-- One step of Ganter's `NextClosure`, returning the lectic successor concept intent together
    with its proof of strictly larger `bitLexRank` (or `none` at the top concept). -/
def FormalContext.nextClosure (ctx : FormalContext) (a : PackedBitSet)
    (ha : a.universeBits = ctx.attrCount.val) :
    Option { b : PackedBitSet // b.universeBits = ctx.attrCount.val ∧ a.bitLexRank < b.bitLexRank } :=
  nextClosureGo ctx a ha 0

private def allConceptsGo (ctx : FormalContext) (cur : PackedBitSet)
    (hcur : cur.universeBits = ctx.attrCount.val) (acc : List FormalConcept) : List FormalConcept :=
  let concept : FormalConcept := { extent := ctx.extent cur, intent := cur }
  let acc' := concept :: acc
  match ctx.nextClosure cur hcur with
  | some ⟨next, hnext, _hlt⟩ =>
    allConceptsGo ctx next hnext acc'
  | none => acc'.reverse
termination_by 2 ^ ctx.attrCount.val - cur.bitLexRank
decreasing_by
  have hb : next.bitLexRank < 2 ^ ctx.attrCount.val := by
    rw [← hnext]; exact next.bitLexRank_lt
  omega

/-- Enumerate every formal concept of `ctx` in Ganter's lectic order. Terminates cleanly on
    `2 ^ ctx.attrCount.val - cur.bitLexRank` (zero fuel, zero `partial`). -/
def allConcepts (ctx : FormalContext) : List FormalConcept :=
  let start := ctx.closure (PackedBitSet.empty ctx.attrCount.val)
  allConceptsGo ctx start (ctx.closure_universeBits _) []

private theorem nodup_map_of_injOn {α β : Type} (f : α → β) :
    ∀ (xs : List α), xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    have ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_injOn f xs hnd' fun a ha b hb h =>
      hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) h⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    have := hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self heq
    exact hx (this ▸ hy)

private theorem bitLexRank_list_length_le (n : Nat) :
    ∀ (xs : List PackedBitSet), xs.Nodup → (∀ b ∈ xs, b.universeBits = n) → xs.length ≤ 2 ^ n := by
  intro xs hnd hu
  have hranks : (xs.map PackedBitSet.bitLexRank).Nodup :=
    nodup_map_of_injOn PackedBitSet.bitLexRank xs hnd fun a ha b hb heq =>
      PackedBitSet.bitLexRank_injective ((hu a ha).trans (hu b hb).symm) heq
  have hsub : ∀ r ∈ xs.map PackedBitSet.bitLexRank, r ∈ List.range (2 ^ n) := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨b, hb, rfl⟩
    rw [List.mem_range, ← hu b hb]
    exact b.bitLexRank_lt
  have hle := nodup_subset_length_le (xs.map PackedBitSet.bitLexRank) (List.range (2 ^ n)) hranks hsub
  simp only [List.length_map, List.length_range] at hle
  exact hle

/-- Sparse meet-closure state carrying `seenList` invariants for fuel-free termination. -/
private structure MeetState (n : FiniteCount) where
  seen     : Std.HashSet PackedBitSet
  seenList : List PackedBitSet
  frontier : List PackedBitSet
  nodup    : seenList.Nodup
  univEq   : ∀ b ∈ seenList, b.universeBits = n.val
  frontSub : ∀ b ∈ frontier, b ∈ seenList
  synced   : ∀ b ∈ seenList, b ∈ seen

private def MeetState.insertIfNew {n : FiniteCount} (st : MeetState n) (b : PackedBitSet)
    (hb : b.universeBits = n.val) : MeetState n :=
  if h : b ∈ st.seen then st
  else
    have hnot : b ∉ st.seenList := fun hm => h (st.synced b hm)
    { seen     := st.seen.insert b
      seenList := b :: st.seenList
      frontier := b :: st.frontier
      nodup    := List.nodup_cons.mpr ⟨hnot, st.nodup⟩
      univEq   := fun x hx =>
        match List.mem_cons.mp hx with
        | .inl heq => heq ▸ hb
        | .inr htl => st.univEq x htl
      frontSub := fun x hx =>
        match List.mem_cons.mp hx with
        | .inl heq => heq ▸ List.mem_cons_self
        | .inr htl => List.mem_cons_of_mem _ (st.frontSub x htl)
      synced   := fun x hx =>
        match List.mem_cons.mp hx with
        | .inl heq => Std.HashSet.mem_insert.mpr (.inl (by rw [heq]; exact beq_self_eq_true b))
        | .inr htl => Std.HashSet.mem_insert.mpr (.inr (st.synced x htl)) }

private def seedObjectsGo (ctx : FormalContext) (g : Nat) (st : MeetState ctx.attrCount) :
    MeetState ctx.attrCount :=
  if h : g < ctx.incidence.size then
    seedObjectsGo ctx (g + 1) (st.insertIfNew ctx.incidence[g] (ctx.row_univ g h))
  else st
termination_by ctx.incidence.size - g

private def meetWithObjectsGo (ctx : FormalContext) (b1 : PackedBitSet)
    (hb1 : b1.universeBits = ctx.attrCount.val) (g : Nat) (st : MeetState ctx.attrCount) :
    MeetState ctx.attrCount :=
  if h : g < ctx.incidence.size then
    let inter := b1.inter ctx.incidence[g]
    have hi : inter.universeBits = ctx.attrCount.val := by simp [inter, hb1]
    meetWithObjectsGo ctx b1 hb1 (g + 1) (st.insertIfNew inter hi)
  else st
termination_by ctx.incidence.size - g

private def expandFrontierGo (ctx : FormalContext) (frontier : List PackedBitSet)
    (hf : ∀ b ∈ frontier, b.universeBits = ctx.attrCount.val)
    (st : MeetState ctx.attrCount) : MeetState ctx.attrCount :=
  match frontier with
  | [] => st
  | b1 :: rest =>
    have hb1 : b1.universeBits = ctx.attrCount.val := hf b1 List.mem_cons_self
    have hf' : ∀ b ∈ rest, b.universeBits = ctx.attrCount.val := fun b hb =>
      hf b (List.mem_cons_of_mem _ hb)
    expandFrontierGo ctx rest hf' (meetWithObjectsGo ctx b1 hb1 0 st)

private def concepts2PlusGo (ctx : FormalContext) (st : MeetState ctx.attrCount) :
    List PackedBitSet :=
  let hf : ∀ b ∈ st.frontier, b.universeBits = ctx.attrCount.val :=
    fun b hb => st.univEq b (st.frontSub b hb)
  let cleared : MeetState ctx.attrCount :=
    { st with frontier := [], frontSub := fun _ h => nomatch h }
  let next := expandFrontierGo ctx st.frontier hf cleared
  if _hgt : st.seenList.length < next.seenList.length then
    have _hle : next.seenList.length ≤ 2 ^ ctx.attrCount.val :=
      bitLexRank_list_length_le ctx.attrCount.val next.seenList next.nodup next.univEq
    concepts2PlusGo ctx next
  else next.seenList
termination_by 2 ^ ctx.attrCount.val - st.seenList.length
decreasing_by
  change 2 ^ ctx.attrCount.val - next.seenList.length < 2 ^ ctx.attrCount.val - st.seenList.length
  omega

/-- Fast sparse enumeration of all formal concepts with at least two objects (Bordat /
    incremental meet-closure). Terminates cleanly on `2 ^ attrCount - seenList.length`
    with zero fuel and zero `partial`. Output is sorted canonically by `extent.lexLt`. -/
def concepts2Plus (ctx : FormalContext) : List FormalConcept :=
  let emptyState : MeetState ctx.attrCount :=
    { seen := {}, seenList := [], frontier := [],
      nodup := List.nodup_nil,
      univEq := (fun _ h => nomatch h),
      frontSub := (fun _ h => nomatch h),
      synced := (fun _ h => nomatch h) }
  let seeded := seedObjectsGo ctx 0 emptyState
  let allIntents := concepts2PlusGo ctx seeded
  let concepts := allIntents.filterMap fun intent =>
    let ext := ctx.extent intent
    if ext.popCount ≥ 2 then some { extent := ext, intent := intent } else none
  concepts.mergeSort fun a b =>
    if a.extent == b.extent then true else a.extent.lexLt b.extent

/-! ### Section 4: Deterministic Antichain Cover (`INV-DEDUPE-03`) -/

private def firstSetBitGo (b : PackedBitSet) (i : Nat) : Nat :=
  if _h : i < b.universeBits then
    if b.get i then i else firstSetBitGo b (i + 1)
  else b.universeBits
termination_by b.universeBits - i

/-- Lowest object index in `c`'s extent (earliest in source order), or `extent.universeBits`
    if the extent is empty. -/
def FormalConcept.sourceOrder (c : FormalConcept) : Nat :=
  firstSetBitGo c.extent 0

/-- Combine two comparisons lexicographically. -/
private def lexOrd (o1 o2 : Ordering) : Ordering :=
  match o1 with
  | .eq => o2
  | other => other

/-- Strict total comparison on formal concepts:
    universe sizes → `mostAttributes` → `mostObjects` → `earliestSourceOrder` → `extentLex` → `intentLex`. -/
def compareConcept (a b : FormalConcept) : Ordering :=
  lexOrd (compare a.extent.universeBits b.extent.universeBits) <|
  lexOrd (compare a.intent.universeBits b.intent.universeBits) <|
  lexOrd (compare b.intent.popCount a.intent.popCount) <|
  lexOrd (compare b.extent.popCount a.extent.popCount) <|
  lexOrd (compare a.sourceOrder b.sourceOrder) <|
  lexOrd (compare a.extent b.extent) <|
  compare a.intent b.intent

/-- Total order predicate `a ≤ b` induced by `compareConcept`. -/
def conceptLe (a b : FormalConcept) : Bool :=
  (compareConcept a b).isLE

private theorem pbs_cmp_spec (a b : PackedBitSet) :
    (compare a b = .lt → a.lexLt b = true) ∧
    (compare a b = .gt → b.lexLt a = true) ∧
    (compare a b = .eq → a = b) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · change (if a.lexLt b then Ordering.lt else if b.lexLt a then Ordering.gt else Ordering.eq) = .lt at h
    by_cases hab : a.lexLt b = true
    · exact hab
    · simp [hab] at h; split at h <;> cases h
  · change (if a.lexLt b then Ordering.lt else if b.lexLt a then Ordering.gt else Ordering.eq) = .gt at h
    by_cases hab : a.lexLt b = true
    · simp [hab] at h
    · by_cases hba : b.lexLt a = true
      · exact hba
      · simp [hab, hba] at h
  · change (if a.lexLt b then Ordering.lt else if b.lexLt a then Ordering.gt else Ordering.eq) = .eq at h
    by_cases hab : a.lexLt b = true
    · simp [hab] at h
    · by_cases hba : b.lexLt a = true
      · simp [hab, hba] at h
      · exact Classical.byContradiction fun hne =>
          match PackedBitSet.lexLt_total hne with
          | .inl hl => hab hl
          | .inr hr => hba hr

private theorem pbs_cmp_eq_iff (a b : PackedBitSet) : compare a b = .eq ↔ a = b :=
  ⟨(pbs_cmp_spec a b).2.2, fun h => by
    subst h
    change (if a.lexLt a then Ordering.lt else if a.lexLt a then Ordering.gt else Ordering.eq) = .eq
    simp [PackedBitSet.lexLt_irrefl]⟩

private theorem pbs_cmp_swap (a b : PackedBitSet) : (compare a b).swap = compare b a := by
  change (if a.lexLt b then Ordering.lt else if b.lexLt a then Ordering.gt else Ordering.eq).swap =
         (if b.lexLt a then Ordering.lt else if a.lexLt b then Ordering.gt else Ordering.eq)
  by_cases h1 : a.lexLt b = true
  · simp [h1, PackedBitSet.lexLt_antisymm h1]
  · by_cases h2 : b.lexLt a = true
    · simp [h1, h2]
    · simp [h1, h2]

private theorem pbs_cmp_trans (a b c : PackedBitSet)
    (h1 : compare a b = .lt) (h2 : compare b c = .lt) : compare a c = .lt := by
  have hl := PackedBitSet.lexLt_trans ((pbs_cmp_spec a b).1 h1) ((pbs_cmp_spec b c).1 h2)
  change (if a.lexLt c then Ordering.lt else if c.lexLt a then Ordering.gt else Ordering.eq) = .lt
  simp [hl]

private theorem nat_cmp_eq_iff (a b : Nat) : compare a b = .eq ↔ a = b := by
  change compareOfLessAndEq a b = .eq ↔ a = b
  unfold compareOfLessAndEq
  by_cases h1 : a < b
  · simp [h1]; omega
  · by_cases h2 : a = b
    · simp [h2]
    · simp [h1, h2]

private theorem nat_cmp_swap (a b : Nat) : (compare a b).swap = compare b a := by
  change (compareOfLessAndEq a b).swap = compareOfLessAndEq b a
  unfold compareOfLessAndEq
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    have h3 : ¬ b = a := by omega
    simp [h1, h2, h3]
  · by_cases h2 : a = b
    · subst h2; simp
    · have h3 : b < a := by omega
      simp [h2, h3]; omega

private theorem nat_cmp_trans (a b c : Nat)
    (h1 : compare a b = .lt) (h2 : compare b c = .lt) : compare a c = .lt := by
  change compareOfLessAndEq a b = .lt at h1
  change compareOfLessAndEq b c = .lt at h2
  change compareOfLessAndEq a c = .lt
  unfold compareOfLessAndEq at h1 h2 ⊢
  have hab : a < b := by
    by_cases h : a < b
    · exact h
    · simp [h] at h1; split at h1 <;> cases h1
  have hbc : b < c := by
    by_cases h : b < c
    · exact h
    · simp [h] at h2; split at h2 <;> cases h2
  simp [show a < c by omega]

private theorem compareConcept_swap (a b : FormalConcept) :
    (compareConcept a b).swap = compareConcept b a := by
  have hlex : ∀ o1 o2 : Ordering, (lexOrd o1 o2).swap = lexOrd o1.swap o2.swap := by
    intro o1 o2; cases o1 <;> cases o2 <;> rfl
  unfold compareConcept
  simp only [hlex, nat_cmp_swap, pbs_cmp_swap]

private theorem compareConcept_eq_iff (a b : FormalConcept) :
    compareConcept a b = .eq ↔ a = b := by
  have hlex : ∀ o1 o2 : Ordering, lexOrd o1 o2 = .eq ↔ o1 = .eq ∧ o2 = .eq := by
    intro o1 o2; cases o1 <;> cases o2 <;> simp [lexOrd]
  unfold compareConcept
  simp only [hlex, nat_cmp_eq_iff, pbs_cmp_eq_iff]
  constructor
  · rintro ⟨_, _, _, _, _, he, hi⟩
    cases a; cases b; simp_all
  · intro h; subst h; simp

private theorem compareConcept_trans_lt (a b c : FormalConcept)
    (hab : compareConcept a b = .lt) (hbc : compareConcept b c = .lt) :
    compareConcept a c = .lt := by
  have hstep : ∀ {α : Type} {f : α → α → Ordering} {g : α → α → Ordering}
      (heq : ∀ x y, f x y = .eq → ∀ z, (f y z = f x z) ∧ (f z y = f z x))
      (htr : ∀ x y z, f x y = .lt → f y z = .lt → f x z = .lt)
      (hgt : ∀ x y z, g x y = .lt → g y z = .lt → g x z = .lt),
      ∀ x y z, lexOrd (f x y) (g x y) = .lt → lexOrd (f y z) (g y z) = .lt →
        lexOrd (f x z) (g x z) = .lt := by
    intro α f g heq htr hgt x y z h1 h2
    cases hxy : f x y <;> cases hyz : f y z
    · simp [lexOrd, htr x y z hxy hyz]
    · simp [lexOrd, (heq y z hyz x).2 ▸ hxy]
    · simp [lexOrd, hyz] at h2
    · simp [lexOrd, (heq x y hxy z).1.symm ▸ hyz]
    · simp [lexOrd, hxy] at h1; simp [lexOrd, hyz] at h2
      simp [lexOrd, (heq x y hxy z).1.symm ▸ hyz, hgt x y z h1 h2]
    · simp [lexOrd, hyz] at h2
    · simp [lexOrd, hxy] at h1
    · simp [lexOrd, hxy] at h1
    · simp [lexOrd, hxy] at h1
  let k1 (x y : FormalConcept) := compare x.extent.universeBits y.extent.universeBits
  let k2 (x y : FormalConcept) := compare x.intent.universeBits y.intent.universeBits
  let k3 (x y : FormalConcept) := compare y.intent.popCount x.intent.popCount
  let k4 (x y : FormalConcept) := compare y.extent.popCount x.extent.popCount
  let k5 (x y : FormalConcept) := compare x.sourceOrder y.sourceOrder
  let k6 (x y : FormalConcept) := compare x.extent y.extent
  let k7 (x y : FormalConcept) := compare x.intent y.intent
  have t7 : ∀ x y z, k7 x y = .lt → k7 y z = .lt → k7 x z = .lt :=
    fun _ _ _ => pbs_cmp_trans _ _ _
  have t6 : ∀ x y z, lexOrd (k6 x y) (k7 x y) = .lt → lexOrd (k6 y z) (k7 y z) = .lt →
      lexOrd (k6 x z) (k7 x z) = .lt :=
    hstep (fun x y h z => by have he := (pbs_cmp_eq_iff _ _).mp h; exact ⟨by change compare y.extent z.extent = compare x.extent z.extent; rw [he], by change compare z.extent y.extent = compare z.extent x.extent; rw [he]⟩)
      (fun _ _ _ => pbs_cmp_trans _ _ _) t7
  have t5 : ∀ x y z, lexOrd (k5 x y) (lexOrd (k6 x y) (k7 x y)) = .lt →
      lexOrd (k5 y z) (lexOrd (k6 y z) (k7 y z)) = .lt →
      lexOrd (k5 x z) (lexOrd (k6 x z) (k7 x z)) = .lt :=
    hstep (fun x y h z => by have he := (nat_cmp_eq_iff _ _).mp h; exact ⟨by change compare y.sourceOrder z.sourceOrder = compare x.sourceOrder z.sourceOrder; rw [he], by change compare z.sourceOrder y.sourceOrder = compare z.sourceOrder x.sourceOrder; rw [he]⟩)
      (fun _ _ _ => nat_cmp_trans _ _ _) t6
  have t4 : ∀ x y z, lexOrd (k4 x y) (lexOrd (k5 x y) (lexOrd (k6 x y) (k7 x y))) = .lt →
      lexOrd (k4 y z) (lexOrd (k5 y z) (lexOrd (k6 y z) (k7 y z))) = .lt →
      lexOrd (k4 x z) (lexOrd (k5 x z) (lexOrd (k6 x z) (k7 x z))) = .lt :=
    hstep (fun x y h z => by have he := (nat_cmp_eq_iff _ _).mp h; exact ⟨by change compare z.extent.popCount y.extent.popCount = compare z.extent.popCount x.extent.popCount; rw [he], by change compare y.extent.popCount z.extent.popCount = compare x.extent.popCount z.extent.popCount; rw [he]⟩)
      (fun _ _ _ h1 h2 => nat_cmp_trans _ _ _ h2 h1) t5
  have t3 : ∀ x y z, lexOrd (k3 x y) (lexOrd (k4 x y) (lexOrd (k5 x y) (lexOrd (k6 x y) (k7 x y)))) = .lt →
      lexOrd (k3 y z) (lexOrd (k4 y z) (lexOrd (k5 y z) (lexOrd (k6 y z) (k7 y z)))) = .lt →
      lexOrd (k3 x z) (lexOrd (k4 x z) (lexOrd (k5 x z) (lexOrd (k6 x z) (k7 x z)))) = .lt :=
    hstep (fun x y h z => by have he := (nat_cmp_eq_iff _ _).mp h; exact ⟨by change compare z.intent.popCount y.intent.popCount = compare z.intent.popCount x.intent.popCount; rw [he], by change compare y.intent.popCount z.intent.popCount = compare x.intent.popCount z.intent.popCount; rw [he]⟩)
      (fun _ _ _ h1 h2 => nat_cmp_trans _ _ _ h2 h1) t4
  have t2 : ∀ x y z, lexOrd (k2 x y) (lexOrd (k3 x y) (lexOrd (k4 x y) (lexOrd (k5 x y) (lexOrd (k6 x y) (k7 x y))))) = .lt →
      lexOrd (k2 y z) (lexOrd (k3 y z) (lexOrd (k4 y z) (lexOrd (k5 y z) (lexOrd (k6 y z) (k7 y z))))) = .lt →
      lexOrd (k2 x z) (lexOrd (k3 x z) (lexOrd (k4 x z) (lexOrd (k5 x z) (lexOrd (k6 x z) (k7 x z))))) = .lt :=
    hstep (fun x y h z => by have he := (nat_cmp_eq_iff _ _).mp h; exact ⟨by change compare y.intent.universeBits z.intent.universeBits = compare x.intent.universeBits z.intent.universeBits; rw [he], by change compare z.intent.universeBits y.intent.universeBits = compare z.intent.universeBits x.intent.universeBits; rw [he]⟩)
      (fun _ _ _ => nat_cmp_trans _ _ _) t3
  exact hstep (f := k1)
    (fun x y h z => by have he := (nat_cmp_eq_iff _ _).mp h; exact ⟨by change compare y.extent.universeBits z.extent.universeBits = compare x.extent.universeBits z.extent.universeBits; rw [he], by change compare z.extent.universeBits y.extent.universeBits = compare z.extent.universeBits x.extent.universeBits; rw [he]⟩)
    (fun _ _ _ => nat_cmp_trans _ _ _) t2 a b c hab hbc

private theorem conceptLe_total (a b : FormalConcept) :
    conceptLe a b = true ∨ conceptLe b a = true := by
  unfold conceptLe
  have hs := compareConcept_swap a b
  cases h : compareConcept a b
  · left; rfl
  · left; rfl
  · right; rw [← hs, h]; rfl

private theorem conceptLe_trans (a b c : FormalConcept)
    (hab : conceptLe a b = true) (hbc : conceptLe b c = true) :
    conceptLe a c = true := by
  unfold conceptLe at hab hbc ⊢
  cases h1 : compareConcept a b <;> cases h2 : compareConcept b c
  · rw [compareConcept_trans_lt a b c h1 h2]; rfl
  · have := (compareConcept_eq_iff b c).mp h2; subst this; rw [h1]; rfl
  · simp [h2] at hbc
  · have := (compareConcept_eq_iff a b).mp h1; subst this; rw [h2]; rfl
  · have := (compareConcept_eq_iff a b).mp h1; subst this; rw [h2]; rfl
  · simp [h2] at hbc
  · simp [h1] at hab
  · simp [h1] at hab
  · simp [h1] at hab

private theorem conceptLe_antisymm (a b : FormalConcept)
    (hab : conceptLe a b = true) (hba : conceptLe b a = true) : a = b := by
  unfold conceptLe at hab hba
  have hs := compareConcept_swap a b
  cases h : compareConcept a b
  · rw [← hs, h] at hba; cases hba
  · exact (compareConcept_eq_iff a b).mp h
  · simp [h] at hab

private def coverGo (chosen : List FormalConcept) : List FormalConcept → List FormalConcept
  | [] => chosen.reverse
  | c :: rest =>
    if chosen.any (fun ch => c.intent.isSubset ch.intent) then
      coverGo chosen rest
    else
      coverGo (c :: chosen) rest

/-- Greedy deterministic antichain cover over concepts with at least two objects,
    dropping any concept whose intent is already a subset of a previously chosen concept's intent. -/
def cover (concepts : List FormalConcept) : List FormalConcept :=
  let eligible := concepts.filter fun c => decide (c.extent.popCount ≥ 2)
  coverGo [] (eligible.mergeSort conceptLe)

/-- Determinism: `cover` depends only on the multiset of concepts, never on input iteration order.
    Enforces: INV-DEDUPE-03 -/
theorem cover_deterministic (cs₁ cs₂ : List FormalConcept) (hperm : cs₁.Perm cs₂) :
    cover cs₁ = cover cs₂ := by
  unfold cover
  have hp : (cs₁.filter fun c => decide (c.extent.popCount ≥ 2)).Perm
            (cs₂.filter fun c => decide (c.extent.popCount ≥ 2)) :=
    hperm.filter _
  have hm1 := List.mergeSort_perm (cs₁.filter fun c => decide (c.extent.popCount ≥ 2)) conceptLe
  have hm2 := List.mergeSort_perm (cs₂.filter fun c => decide (c.extent.popCount ≥ 2)) conceptLe
  have hmsPerm := hm1.trans (hp.trans hm2.symm)
  have htot : ∀ a b : FormalConcept, (conceptLe a b || conceptLe b a) = true :=
    fun a b => (Bool.or_eq_true _ _).mpr (conceptLe_total a b)
  have hpw1 := List.pairwise_mergeSort
    (le := conceptLe) (fun a b c => conceptLe_trans a b c) htot
    (cs₁.filter fun c => decide (c.extent.popCount ≥ 2))
  have hpw2 := List.pairwise_mergeSort
    (le := conceptLe) (fun a b c => conceptLe_trans a b c) htot
    (cs₂.filter fun c => decide (c.extent.popCount ≥ 2))
  have heq := List.Perm.eq_of_pairwise (fun a b _ _ => conceptLe_antisymm a b) hpw1 hpw2 hmsPerm
  exact congrArg (coverGo []) heq

private theorem coverGo_antichain (chosen rest : List FormalConcept)
    (hinv : chosen.Pairwise (fun later earlier => later.intent.isSubset earlier.intent = false)) :
    (coverGo chosen rest).reverse.Pairwise
      (fun later earlier => later.intent.isSubset earlier.intent = false) := by
  induction rest generalizing chosen with
  | nil =>
    simp only [coverGo, List.reverse_reverse]
    exact hinv
  | cons c rest ih =>
    simp only [coverGo]
    split
    · exact ih chosen hinv
    · rename_i hnot
      have hall : ∀ ch ∈ chosen, c.intent.isSubset ch.intent = false := by
        intro ch hch
        cases hs : c.intent.isSubset ch.intent
        · rfl
        · exfalso
          exact hnot (List.any_eq_true.mpr ⟨ch, hch, hs⟩)
      exact ih (c :: chosen) (List.pairwise_cons.mpr ⟨hall, hinv⟩)

/-- Antichain property: no later chosen concept in `cover cs` has an intent that is a subset
    of any earlier chosen concept's intent.
    Enforces: INV-DEDUPE-03 -/
theorem cover_intents_antichain (cs : List FormalConcept)
    (i j : Nat) (hi : i < (cover cs).length) (hj : j < (cover cs).length) (hij : i < j) :
    ((cover cs)[j]).intent.isSubset ((cover cs)[i]).intent = false := by
  have hpw : (cover cs).reverse.Pairwise
      (fun later earlier => later.intent.isSubset earlier.intent = false) :=
    coverGo_antichain [] _ List.Pairwise.nil
  have hrev := List.pairwise_iff_getElem.mp hpw
  let len := (cover cs).length
  have hj' : len - 1 - j < (cover cs).reverse.length := by simp [len]; omega
  have hi' : len - 1 - i < (cover cs).reverse.length := by simp [len]; omega
  have hlt : len - 1 - j < len - 1 - i := by omega
  have hres := hrev (len - 1 - j) (len - 1 - i) hj' hi' hlt
  have heqJ : (cover cs).reverse[len - 1 - j]'hj' = (cover cs)[j]'hj := by
    simp [List.getElem_reverse]; congr 1; omega
  have heqI : (cover cs).reverse[len - 1 - i]'hi' = (cover cs)[i]'hi := by
    simp [List.getElem_reverse]; congr 1; omega
  rw [heqJ, heqI] at hres
  exact hres

/-! ### Section 5: Formal Context Builders Over `Lean.Environment` (`loadExts := false`-Safe) -/

private def hashName64 : Name → UInt64
  | .anonymous => 0x517cc1b727220a95
  | .str p s   => mixHash (mixHash (hashName64 p) 0x11) (hash s)
  | .num p n   => mixHash (mixHash (hashName64 p) 0x22) n.toUInt64

private def canonicalExprHash64 : Expr → UInt64
  | .bvar i          => mixHash 0x01 i.toUInt64
  | .fvar fv         => mixHash 0x02 (hashName64 fv.name)
  | .mvar mv         => mixHash 0x03 (hashName64 mv.name)
  | .sort _          => 0x04
  | .const nm _      => mixHash 0x05 (hashName64 nm)
  | .lit (.natVal n) => mixHash 0x06 n.toUInt64
  | .lit (.strVal s) => mixHash 0x07 (hash s)
  | .app f a         => mixHash (mixHash 0x08 (canonicalExprHash64 f)) (canonicalExprHash64 a)
  | .lam _ d b _     => mixHash (mixHash 0x09 (canonicalExprHash64 d)) (canonicalExprHash64 b)
  | .forallE _ d b _ => mixHash (mixHash 0x0A (canonicalExprHash64 d)) (canonicalExprHash64 b)
  | .letE _ t v b _  => mixHash (mixHash (mixHash 0x0B (canonicalExprHash64 t)) (canonicalExprHash64 v)) (canonicalExprHash64 b)
  | .mdata _ inner   => canonicalExprHash64 inner
  | .proj nm idx s   => mixHash (mixHash (mixHash 0x0C (hashName64 nm)) idx.toUInt64) (canonicalExprHash64 s)

private theorem exprSize_peelMData_sub (e : Expr) :
    match peelMData e with
    | .app f a         => exprSize f < exprSize e ∧ exprSize a < exprSize e
    | .lam _ t b _     => exprSize t < exprSize e ∧ exprSize b < exprSize e
    | .forallE _ t b _ => exprSize t < exprSize e ∧ exprSize b < exprSize e
    | .letE _ t v b _  => exprSize t < exprSize e ∧ exprSize v < exprSize e ∧ exprSize b < exprSize e
    | .proj _ _ inner  => exprSize inner < exprSize e
    | _                => True := by
  induction e with
  | mdata _ inner ih =>
    simp only [peelMData, exprSize] at ih ⊢
    cases h : peelMData inner <;> rw [h] at ih <;> simp only at ih ⊢ <;> omega
  | app f a => simp only [peelMData, exprSize]; omega
  | lam _ t b _ => simp only [peelMData, exprSize]; omega
  | forallE _ t b _ => simp only [peelMData, exprSize]; omega
  | letE _ t v b _ => simp only [peelMData, exprSize]; omega
  | proj _ _ inner => simp only [peelMData, exprSize]; omega
  | _ => trivial

/-- Split an identifier across `_` separators and camelCase boundaries into lowercase tokens. -/
private def splitIdentTokens (s : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] =>
      let final := if cur.isEmpty then acc else (String.ofList cur.reverse) :: acc
      final.reverse
    | c :: rest =>
      if c == '_' then
        let acc' := if cur.isEmpty then acc else (String.ofList cur.reverse) :: acc
        go rest [] acc'
      else
        let prevLowerOrDigit := match cur with | p :: _ => p.isLower || p.isDigit | [] => false
        if c.isUpper && prevLowerOrDigit then
          let acc' := (String.ofList cur.reverse) :: acc
          go rest [c.toLower] acc'
        else
          go rest (c.toLower :: cur) acc
  go s.toList [] []

private def buildNormalizedFieldAttrs (rawFieldName : String) (typeHash : FiniteCount) :
    List StructFieldAttr :=
  let tokens := splitIdentTokens rawFieldName
  if tokens.isEmpty then []
  else
    let fullStem := "_".intercalate tokens
    let exact := StructFieldAttr.mk .exactStem (NonEmptyText.ofOr "<field>" fullStem) typeHash
    if tokens.length ≥ 2 then
      let pfx := "_".intercalate (tokens.dropLast)
      if pfx.length ≥ 3 then
        [exact, StructFieldAttr.mk .prefixView (NonEmptyText.ofOr "<prefix>" pfx) typeHash]
      else [exact]
    else [exact]

private def unwrapDefaultParam (e : Expr) : Expr :=
  match h : peelMData e with
  | .app f _ =>
    match h2 : peelMData f with
    | .app (.const nm _) ty =>
      if nm == ``optParam || nm == ``autoParam then
        have hsub := exprSize_peelMData_sub e
        have hsub2 := exprSize_peelMData_sub f
        have _hlt : exprSize ty < exprSize e := by
          rw [h] at hsub; rw [h2] at hsub2; omega
        unwrapDefaultParam ty
      else e
    | _ => e
  | other => other
termination_by exprSize e

private def extractNamedFieldAttrsGo (numParams numFields depth : Nat)
    (cur : Expr) (acc : List StructFieldAttr) : List StructFieldAttr :=
  if depth ≥ numParams + numFields then acc.reverse
  else
    match h : peelMData cur with
    | .forallE binderName dom body _ =>
      have _hsub : exprSize body < exprSize cur := by
        have := exprSize_peelMData_sub cur; rw [h] at this; exact this.2
      let acc' :=
        if depth < numParams || binderName.isAnonymous || binderName.hasMacroScopes then acc
        else
          let fn := lastNameComponent (userName binderName)
          if fn.isEmpty then acc
          else
            let tyHash := FiniteCount.ofUInt64 (canonicalExprHash64 (unwrapDefaultParam dom))
            (buildNormalizedFieldAttrs fn tyHash).reverse ++ acc
      extractNamedFieldAttrsGo numParams numFields (depth + 1) body acc'
    | _ => acc.reverse
termination_by exprSize cur

private def buildFormalContextFromRows (attrCount : Nat) (rows : Array (List Nat)) : FormalContext :=
  let attrFc := FiniteCount.saturate attrCount
  let objFc := FiniteCount.saturate rows.size
  let trimmed := rows.toList.take objFc.val
  have htrim_len : trimmed.length = objFc.val := by
    simp [trimmed, objFc, FiniteCount.saturate_val_eq_min]
  let incidence := (trimmed.map fun idxs =>
    idxs.foldl (fun bs idx =>
      if idx < attrFc.val then bs.insert idx else bs) (PackedBitSet.empty attrFc.val)).toArray
  { objectCount := objFc
    attrCount   := attrFc
    incidence   := incidence
    size_eq     := by simp [incidence, htrim_len]
    row_univ    := by
      intro g hg
      have hfold : ∀ (xs : List Nat) (init : PackedBitSet),
          (xs.foldl (fun bs idx => if idx < attrFc.val then bs.insert idx else bs) init).universeBits =
            init.universeBits := by
        intro xs init
        induction xs generalizing init with
        | nil => rfl
        | cons x rest ih =>
          rw [List.foldl_cons, ih]
          split <;> simp
      have hmem : incidence[g] ∈ incidence.toList := Array.getElem_mem_toList hg
      simp only [incidence, List.mem_map] at hmem
      rcases hmem with ⟨idxs, _, heq⟩
      rw [← heq, hfold]
      simp }

/-- Fold over constants belonging to `modSet` (`O(|modSet|)` via `env.header.moduleData` + `map₂`
    instead of scanning all 250k+ sysroot constants). -/
def foldTargetModuleConstants {α : Type} (env : Environment) (modSet : Std.HashSet String)
    (init : α) (f : α → Name → Name → ConstantInfo → α) : α :=
  let fromMods :=
    env.header.moduleNames.toList.zipIdx.foldl (init := init) fun acc (mn, idx) =>
      if !modSet.contains mn.toString then acc
      else if h : idx < env.header.moduleData.size then
        let md := env.header.moduleData[idx]
        (md.constNames.zip md.constants).foldl (init := acc) fun a (nm, ci) =>
          f a mn nm ci
      else acc
  let mainMod := env.header.mainModule
  if modSet.contains mainMod.toString then
    env.constants.map₂.foldl (init := fromMods) fun a nm ci => f a mainMod nm ci
  else fromMods

/-- Build a formal context over non-indexed domain `structure`s in `targetModules` using a
    precomputed `constMap` (`loadExts := false`-safe, `O(|targetModules|)`). -/
def buildStructFieldContextWithMap (env : Environment) (constMap : Std.HashMap Name ConstantInfo)
    (targetModules : List NonEmptyText) : StructFieldContext :=
  let modSet := targetModules.foldl (fun s m => s.insert m.raw) ({} : Std.HashSet String)
  let instSet := userNameSet (collectInstanceSet env modSet)
  let structDecls : List (Name × Name × InductiveVal) :=
    (foldTargetModuleConstants env modSet ([] : List (Name × Name × InductiveVal)) fun acc mn nm ci =>
      match ci with
      | .inductInfo iv =>
        if iv.numIndices != 0 || iv.ctors.length != 1 then acc
        else if hasAuxComponent (userName nm) || hasNamePrefixIn instSet (userName nm) then acc
        else if isPropOrTypeFormer constMap iv.type && returnTypeOf iv.type == .sort .zero then acc
        else (mn, nm, iv) :: acc
      | _ => acc).mergeSort fun (_, n1, _) (_, n2, _) => n1.toString ≤ n2.toString
  let extracted : List (NonEmptyText × NonEmptyText × List StructFieldAttr) :=
    structDecls.filterMap fun (mn, nm, iv) =>
      match iv.ctors with
      | [ctorName] =>
        match constMap[ctorName]? with
        | some (.ctorInfo cv) =>
          let attrs := extractNamedFieldAttrsGo cv.numParams cv.numFields 0 cv.type []
          if attrs.isEmpty then none
          else
            some (NonEmptyText.ofOr "<struct>" (userName nm).toString,
                  NonEmptyText.ofOr "<module>" mn.toString,
                  attrs)
        | _ => none
      | _ => none
  let (attrMap, attrsRev) :=
    extracted.foldl (init := (({} : Std.HashMap (FieldAttrKind × String × Nat) Nat), ([] : List StructFieldAttr)))
      fun (m, rev) (_, _, fieldAttrs) =>
        fieldAttrs.foldl (init := (m, rev)) fun (m2, rev2) fa =>
          let k := (fa.kind, fa.stem.raw, fa.typeHash.val)
          if m2.contains k then (m2, rev2)
          else (m2.insert k rev2.length, fa :: rev2)
  let attrArr := attrsRev.reverse.toArray
  let rows := (extracted.map fun (_, _, fieldAttrs) =>
    fieldAttrs.filterMap fun fa => attrMap[(fa.kind, fa.stem.raw, fa.typeHash.val)]?).toArray
  let objs := (extracted.map fun (nm, _, _) => nm).toArray
  let objMods := (extracted.map fun (_, mn, _) => mn).toArray
  { objects       := objs
    objectModules := objMods
    attrs         := attrArr
    ctx           := buildFormalContextFromRows attrArr.size rows }

/-- Build a formal context over non-indexed domain `structure`s in `targetModules`
    (`loadExts := false`-safe). Attributes are `(normalizedFieldStem, canonicalTypeHash)` plus
    camelCase/snake_case prefix views when a field name has ≥ 2 tokens and prefix length ≥ 3. -/
def buildStructFieldContext (env : Environment) (targetModules : List NonEmptyText) :
    StructFieldContext :=
  buildStructFieldContextWithMap env (envConstMap env) targetModules

/-! ### Section 6: Theorem-Premise Formal Context Extractor (`loadExts := false`-Safe) -/

def collectSubsingletonClasses (env : Environment) (constMap : Std.HashMap Name ConstantInfo) :
    Std.HashSet Name :=
  env.header.moduleNames.toList.zipIdx.foldl (init := ({} : Std.HashSet Name)) fun acc (_, idx) =>
    (Lean.Meta.instanceExtension.ext.getModuleEntries env idx).foldl (init := acc) fun s se =>
      let entry := match se with | .global e => e | .scoped _ e => e
      match entry.globalName? with
      | some nm =>
        match constMap[nm]? with
        | some ci =>
          match (peelMData (returnTypeOf ci.type)).getAppFn, (peelMData (returnTypeOf ci.type)).getAppArgs with
          | .const head _, args =>
            if head == ``Subsingleton then
              match args[0]? with
              | some target =>
                match (peelMData (returnTypeOf target)).getAppFn with
                | .const cls _ => s.insert cls
                | _ => s
              | none => s
            else s
          | _, _ => s
        | none => s
      | none => s

private def binderAt (headTy : Expr) (idx : Nat) (priorArgs : Array Expr) :
    Option (BinderInfo × Expr) :=
  let rec go (t : Expr) (i : Nat) : Option (BinderInfo × Expr) :=
    if h : i < idx then
      match peelMData t with
      | .forallE _ _ b _ =>
        if harg : i < priorArgs.size then go (b.instantiate1 priorArgs[i]) (i + 1)
        else none
      | _ => none
    else
      match peelMData t with
      | .forallE _ d _ bi => some (bi, d)
      | _ => none
  termination_by idx - i
  go headTy 0

private def substBVarFVar (fv : FVarId) (d : Nat) : Expr → Expr
  | .bvar i          => if i == d then .fvar fv else .bvar i
  | .app f a         => .app (substBVarFVar fv d f) (substBVarFVar fv d a)
  | .lam n t b bi    => .lam n (substBVarFVar fv d t) (substBVarFVar fv (d + 1) b) bi
  | .forallE n t b bi => .forallE n (substBVarFVar fv d t) (substBVarFVar fv (d + 1) b) bi
  | .letE n t v b nd => .letE n (substBVarFVar fv d t) (substBVarFVar fv d v) (substBVarFVar fv (d + 1) b) nd
  | .mdata m inner   => .mdata m (substBVarFVar fv d inner)
  | .proj n i inner  => .proj n i (substBVarFVar fv d inner)
  | other            => other

private theorem exprSize_substBVarFVar (fv : FVarId) (e : Expr) (d : Nat) :
    exprSize (substBVarFVar fv d e) = exprSize e := by
  induction e generalizing d with
  | bvar i => simp only [substBVarFVar]; split <;> rfl
  | app f a ihf iha => simp only [substBVarFVar, exprSize, ihf, iha]
  | lam _ t b _ iht ihb => simp only [substBVarFVar, exprSize, iht, ihb]
  | forallE _ t b _ iht ihb => simp only [substBVarFVar, exprSize, iht, ihb]
  | letE _ t v b _ iht ihv ihb => simp only [substBVarFVar, exprSize, iht, ihv, ihb]
  | mdata _ inner ih => simp only [substBVarFVar, exprSize, ih]
  | proj _ _ inner ih => simp only [substBVarFVar, exprSize, ih]
  | _ => rfl

private def applyArgsType (constMap : Std.HashMap Name ConstantInfo)
    (ty : Expr) (args : Array Expr) (i : Nat) : Option Expr :=
  if h : i < args.size then
    match peelMData (unfoldTypeHead constMap ty) with
    | .forallE _ _ b _ => applyArgsType constMap (b.instantiate1 args[i]) args (i + 1)
    | _ => none
  else some ty
termination_by args.size - i

private def inferAppHeadType (constMap : Std.HashMap Name ConstantInfo)
    (localTypes : Std.HashMap FVarId Expr) (fn : Expr) (args : Array Expr) : Option Expr :=
  match peelMData fn with
  | .const nm _ =>
    match constMap[nm]? with
    | some ci => applyArgsType constMap ci.type args 0
    | none => none
  | .fvar fv =>
    match localTypes[fv]? with
    | some ty => applyArgsType constMap ty args 0
    | none => none
  | _ => none

private def isPropReturnTypeGo (constMap : Std.HashMap Name ConstantInfo)
    (depth : Nat) (localTys : Std.HashMap FVarId Expr) (cur : Expr) : Bool :=
  match h : peelMData cur with
  | .sort _ => false
  | .forallE _ d b _ =>
    let fv := FVarId.mk (Name.num `_fca_p depth)
    have _hsz : exprSize (substBVarFVar fv 0 b) < exprSize cur := by
      have h1 := exprSize_peelMData_sub cur
      rw [h] at h1
      rw [exprSize_substBVarFVar]
      exact h1.2
    isPropReturnTypeGo constMap (depth + 1) (localTys.insert fv d) (substBVarFVar fv 0 b)
  | .letE _ t _ b _ =>
    let fv := FVarId.mk (Name.num `_fca_l depth)
    have _hsz : exprSize (substBVarFVar fv 0 b) < exprSize cur := by
      have h1 := exprSize_peelMData_sub cur
      rw [h] at h1
      rw [exprSize_substBVarFVar]
      exact h1.2.2
    isPropReturnTypeGo constMap (depth + 1) (localTys.insert fv t) (substBVarFVar fv 0 b)
  | appE =>
    let fn := appE.getAppFn
    let args := appE.getAppArgs
    match inferAppHeadType constMap localTys fn args with
    | some ty =>
      match peelMData (unfoldTypeHead constMap ty) with
      | .sort .zero => true
      | _ => false
    | none => false
termination_by exprSize cur

private def isPropReturnType (constMap : Std.HashMap Name ConstantInfo)
    (localTypes : Std.HashMap FVarId Expr) (e : Expr) : Bool :=
  isPropReturnTypeGo constMap 0 localTypes e

private def isErasableSubsingletonInstArg (constMap : Std.HashMap Name ConstantInfo)
    (subClasses : Std.HashSet Name) (f : Expr) : Bool :=
  let fn := peelMData f.getAppFn
  let priorArgs := f.getAppArgs
  match fn with
  | .const headName _ =>
    match constMap[headName]? with
    | some ci =>
      match binderAt ci.type priorArgs.size priorArgs with
      | some (bi, dom) =>
        if !bi.isInstImplicit then false
        else
          let ret := peelMData (returnTypeOf (unfoldTypeHead constMap (returnTypeOf dom)))
          match ret.getAppFn with
          | .const cls _ => cls == ``Subsingleton || subClasses.contains cls
          | .sort .zero => true
          | _ => false
      | none => false
    | none => false
  | _ => false

private def collectOrderedFVars (e : Expr) (acc : Array FVarId := #[]) : Array FVarId :=
  match e with
  | .fvar fv         => if acc.contains fv then acc else acc.push fv
  | .app f a         => collectOrderedFVars a (collectOrderedFVars f acc)
  | .lam _ t b _     => collectOrderedFVars b (collectOrderedFVars t acc)
  | .forallE _ t b _ => collectOrderedFVars b (collectOrderedFVars t acc)
  | .letE _ t v b _  => collectOrderedFVars b (collectOrderedFVars v (collectOrderedFVars t acc))
  | .mdata _ inner   => collectOrderedFVars inner acc
  | .proj _ _ inner  => collectOrderedFVars inner acc
  | _                => acc

private def splitAndExpr (e : Expr) : List Expr :=
  match h : peelMData e with
  | .app f q =>
    match h2 : peelMData f with
    | .app (.const nm _) p =>
      if nm == ``And then
        have h1 := exprSize_peelMData_sub e
        have hsub2 := exprSize_peelMData_sub f
        have _hp : exprSize p < exprSize e := by rw [h] at h1; rw [h2] at hsub2; omega
        have _hq : exprSize q < exprSize e := by rw [h] at h1; exact h1.2
        splitAndExpr p ++ splitAndExpr q
      else [e]
    | _ => [e]
  | _ => [e]
termination_by exprSize e

private def stripCarriers (carrierNames : Std.HashSet Name) (e : Expr) : Expr :=
  match h : peelMData e with
  | .app f a =>
    have hsub := exprSize_peelMData_sub e
    have _hf : exprSize f < exprSize e := by rw [h] at hsub; exact hsub.1
    have _ha : exprSize a < exprSize e := by rw [h] at hsub; exact hsub.2
    let fn := (peelMData (Expr.app f a)).getAppFn
    match fn with
    | .const nm _ =>
      if carrierNames.contains nm then stripCarriers carrierNames a
      else .app (stripCarriers carrierNames f) (stripCarriers carrierNames a)
    | _ => .app (stripCarriers carrierNames f) (stripCarriers carrierNames a)
  | .lam n t b bi =>
    have hsub := exprSize_peelMData_sub e
    have _ht : exprSize t < exprSize e := by rw [h] at hsub; exact hsub.1
    have _hb : exprSize b < exprSize e := by rw [h] at hsub; exact hsub.2
    .lam n (stripCarriers carrierNames t) (stripCarriers carrierNames b) bi
  | .forallE n t b bi =>
    have hsub := exprSize_peelMData_sub e
    have _ht : exprSize t < exprSize e := by rw [h] at hsub; exact hsub.1
    have _hb : exprSize b < exprSize e := by rw [h] at hsub; exact hsub.2
    .forallE n (stripCarriers carrierNames t) (stripCarriers carrierNames b) bi
  | .letE n t v b nd =>
    have hsub := exprSize_peelMData_sub e
    have _ht : exprSize t < exprSize e := by rw [h] at hsub; exact hsub.1
    have _hv : exprSize v < exprSize e := by rw [h] at hsub; exact hsub.2.1
    have _hb : exprSize b < exprSize e := by rw [h] at hsub; exact hsub.2.2
    .letE n (stripCarriers carrierNames t) (stripCarriers carrierNames v) (stripCarriers carrierNames b) nd
  | .proj n i inner =>
    have hsub := exprSize_peelMData_sub e
    have _hi : exprSize inner < exprSize e := by rw [h] at hsub; exact hsub
    .proj n i (stripCarriers carrierNames inner)
  | other => other
termination_by exprSize e

private def canonicalPremiseKey (constMap : Std.HashMap Name ConstantInfo)
    (subClasses : Std.HashSet Name) : Expr → String
  | .bvar i          => s!"B{i}"
  | .fvar fv         => s!"F{fv.name}"
  | .mvar _          => "M"
  | .sort _          => "S"
  | .const n _       => s!"C{n}"
  | .app f a         =>
    let aKey := if isErasableSubsingletonInstArg constMap subClasses f then "I"
                else canonicalPremiseKey constMap subClasses a
    s!"({canonicalPremiseKey constMap subClasses f} {aKey})"
  | .lam _ t b _     => s!"(λ{canonicalPremiseKey constMap subClasses t}.{canonicalPremiseKey constMap subClasses b})"
  | .forallE _ t b _ => s!"(∀{canonicalPremiseKey constMap subClasses t}.{canonicalPremiseKey constMap subClasses b})"
  | .letE _ t v b _  => s!"(let{canonicalPremiseKey constMap subClasses t}:={canonicalPremiseKey constMap subClasses v}.{canonicalPremiseKey constMap subClasses b})"
  | .lit (.natVal n) => s!"#{n}"
  | .lit (.strVal s) => s!"\"{s}\""
  | .mdata _ inner   => canonicalPremiseKey constMap subClasses inner
  | .proj n i inner  => s!"π{n}.{i}{canonicalPremiseKey constMap subClasses inner}"

private def extractDeclPremisesGo (constMap : Std.HashMap Name ConstantInfo)
    (subClasses : Std.HashSet Name) (carrierSet : Std.HashSet Name)
    (depth : Nat) (localTys : Std.HashMap FVarId Expr)
    (acc : List PremiseAttr) (cur : Expr) : List PremiseAttr :=
  match h : peelMData cur with
  | .forallE _ dom body bi =>
    let fv := FVarId.mk (Name.num `_fca_fv depth)
    have _hsz : exprSize (substBVarFVar fv 0 body) < exprSize cur := by
      have h1 := exprSize_peelMData_sub cur
      rw [h] at h1
      rw [exprSize_substBVarFVar]
      exact h1.2
    let acc' :=
      if bi.isInstImplicit || isSortExpr dom || !isPropReturnType constMap localTys dom then acc
      else
        let parts := splitAndExpr dom
        parts.foldl (init := acc) fun a part =>
          let stripped := stripCarriers carrierSet part
          let ordered := collectOrderedFVars stripped
          let abstracted := stripped.abstract (ordered.map Expr.fvar)
          let keyStr := canonicalPremiseKey constMap subClasses abstracted
          let keyText := NonEmptyText.ofOr "S" keyStr
          let arity := FiniteCount.saturate ordered.size
          let kh := FiniteCount.ofUInt64 (mixHash (hash keyStr) arity.val.toUInt64)
          ⟨keyText, arity, kh⟩ :: a
    extractDeclPremisesGo constMap subClasses carrierSet
      (depth + 1) (localTys.insert fv dom) acc' (substBVarFVar fv 0 body)
  | _ => acc.reverse
termination_by exprSize cur

private def extractDeclPremises (constMap : Std.HashMap Name ConstantInfo)
    (subClasses : Std.HashSet Name) (carrierSet : Std.HashSet Name)
    (ty : Expr) : List PremiseAttr :=
  extractDeclPremisesGo constMap subClasses carrierSet 0 {} [] ty

/-- Build a formal context over theorems/defs in `targetModules` using precomputed `constMap`
    and `subClasses` (`loadExts := false`-safe, `O(|targetModules|)`). -/
def buildTheoremPremiseContextWithMap (env : Environment) (constMap : Std.HashMap Name ConstantInfo)
    (subClasses : Std.HashSet Name) (targetModules : List NonEmptyText)
    (carrierProjections : List Name := []) : TheoremPremiseContext :=
  let modSet := targetModules.foldl (fun s m => s.insert m.raw) ({} : Std.HashSet String)
  let matchAux := userNameSet (collectMatchAuxSet env modSet)
  let carrierSet := carrierProjections.foldl (fun s n => s.insert n) ({} : Std.HashSet Name)
  let decls : List (Name × Name × ConstantInfo) :=
    (foldTargetModuleConstants env modSet ([] : List (Name × Name × ConstantInfo)) fun acc mn nm ci =>
      match ci with
      | .thmInfo _ | .defnInfo _ =>
        if hasAuxComponent (userName nm) || matchAux.contains (userName nm) ||
           isCompilerSafeRecAux env nm || isCompilerParentInternalAux constMap nm then acc
        else (mn, nm, ci) :: acc
      | _ => acc).mergeSort fun (_, n1, _) (_, n2, _) => n1.toString ≤ n2.toString
  let extracted : List (NonEmptyText × NonEmptyText × List PremiseAttr) :=
    decls.filterMap fun (mn, nm, ci) =>
      let prems := extractDeclPremises constMap subClasses carrierSet ci.type
      if prems.isEmpty then none
      else
        some (NonEmptyText.ofOr "<decl>" (userName nm).toString,
              NonEmptyText.ofOr "<module>" mn.toString,
              prems)
  let (attrMap, attrsRev) :=
    extracted.foldl (init := (({} : Std.HashMap (String × Nat) Nat), ([] : List PremiseAttr)))
      fun (m, rev) (_, _, prems) =>
        prems.foldl (init := (m, rev)) fun (m2, rev2) pa =>
          let k := (pa.canonicalKey.raw, pa.arity.val)
          if m2.contains k then (m2, rev2)
          else (m2.insert k rev2.length, pa :: rev2)
  let attrArr := attrsRev.reverse.toArray
  let rows := (extracted.map fun (_, _, prems) =>
    prems.filterMap fun pa => attrMap[(pa.canonicalKey.raw, pa.arity.val)]?).toArray
  let objs := (extracted.map fun (nm, _, _) => nm).toArray
  let objMods := (extracted.map fun (_, mn, _) => mn).toArray
  { objects       := objs
    objectModules := objMods
    attrs         := attrArr
    ctx           := buildFormalContextFromRows attrArr.size rows }

/-- Build a formal context over theorems/defs in `targetModules` (`loadExts := false`-safe).
    Attributes are `And`-split, first-occurrence-bound-var canonicalized, `Subsingleton`-instance-
    erased `Prop` hypotheses (with optional `carrierProjections` stripped before free-variable
    canonicalization). -/
def buildTheoremPremiseContext (env : Environment) (targetModules : List NonEmptyText)
    (carrierProjections : List Name := []) : TheoremPremiseContext :=
  let constMap := envConstMap env
  let subClasses := collectSubsingletonClasses env constMap
  buildTheoremPremiseContextWithMap env constMap subClasses targetModules carrierProjections

end AspergillusV2.Fca
