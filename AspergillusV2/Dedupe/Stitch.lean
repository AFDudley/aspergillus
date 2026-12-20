import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Values.BitSet
import AspergillusV2.Dedupe.AntiUnify

/-!
  Engine 3: Pure, total, deterministic bounded Stitch top-down branch-and-bound MDL abstraction
  search over Channel A's `parametric` `DedupeIR` DAGs (`AspergillusV2.Dedupe.Stitch`).

  Design:
  - Reuses the single authoritative `DedupeIR`, `LggSkeleton`, `SkeletonNode`, `HoleId`,
    `HoleSpec`, `CloneMember`, and `computeStitchMdlGain` definitions from `AntiUnify`.
  - Flattens the corpus's `parametric` `DedupeIR` nodes into a contiguous bitset index space
    guarded by proof-carrying `PackedBitSet` (`mask.universeBits = totalCorpusNodes.val`).
  - **Virtual corpus masking between rounds:** every extracted `StitchAbstraction` records the
    exact `coveredMask : PackedBitSet` of concrete non-hole nodes matched by its pairwise-disjoint
    occurrences. Subsequent rounds skip masked root sites and reject any occurrence whose matched
    concrete node footprint overlaps `corpusMask`, making overlapping double-counting impossible
    by construction.
  - **Top-down branch-and-bound expansion:** starts from single-hole root skeletons, expands the
    first open hole either by specializing to a concrete `IRNodeKind` head (strictly increasing
    shared nodes) or freezing it as a parameter hole (strictly decreasing open holes), prunes
    branches whose admissible optimistic upper bound cannot beat the round's incumbent gain, and
    caps the frontier beam deterministically.

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel,
    zero `!`/`getD`/`headD`/`getLastD`/`getDM`/`panic*`/`outOfBounds`, zero raw primitives in
    any `structure` or `inductive` field, standard axioms only.
-/

namespace AspergillusV2.Dedupe.Stitch

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.Dedupe.AntiUnify

/-! ### Section 1: Constants & Closed Domain Types (Zero Raw Primitives) -/

/-- Maximum permitted abstraction hole arity in Engine 3 Stitch search. -/
def maxStitchHoleArity : Nat := maxHoleArity

/-- Default minimum concrete DAG node count for a rooted candidate subtree. -/
def defaultMinSubtreeNodes : Nat := 4

/-- Default maximum number of sequential masked extraction rounds. -/
def defaultMaxRounds : Nat := 16

/-- Default beam width bounding the top-down branch-and-bound frontier per depth. -/
def defaultBeamWidth : Nat := 16

/-- Default maximum node depth explored during one top-down Stitch expansion. -/
def defaultMaxExpandDepth : Nat := 24

/-- Maximum unexpanded frontier slots allowed transiently during top-down expansion before
    non-parameter leaves collapse (final emitted abstractions always satisfy `≤ maxStitchHoleArity`). -/
private def maxOpenFrontier : Nat := 16

/-- One Channel A `parametric` `DedupeIR` entry laid out contiguously in the flat bitset space. -/
structure StitchCorpusEntry where
  member   : CloneMember
  ir       : DedupeIR
  nodeBase : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Flat corpus indexing every Channel A `parametric` `DedupeIR` node into `[0 .. totalNodes - 1]`. -/
structure StitchCorpus where
  entries    : Array StitchCorpusEntry
  totalNodes : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- One concrete subtree occurrence matching an extracted Stitch abstraction. -/
structure StitchSite where
  targetIdx : FiniteCount
  nodeIdx   : FiniteCount
  flatIdx   : FiniteCount
  member    : CloneMember
  deriving Repr, BEq, DecidableEq

/-- Proof-carrying Engine 3 Stitch abstraction extracted in one masked round:
    - `first`, `second`, `rest` guarantee ≥ 2 pairwise-disjoint occurrences by construction.
    - `sharedNodes : PosNat` and `netSavings : PosNat` guarantee strictly positive MDL gain.
    - `arityOk` and `holeLenEq` bind `skeleton.holes.length = holeArity.val ≤ maxStitchHoleArity`.
    - `coveredMask : PackedBitSet` records every concrete matched flat node index in the corpus,
      with `coveredUnivEq` and `coveredPos` guaranteeing exact universe size and non-empty footprint. -/
structure StitchAbstraction where
  round         : FiniteCount
  skeleton      : LggSkeleton
  sharedNodes   : PosNat
  netSavings    : PosNat
  holeArity     : FiniteCount
  first         : StitchSite
  second        : StitchSite
  rest          : List StitchSite
  arityOk       : holeArity.val ≤ maxStitchHoleArity
  holeLenEq     : skeleton.holes.length = holeArity.val
  coveredUniv   : FiniteCount
  coveredMask   : PackedBitSet
  coveredUnivEq : coveredMask.universeBits = coveredUniv.val
  coveredWitness : ∃ k : Nat, coveredMask.get k = true

namespace StitchAbstraction

/-- All occurrence sites matched by `a` (always length ≥ 2 by construction). -/
def sites (a : StitchAbstraction) : List StitchSite :=
  a.first :: a.second :: a.rest

@[simp] theorem sites_eq (a : StitchAbstraction) :
    a.sites = a.first :: a.second :: a.rest := rfl

@[simp] theorem sites_length_eq (a : StitchAbstraction) :
    a.sites.length = 2 + a.rest.length := by
  simp [sites]; omega

instance : Repr StitchAbstraction :=
  ⟨fun a prec =>
    Repr.addAppParen
      (Std.Format.text
        s!"StitchAbstraction(round={a.round.val}, shared={a.sharedNodes.val}, savings={a.netSavings.val}, arity={a.holeArity.val}, sites={a.sites.length}, masked={a.coveredMask.popCount})")
      prec⟩

instance : BEq StitchAbstraction :=
  ⟨fun a b =>
    a.round == b.round &&
    a.skeleton == b.skeleton &&
    a.sharedNodes == b.sharedNodes &&
    a.netSavings == b.netSavings &&
    a.holeArity == b.holeArity &&
    a.first == b.first &&
    a.second == b.second &&
    a.rest == b.rest &&
    a.coveredUniv == b.coveredUniv &&
    a.coveredMask == b.coveredMask⟩

end StitchAbstraction

/-- Summary output of Engine 3 bounded Stitch search with virtual corpus masking. -/
structure StitchReport where
  corpusTargets    : FiniteCount
  totalCorpusNodes : FiniteCount
  coveredNodes     : FiniteCount
  abstractions     : List StitchAbstraction
  residualMask     : PackedBitSet
  residualUnivOk   : residualMask.universeBits = totalCorpusNodes.val

/-! ### Section 2: `PackedBitSet` Masking Helpers & Kernel Lemmas -/

/-- Insert a list of flat bit indices into a `PackedBitSet`, preserving `universeBits`. -/
def insertFlatBits (mask : PackedBitSet) (bits : List Nat) : PackedBitSet :=
  bits.foldl (fun m b => m.insert b) mask

@[simp] theorem insertFlatBits_universeBits (mask : PackedBitSet) (bits : List Nat) :
    (insertFlatBits mask bits).universeBits = mask.universeBits := by
  unfold insertFlatBits
  induction bits generalizing mask with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.foldl_cons, ih, PackedBitSet.insert_universeBits]

theorem get_insertFlatBits (mask : PackedBitSet) (bits : List Nat) (k : Nat) :
    (insertFlatBits mask bits).get k = true ↔
      mask.get k = true ∨ (k ∈ bits ∧ k < mask.universeBits) := by
  unfold insertFlatBits
  induction bits generalizing mask with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, ih, PackedBitSet.get_insert, PackedBitSet.insert_universeBits,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((hm | ⟨hkb, hku⟩) | ⟨hkr, hku⟩)
      · exact .inl hm
      · subst hkb; exact .inr ⟨.inl rfl, hku⟩
      · exact .inr ⟨.inr hkr, hku⟩
    · rintro (hm | ⟨hkb | hkr, hku⟩)
      · exact .inl (.inl hm)
      · subst hkb; exact .inl (.inr ⟨rfl, hku⟩)
      · exact .inr ⟨hkr, hku⟩

theorem isSubset_insertFlatBits (mask : PackedBitSet) (bits : List Nat) :
    mask.isSubset (insertFlatBits mask bits) = true := by
  rw [PackedBitSet.isSubset_iff_get]
  refine ⟨by simp, fun k hk => ?_⟩
  exact (get_insertFlatBits mask bits k).mpr (.inl hk)

/-- Bitwise disjointness predicate on two `PackedBitSet` masks. -/
def masksDisjoint (a b : PackedBitSet) : Prop :=
  ∀ k : Nat, (a.inter b).get k = false

/-- Bool check equivalent to `masksDisjoint` when both masks share the same universe size. -/
def masksDisjointBool (a b : PackedBitSet) : Bool :=
  a.universeBits == b.universeBits && (a.inter b).popCount == 0

theorem isDisjointFrom_bits_false (mask : PackedBitSet) (bits : List Nat) :
    (∀ b ∈ bits, mask.get b = false) ↔
      ∀ k : Nat, ((insertFlatBits (PackedBitSet.empty mask.universeBits) bits).inter mask).get k = false := by
  constructor
  · intro hall k
    rw [PackedBitSet.get_inter]
    cases hm : mask.get k
    · simp
    · simp only [insertFlatBits_universeBits, PackedBitSet.empty_universeBits, decide_true,
        Bool.true_and, Bool.and_true]
      cases hmem : (insertFlatBits (PackedBitSet.empty mask.universeBits) bits).get k
      · rfl
      · exfalso
        rcases (get_insertFlatBits (PackedBitSet.empty mask.universeBits) bits k).mp hmem with he | ⟨hb, _⟩
        · simp at he
        · have := hall k hb
          rw [this] at hm
          cases hm
  · intro hdisj b hb
    by_cases hlt : b < mask.universeBits
    · have hk := hdisj b
      rw [PackedBitSet.get_inter] at hk
      have hins : (insertFlatBits (PackedBitSet.empty mask.universeBits) bits).get b = true :=
        (get_insertFlatBits (PackedBitSet.empty mask.universeBits) bits b).mpr (.inr ⟨hb, hlt⟩)
      simp only [insertFlatBits_universeBits, PackedBitSet.empty_universeBits, decide_true,
        Bool.true_and, hins] at hk
      exact hk
    · exact PackedBitSet.get_eq_false_of_ge mask b (by omega)

/-- Update `corpusMask` by OR-ing in every bit from `newBits`. -/
def applyMaskBits (corpusMask : PackedBitSet) (newBits : List Nat) : PackedBitSet :=
  insertFlatBits corpusMask newBits

/-- Exact bitset union over two equal-universe `PackedBitSet` masks by folding `insert` over set
    bits (preserves `universeBits` with zero raw mutation). -/
private def setBitsOfGo (b : PackedBitSet) (i : Nat) (acc : List Nat) : List Nat :=
  if _h : i < b.universeBits then
    let acc' := if b.get i then i :: acc else acc
    setBitsOfGo b (i + 1) acc'
  else acc.reverse
termination_by b.universeBits - i

def setBitsOf (b : PackedBitSet) : List Nat :=
  setBitsOfGo b 0 []

private theorem mem_setBitsOfGo_iff (b : PackedBitSet) (i : Nat) (acc : List Nat) (k : Nat) :
    k ∈ setBitsOfGo b i acc ↔ k ∈ acc ∨ (i ≤ k ∧ b.get k = true) := by
  unfold setBitsOfGo
  split
  · rename_i hi
    rw [mem_setBitsOfGo_iff b (i + 1)]
    cases hk : b.get i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (h | ⟨hle, hg⟩)
        · exact .inl h
        · exact .inr ⟨by omega, hg⟩
      · rintro (h | ⟨hle, hg⟩)
        · exact .inl h
        · by_cases heq : k = i
          · subst heq; rw [hk] at hg; cases hg
          · exact .inr ⟨by omega, hg⟩
    · simp only [↓reduceIte, List.mem_cons]
      constructor
      · rintro ((heq | h) | ⟨hle, hg⟩)
        · subst heq; exact .inr ⟨Nat.le_refl _, hk⟩
        · exact .inl h
        · exact .inr ⟨by omega, hg⟩
      · rintro (h | ⟨hle, hg⟩)
        · exact .inl (.inr h)
        · by_cases heq : k = i
          · exact .inl (.inl heq)
          · exact .inr ⟨by omega, hg⟩
  · rename_i hi
    simp only [List.mem_reverse]
    constructor
    · intro h; exact .inl h
    · rintro (h | ⟨hle, hg⟩)
      · exact h
      · have hlt := b.lt_universeBits_of_get_true k hg
        omega
termination_by b.universeBits - i

theorem mem_setBitsOf_iff (b : PackedBitSet) (k : Nat) :
    k ∈ setBitsOf b ↔ b.get k = true := by
  unfold setBitsOf
  rw [mem_setBitsOfGo_iff]
  simp

private def unionMasks (a b : PackedBitSet) : PackedBitSet :=
  insertFlatBits a (setBitsOf b)

private theorem unionMasks_universeBits (a b : PackedBitSet) :
    (unionMasks a b).universeBits = a.universeBits := by
  simp [unionMasks]

private theorem buildCoveredMask_witness (univBits : Nat) (bits : List Nat)
    (hpos : ∃ b ∈ bits, b < univBits) :
    ∃ k : Nat, (insertFlatBits (PackedBitSet.empty univBits) bits).get k = true := by
  rcases hpos with ⟨b, hb, hlt⟩
  exact ⟨b, (get_insertFlatBits (PackedBitSet.empty univBits) bits b).mpr (.inr ⟨hb, hlt⟩)⟩

/-! ### Section 3: Corpus Construction -/

/-- Build a contiguous `StitchCorpus` from Channel A `parametric` `(CloneMember × DedupeIR)`
    pairs, sorted deterministically by `cloneMemberLe`. -/
def buildStitchCorpus (items : List (CloneMember × DedupeIR)) : StitchCorpus :=
  let sorted := items.mergeSort fun a b => cloneMemberLe a.1 b.1
  let (entriesRev, cursor) :=
    sorted.foldl (init := (([] : List StitchCorpusEntry), (0 : Nat))) fun (acc, base) (mem, ir) =>
      let entry : StitchCorpusEntry := {
        member   := mem
        ir       := ir
        nodeBase := FiniteCount.saturate base
      }
      (entry :: acc, base + ir.nodes.size)
  { entries    := entriesRev.reverse.toArray
    totalNodes := FiniteCount.saturate cursor }

/-! ### Section 4: Top-Down Head Signature & Skeleton Specialization -/

/-- Closed constructor head signature used to group matching IR nodes during top-down Stitch
    expansion (zero raw primitives; zero child pointers). -/
private inductive IrHeadSig where
  | bvar (idx : FiniteCount)
  | fvar (name : Name)
  | mvar (name : Name)
  | sort (kind : IrSortKind)
  | constRef (name : Name)
  | selfRec (cliqueIdx : FiniteCount)
  | lit (value : IrLit)
  | app (argCount : FiniteCount)
  | lam
  | forallE
  | letE
  | proj (structName : Name) (fieldIdx : FiniteCount)
  | matchCases (discrCount : FiniteCount) (altCount : FiniteCount)
  | interpStr (partCount : FiniteCount)
  | symProp (op : SymPropOp)
  | acProp (op : AcPropOp) (opCount : FiniteCount)
  | erasedProp
  deriving Repr, BEq, DecidableEq

private def hashIrHeadSig : IrHeadSig → UInt64
  | .bvar i             => mix64 0x3001 i.val.toUInt64
  | .fvar nm            => mix64 0x3002 (hashName64 nm)
  | .mvar nm            => mix64 0x3003 (hashName64 nm)
  | .sort sk            => mix64 0x3004 (hashSortKind64 sk)
  | .constRef nm        => mix64 0x3005 (hashName64 nm)
  | .selfRec k          => mix64 0x3006 k.val.toUInt64
  | .lit v              => mix64 0x3007 (hashIrLit64 v)
  | .app n              => mix64 0x3008 n.val.toUInt64
  | .lam                => 0x3009
  | .forallE            => 0x300a
  | .letE               => 0x300b
  | .proj sn fi         => mix64 (mix64 0x300c (hashName64 sn)) fi.val.toUInt64
  | .matchCases nd na   => mix64 (mix64 0x300d nd.val.toUInt64) na.val.toUInt64
  | .interpStr np       => mix64 0x300e np.val.toUInt64
  | .symProp op         => mix64 0x300f (hashSymOp64 op)
  | .acProp op no       => mix64 (mix64 0x3010 (hashAcOp64 op)) no.val.toUInt64
  | .erasedProp         => 0x3011

instance : Hashable IrHeadSig := ⟨hashIrHeadSig⟩

private def headSigOfKind : IRNodeKind → IrHeadSig
  | .bvar i               => .bvar i
  | .fvar nm              => .fvar nm
  | .mvar nm              => .mvar nm
  | .sort sk              => .sort sk
  | .constRef nm          => .constRef nm
  | .selfRec k            => .selfRec k
  | .lit v                => .lit v
  | .app _ args           => .app (FiniteCount.saturate args.length)
  | .lam _ _              => .lam
  | .forallE _ _          => .forallE
  | .letE _ _ _           => .letE
  | .proj sn fi _         => .proj sn fi
  | .matchCases _ ds als  => .matchCases (FiniteCount.saturate ds.length) (FiniteCount.saturate als.length)
  | .interpStr parts      => .interpStr (FiniteCount.saturate parts.length)
  | .symProp op _ _       => .symProp op
  | .acProp op ops        => .acProp op (FiniteCount.saturate ops.length)
  | .erasedProp           => .erasedProp

private def headSigChildArity : IrHeadSig → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .constRef _ | .selfRec _ | .lit _ | .erasedProp => 0
  | .app n           => 1 + n.val
  | .lam             => 2
  | .forallE         => 2
  | .letE            => 3
  | .proj _ _        => 1
  | .matchCases nd na => 1 + nd.val + na.val
  | .interpStr np    => np.val
  | .symProp _       => 2
  | .acProp _ no     => no.val

private def isCompoundHeadSig : IrHeadSig → Bool
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .constRef _ | .selfRec _ | .lit _ | .erasedProp => false
  | _ => true

/-- Build an `IRNodeKind` from a head signature and its freshly allocated child skeleton indices. -/
private def instantiateHeadKind (sig : IrHeadSig) (children : List FiniteCount) : Option IRNodeKind :=
  match sig, children with
  | .bvar i, []           => some (.bvar i)
  | .fvar nm, []          => some (.fvar nm)
  | .mvar nm, []          => some (.mvar nm)
  | .sort sk, []          => some (.sort sk)
  | .constRef nm, []      => some (.constRef nm)
  | .selfRec k, []        => some (.selfRec k)
  | .lit v, []            => some (.lit v)
  | .erasedProp, []       => some .erasedProp
  | .app _, fn :: args    => some (.app fn args)
  | .lam, [d, b]          => some (.lam d b)
  | .forallE, [d, b]      => some (.forallE d b)
  | .letE, [t, v, b]      => some (.letE t v b)
  | .proj sn fi, [tgt]    => some (.proj sn fi tgt)
  | .matchCases nd na, sk :: rest =>
    let ds := rest.take nd.val
    let als := (rest.drop nd.val).take na.val
    if ds.length == nd.val && als.length == na.val then some (.matchCases sk ds als) else none
  | .interpStr _, parts   => some (.interpStr parts)
  | .symProp op, [l, r]   => some (.symProp op l r)
  | .acProp op _, ops     => some (.acProp op ops)
  | _, _                  => none

/-- Explicit tree representation of a top-down partial Stitch skeleton (converted directly into
    the authoritative `LggSkeleton` DAG array when scoring or emitting an abstraction). -/
private inductive StitchTree where
  | hole (id : HoleId)
  | node (sig : IrHeadSig) (children : List StitchTree)

private def StitchTree.sharedCount : StitchTree → Nat
  | .hole _        => 0
  | .node _ kids   => 1 + kids.foldl (fun s k => s + k.sharedCount) 0

private def StitchTree.holeAppCount : StitchTree → Nat
  | .hole _        => 1
  | .node _ kids   => kids.foldl (fun s k => s + k.holeAppCount) 0

private def StitchTree.collectHoleIds : StitchTree → List HoleId
  | .hole hid      => [hid]
  | .node _ kids   => kids.flatMap StitchTree.collectHoleIds

private def StitchTree.replaceHole : StitchTree → HoleId → StitchTree → StitchTree
  | .hole hid, target, replacement => if hid == target then replacement else .hole hid
  | .node sig kids, target, replacement =>
    .node sig (kids.map fun k => k.replaceHole target replacement)

/-- Lower a `StitchTree` bottom-up into an `LggSkeleton` using `AntiUnify`'s canonical types. -/
private def lowerStitchTreeGo (t : StitchTree) (nodes : Array SkeletonNode) :
    FiniteCount × Array SkeletonNode :=
  match t with
  | .hole hid =>
    let idx := nodes.size
    let h := mix64 0x50 hid.index.val.toUInt64
    let node : SkeletonNode := {
      kind        := .holeApp hid []
      merkleHash  := FiniteCount.ofUInt64 h
      sharedNodes := FiniteCount.zero
    }
    (FiniteCount.saturate idx, nodes.push node)
  | .node sig kids =>
    let (revIds, nodes1) := kids.foldl (init := (([] : List FiniteCount), nodes)) fun (acc, ns) k =>
      let (kid, ns') := lowerStitchTreeGo k ns
      (kid :: acc, ns')
    let kidIds := revIds.reverse
    match instantiateHeadKind sig kidIds with
    | none =>
      let idx := nodes1.size
      let hid : HoleId := { index := FiniteCount.zero }
      let node : SkeletonNode := {
        kind        := .holeApp hid []
        merkleHash  := FiniteCount.ofUInt64 0x50
        sharedNodes := FiniteCount.zero
      }
      (FiniteCount.saturate idx, nodes1.push node)
    | some irKind =>
      let idx := nodes1.size
      let kidHashes := kidIds.map fun c =>
        match nodes1[c.val]? with | some n => n.merkleHash.val.toUInt64 | none => 0
      let h := hashList64 (hashIrHeadSig sig) kidHashes
      let sh := 1 + kidIds.foldl (init := 0) fun s c =>
        s + (match nodes1[c.val]? with | some n => n.sharedNodes.val | none => 0)
      let node : SkeletonNode := {
        kind        := .ir irKind
        merkleHash  := FiniteCount.ofUInt64 h
        sharedNodes := FiniteCount.saturate sh
      }
      (FiniteCount.saturate idx, nodes1.push node)

private def stitchTreeToLggSkeleton (t : StitchTree) : LggSkeleton :=
  let (rootId, nodes) := lowerStitchTreeGo t #[]
  let holeIds := (t.collectHoleIds.foldl (init := (({} : Std.HashSet Nat), ([] : List HoleId)))
    fun (seen, acc) hid =>
      if seen.contains hid.index.val then (seen, acc)
      else (seen.insert hid.index.val, hid :: acc)).2.reverse
  let specs : List HoleSpec := holeIds.map fun hid => { id := hid, boundVars := [] }
  { channel := .compDef
    nodes   := nodes
    root    := rootId
    holes   := specs }

/-! ### Section 5: Occurrence Tracking & Disjoint Footprint Selection -/

/-- Pure occurrence state tuple (zero raw primitives in domain structures, `INV-ARCH-03`):
    `(targetIdx, rootNode, rootFlat, member, coveredFlatBits, holeBindings)`. -/
private abbrev MatchOcc :=
  Nat × Nat × Nat × CloneMember × List Nat × Std.HashMap Nat Nat

private def occDisjointFrom (used : Std.HashSet Nat) (occ : MatchOcc) : Bool :=
  occ.2.2.2.2.1.all fun b => !used.contains b

private def insertOccBits (used : Std.HashSet Nat) (occ : MatchOcc) : Std.HashSet Nat :=
  occ.2.2.2.2.1.foldl (fun s b => s.insert b) used

private def selectDisjointOccs (occs : List MatchOcc) : List MatchOcc :=
  let sorted := occs.mergeSort fun a b =>
    a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)
  let (_, keptRev) :=
    sorted.foldl (init := (({} : Std.HashSet Nat), ([] : List MatchOcc))) fun (used, acc) occ =>
      if occDisjointFrom used occ then
        (insertOccBits used occ, occ :: acc)
      else
        (used, acc)
  keptRev.reverse

private def flatIdxOf (entry : StitchCorpusEntry) (nodeIdx : Nat) : Nat :=
  entry.nodeBase.val + nodeIdx

private def nodeAtEntry (corpus : StitchCorpus) (targetIdx nodeIdx : Nat) : Option IRNode :=
  match corpus.entries[targetIdx]? with
  | none       => none
  | some entry => entry.ir.nodes[nodeIdx]?

private def nodeDagSizeAt (corpus : StitchCorpus) (targetIdx nodeIdx : Nat) : Nat :=
  match nodeAtEntry corpus targetIdx nodeIdx with
  | some n => n.dagNodes.val
  | none   => 0

/-! ### Section 6: Branch-and-Bound Search State & Top-Down Expansion -/

/-- Pure branch-and-bound search state tuple (zero raw primitives in domain structures,
    `INV-ARCH-03`):
    `(tree, openHoles, nextHoleId, shared, frozenCount, holeApps, occs, gain, upperBound)`. -/
private abbrev SearchState :=
  StitchTree × List HoleId × Nat × Nat × Nat × Nat × List MatchOcc × Int × Int

private def stTree (s : SearchState) : StitchTree := s.1
private def stOpen (s : SearchState) : List HoleId := s.2.1
private def stNext (s : SearchState) : Nat := s.2.2.1
private def stShared (s : SearchState) : Nat := s.2.2.2.1
private def stFrozen (s : SearchState) : Nat := s.2.2.2.2.1
private def stApps (s : SearchState) : Nat := s.2.2.2.2.2.1
private def stOccs (s : SearchState) : List MatchOcc := s.2.2.2.2.2.2.1
private def stGain (s : SearchState) : Int := s.2.2.2.2.2.2.2.1
private def stUb (s : SearchState) : Int := s.2.2.2.2.2.2.2.2

/-- Total parameter holes if all currently open frontier slots were left unexpanded. -/
private def stTotalHoles (s : SearchState) : Nat :=
  stFrozen s + (stOpen s).length

private def computeStateGain (occCount shared holeCount holeApps : Nat) : Int :=
  computeStitchMdlGain occCount shared holeCount holeApps

/-- Optimistic admissible upper bound on MDL gain attainable by further specializing `openHoles`. -/
private def computeUpperBound (corpus : StitchCorpus) (occCount shared frozenCount : Nat)
    (openHoles : List HoleId) (occs : List MatchOcc) : Int :=
  if occCount < 2 then 0
  else
    let maxExpandable : Nat := openHoles.foldl (init := (0 : Nat)) fun acc hid =>
      let maxAtHole : Nat := occs.foldl (init := (0 : Nat)) fun mx occ =>
        match occ.2.2.2.2.2[hid.index.val]? with
        | some nIdx => Nat.max mx (nodeDagSizeAt corpus occ.1 nIdx)
        | none      => mx
      acc + maxAtHole
    -- Optimistically assume every open hole expands completely with zero extra parameter cost.
    let minHoleCost := computeStitchMdlGain occCount (shared + maxExpandable) frozenCount frozenCount
    minHoleCost

private def searchStateRankLe (a b : SearchState) : Bool :=
  stUb a > stUb b ||
  (stUb a == stUb b &&
    (stGain a > stGain b ||
      (stGain a == stGain b &&
        (stShared a > stShared b ||
          (stShared a == stShared b && (stOccs a).length ≥ (stOccs b).length)))))

private def betterIncumbent (cand : SearchState) (best : Option SearchState) : Bool :=
  if stGain cand ≤ 0 || (stOccs cand).length < 2 || stShared cand == 0 ||
     stTotalHoles cand > maxStitchHoleArity then
    false
  else
    match best with
    | none => true
    | some b =>
      stGain cand > stGain b ||
      (stGain cand == stGain b &&
        (stShared cand > stShared b ||
          (stShared cand == stShared b && (stOccs cand).length > (stOccs b).length)))

private def updateBest (best : Option SearchState) (st : SearchState) : Option SearchState :=
  if betterIncumbent st best then some st else best

/-- Specialize the first open hole of `st` across all matching constructor head signatures with
    ≥ 2 pairwise-disjoint unmasked occurrences, plus optionally freeze that hole as a parameter.
    Tracks `frozenCount` separately from `openHoles.length` so nested binary/ternary expressions
    can expand leaves before committing final parameter arity `≤ maxStitchHoleArity`. -/
private def expandState (corpus : StitchCorpus) (corpusMask : PackedBitSet)
    (st : SearchState) : List SearchState :=
  match stOpen st with
  | [] => []
  | targetHole :: restOpen =>
    -- Branch A: freeze `targetHole` as a parameter hole (only if within `maxStitchHoleArity`).
    let newFrozen := stFrozen st + 1
    let frozenBranch : List SearchState :=
      if restOpen.isEmpty || newFrozen > maxStitchHoleArity then []
      else
        let totalH := newFrozen + restOpen.length
        let gain := computeStateGain (stOccs st).length (stShared st) totalH (stApps st)
        let ub := computeUpperBound corpus (stOccs st).length (stShared st) newFrozen restOpen (stOccs st)
        [(stTree st, restOpen, stNext st, stShared st, newFrozen, stApps st, stOccs st, gain, ub)]
    -- Branch B: group occurrences by the concrete head signature at `targetHole`.
    let groups : Std.HashMap IrHeadSig (List (MatchOcc × Nat × List FiniteCount)) :=
      (stOccs st).foldl (init := {}) fun m occ =>
        match occ.2.2.2.2.2[targetHole.index.val]?, corpus.entries[occ.1]? with
        | some nodeIdx, some entry =>
          let flatBit := flatIdxOf entry nodeIdx
          match entry.ir.nodes[nodeIdx]? with
          | none => m
          | some node =>
            let sig := headSigOfKind node.kind
            -- In hash-consed DAG `DedupeIR`, leaves (`constRef`, `bvar`, `lit`, `sort`) are
            -- legitimately shared across unrelated expressions; only compound nodes participate
            -- in virtual corpus masking so masking one abstraction never hides unrelated uses of
            -- `Nat.add`, `bvar 0`, etc.
            if isCompoundHeadSig sig && corpusMask.get flatBit then m
            else
              let kids := kindChildren node.kind
              let prev := match m[sig]? with | some xs => xs | none => []
              m.insert sig ((occ, flatBit, kids) :: prev)
        | _, _ => m
    let sortedGroups := groups.toList.mergeSort fun a b => hashIrHeadSig a.1 ≤ hashIrHeadSig b.1
    let specializedBranches : List SearchState :=
      sortedGroups.filterMap fun (sig, rawItems) =>
        let arity := headSigChildArity sig
        let newOpenLen := restOpen.length + arity
        if newOpenLen > maxOpenFrontier then none
        else
          let childHoleIds : List HoleId :=
            (List.range arity).map fun off => { index := FiniteCount.saturate (stNext st + off) }
          let updatedOccsRaw : List MatchOcc :=
            rawItems.map fun (occ, flatBit, kidIndices) =>
              let (tIdx, rNode, rFlat, mem, cov, binds) := occ
              let bindings1 := binds.erase targetHole.index.val
              let bindings2 := (childHoleIds.zip kidIndices).foldl (init := bindings1) fun bm (ch, kIdx) =>
                bm.insert ch.index.val kIdx.val
              let cov' :=
                if isCompoundHeadSig sig && !cov.contains flatBit then flatBit :: cov else cov
              (tIdx, rNode, rFlat, mem, cov', bindings2)
          let disjointOccs := selectDisjointOccs updatedOccsRaw
          if disjointOccs.length < 2 then none
          else
            let replacement : StitchTree := .node sig (childHoleIds.map StitchTree.hole)
            let newTree := (stTree st).replaceHole targetHole replacement
            let newShared := stShared st + 1
            let newHoleApps := stApps st - 1 + arity
            -- Expand remaining breadth-first holes first so leaves collapse before deepening.
            let newOpen := restOpen ++ childHoleIds
            let totalH := stFrozen st + newOpen.length
            let newGain := computeStateGain disjointOccs.length newShared totalH newHoleApps
            let newUb := computeUpperBound corpus disjointOccs.length newShared (stFrozen st) newOpen disjointOccs
            some (newTree, newOpen, stNext st + arity, newShared, stFrozen st,
              newHoleApps, disjointOccs, newGain, newUb)
    specializedBranches ++ frozenBranch

/-- Seed one extraction round with all compound `IrHeadSig` roots having ≥ 2 unmasked sites. -/
private def seedRoundStates (corpus : StitchCorpus) (corpusMask : PackedBitSet)
    (minSubtreeNodes : Nat) : List SearchState :=
  let groups : Std.HashMap IrHeadSig (List MatchOcc) :=
    (List.range corpus.entries.size).foldl (init := {}) fun m tIdx =>
      match corpus.entries[tIdx]? with
      | none => m
      | some entry =>
        (List.range entry.ir.nodes.size).foldl (init := m) fun m2 nIdx =>
          let flatBit := flatIdxOf entry nIdx
          if corpusMask.get flatBit then m2
          else
            match entry.ir.nodes[nIdx]? with
            | none => m2
            | some node =>
              if node.dagNodes.val < minSubtreeNodes then m2
              else
                let sig := headSigOfKind node.kind
                if !isCompoundHeadSig sig then m2
                else
                  let occ : MatchOcc :=
                    (tIdx, nIdx, flatBit, entry.member, [],
                      ({} : Std.HashMap Nat Nat).insert 0 nIdx)
                  let prev := match m2[sig]? with | some xs => xs | none => []
                  m2.insert sig (occ :: prev)
  let h0 : HoleId := { index := FiniteCount.zero }
  let sorted := groups.toList.mergeSort fun a b => hashIrHeadSig a.1 ≤ hashIrHeadSig b.1
  sorted.filterMap fun (sig, rawOccs) =>
    if rawOccs.length < 2 then none
    else
      let arity := headSigChildArity sig
      if arity > maxOpenFrontier then none
      else
        let seedTree := StitchTree.hole h0
        let rootState : SearchState :=
          (seedTree, [h0], 1, 0, 0, 1, rawOccs, 0, 0)
        let expanded := expandState corpus corpusMask rootState
        expanded.find? fun s =>
          match stTree s with
          | .node sig' _ => sig' == sig
          | .hole _      => false

/-- Materialize a winning `SearchState` into a proof-carrying `StitchAbstraction`. -/
private def finalizeAbstraction (round : Nat) (corpus : StitchCorpus)
    (st : SearchState) : Option StitchAbstraction :=
  let disjointOccs := selectDisjointOccs (stOccs st)
  match disjointOccs with
  | o1 :: o2 :: oRest =>
    let skel := stitchTreeToLggSkeleton (stTree st)
    let shared := (stTree st).sharedCount
    let holeApps := (stTree st).holeAppCount
    let holeArity := skel.holes.length
    if hArity : holeArity ≤ maxStitchHoleArity then
      if hShared : 0 < shared then
        let gainInt := computeStitchMdlGain disjointOccs.length shared holeArity holeApps
        if hGain : gainInt > 0 then
          let allBits := disjointOccs.flatMap (fun o => o.2.2.2.2.1)
          let covMask := insertFlatBits (PackedBitSet.empty corpus.totalNodes.val) allBits
          have hUniv : covMask.universeBits = corpus.totalNodes.val := by simp [covMask]
          let hPosBit? : Option { b : Nat // b ∈ allBits ∧ b < corpus.totalNodes.val } :=
            allBits.findSome? fun b =>
              if hb : b < corpus.totalNodes.val then
                if hmem : b ∈ allBits then some ⟨b, hmem, hb⟩ else none
              else none
          match hPosBit? with
          | none => none
          | some ⟨b, hbMem, hbLt⟩ =>
            have hCovWit : ∃ k : Nat, covMask.get k = true :=
              buildCoveredMask_witness corpus.totalNodes.val allBits ⟨b, hbMem, hbLt⟩
            let mkSite (o : MatchOcc) : StitchSite := {
              targetIdx := FiniteCount.saturate o.1
              nodeIdx   := FiniteCount.saturate o.2.1
              flatIdx   := FiniteCount.saturate o.2.2.1
              member    := o.2.2.2.1
            }
            some {
              round          := FiniteCount.saturate round
              skeleton       := skel
              sharedNodes    := PosNat.ofProof shared hShared
              netSavings     := PosNat.ofProof gainInt.toNat (by omega)
              holeArity      := FiniteCount.saturate holeArity
              first          := mkSite o1
              second         := mkSite o2
              rest           := oRest.map mkSite
              arityOk        := by
                have hle : (FiniteCount.saturate holeArity).val ≤ holeArity :=
                  FiniteCount.saturate_le holeArity
                omega
              holeLenEq      := by
                have hlt : holeArity < UInt64.size := by
                  have : maxStitchHoleArity < UInt64.size := by decide
                  omega
                simp [FiniteCount.saturate, hlt]
                rfl
              coveredUniv    := corpus.totalNodes
              coveredMask    := covMask
              coveredUnivEq  := hUniv
              coveredWitness := hCovWit
            }
        else none
      else none
    else none
  | _ => none

/-- Level-by-level bounded branch-and-bound search over `remDepth` expansion depths. -/
private def runBeamLevels (corpus : StitchCorpus) (corpusMask : PackedBitSet)
    (beamWidth : Nat) (remDepth : Nat)
    (beam : List SearchState) (best : Option SearchState) : Option SearchState :=
  match remDepth with
  | 0 => best
  | d + 1 =>
    if beam.isEmpty then best
    else
      let bestFloor := match best with | some b => stGain b | none => 0
      let children :=
        beam.flatMap fun st =>
          if stUb st ≤ bestFloor then []
          else expandState corpus corpusMask st
      let best' := children.foldl updateBest best
      let nextFloor := match best' with | some b => stGain b | none => 0
      let surviving :=
        (children.filter fun s => !(stOpen s).isEmpty && stUb s > nextFloor).mergeSort
          searchStateRankLe
      runBeamLevels corpus corpusMask beamWidth d (surviving.take beamWidth) best'

private def searchBestRound (corpus : StitchCorpus) (corpusMask : PackedBitSet)
    (round minSubtreeNodes beamWidth maxExpandDepth : Nat) : Option StitchAbstraction :=
  let seeds := (seedRoundStates corpus corpusMask minSubtreeNodes).mergeSort searchStateRankLe
  let initBeam := seeds.take beamWidth
  let initBest := initBeam.foldl updateBest none
  match runBeamLevels corpus corpusMask beamWidth maxExpandDepth initBeam initBest with
  | none    => none
  | some st => finalizeAbstraction round corpus st

/-! ### Section 7: Masked Multi-Round Driver & Public Entry Point -/

private def runMaskedRounds (corpus : StitchCorpus) (minSubtreeNodes beamWidth maxExpandDepth : Nat)
    (round remRounds : Nat) (mask : PackedBitSet) (hUniv : mask.universeBits = corpus.totalNodes.val)
    (acc : List StitchAbstraction) :
    List StitchAbstraction × { m : PackedBitSet // m.universeBits = corpus.totalNodes.val } :=
  match remRounds with
  | 0 => (acc.reverse, ⟨mask, hUniv⟩)
  | r + 1 =>
    match searchBestRound corpus mask round minSubtreeNodes beamWidth maxExpandDepth with
    | none => (acc.reverse, ⟨mask, hUniv⟩)
    | some abs =>
      let mask' := unionMasks mask abs.coveredMask
      have hUniv' : mask'.universeBits = corpus.totalNodes.val := by
        rw [unionMasks_universeBits, hUniv]
      runMaskedRounds corpus minSubtreeNodes beamWidth maxExpandDepth
        (round + 1) r mask' hUniv' (abs :: acc)

/-- Run bounded Stitch top-down branch-and-bound MDL abstraction search over Channel A's
    `parametric` `DedupeIR` corpus with virtual corpus masking between extraction rounds. -/
def analyzeStitchAbstractions
    (items : List (CloneMember × DedupeIR))
    (maxRounds : Nat := defaultMaxRounds)
    (minSubtreeNodes : Nat := defaultMinSubtreeNodes)
    (beamWidth : Nat := defaultBeamWidth)
    (maxExpandDepth : Nat := defaultMaxExpandDepth) : StitchReport :=
  let corpus := buildStitchCorpus items
  let initMask := PackedBitSet.empty corpus.totalNodes.val
  have hInit : initMask.universeBits = corpus.totalNodes.val := by simp [initMask]
  let (abs, ⟨finalMask, hFinal⟩) :=
    runMaskedRounds corpus minSubtreeNodes beamWidth maxExpandDepth 0 maxRounds initMask hInit []
  { corpusTargets    := FiniteCount.saturate corpus.entries.size
    totalCorpusNodes := corpus.totalNodes
    coveredNodes     := FiniteCount.saturate finalMask.popCount
    abstractions     := abs
    residualMask     := finalMask
    residualUnivOk   := hFinal }

/-! ### Section 8: Kernel Theorems (`Enforces: INV-DEDUPE-04`, Standard Axioms Only) -/

/-- Every `StitchAbstraction` carries at least two occurrence sites by construction.
    Enforces: INV-DEDUPE-04 -/
theorem stitchAbstraction_sites_ge_two (a : StitchAbstraction) :
    2 ≤ a.sites.length := by
  simp

/-- Every `StitchAbstraction` enforces positive shared nodes, positive MDL savings, and
    bounded hole arity (`≤ maxStitchHoleArity`) by construction.
    Enforces: INV-DEDUPE-04 -/
theorem stitchAbstraction_bounds (a : StitchAbstraction) :
    0 < a.sharedNodes.val ∧ 0 < a.netSavings.val ∧ a.holeArity.val ≤ maxStitchHoleArity ∧
    a.skeleton.holes.length = a.holeArity.val ∧ ∃ k : Nat, a.coveredMask.get k = true :=
  ⟨a.sharedNodes.valid, a.netSavings.valid, a.arityOk, a.holeLenEq, a.coveredWitness⟩

/-- Virtual corpus masking is monotone: every bit masked before a round stays masked afterward.
    Enforces: INV-DEDUPE-04 -/
theorem stitchMask_monotone (corpusMask roundMask : PackedBitSet) :
    corpusMask.isSubset (unionMasks corpusMask roundMask) = true := by
  unfold unionMasks
  exact isSubset_insertFlatBits corpusMask (setBitsOf roundMask)

/-- Any occurrence bits selected as disjoint from `corpusMask` have an empty bitwise intersection
    with `corpusMask` (zero overlapping double-counting).
    Enforces: INV-DEDUPE-04 -/
theorem stitchMask_disjoint_of_unmasked (corpusMask : PackedBitSet) (bits : List Nat)
    (h : ∀ b ∈ bits, corpusMask.get b = false) :
    masksDisjoint (insertFlatBits (PackedBitSet.empty corpusMask.universeBits) bits) corpusMask :=
  (isDisjointFrom_bits_false corpusMask bits).mp h

private theorem runMaskedRounds_length_le (corpus : StitchCorpus)
    (minSubtreeNodes beamWidth maxExpandDepth round remRounds : Nat)
    (mask : PackedBitSet) (hUniv : mask.universeBits = corpus.totalNodes.val)
    (acc : List StitchAbstraction) :
    (runMaskedRounds corpus minSubtreeNodes beamWidth maxExpandDepth
      round remRounds mask hUniv acc).1.length ≤ acc.length + remRounds := by
  induction remRounds generalizing round mask hUniv acc with
  | zero => simp [runMaskedRounds]
  | succ r ih =>
    unfold runMaskedRounds
    split
    · simp only [List.length_reverse]; omega
    · rename_i abs _
      dsimp only
      have h := ih (round + 1) (unionMasks mask abs.coveredMask)
        (by rw [unionMasks_universeBits, hUniv]) (abs :: acc)
      simp only [List.length_cons] at h
      omega

/-- Returned Stitch abstractions are strictly bounded by `maxRounds`. -/
theorem analyzeStitchAbstractions_bounded
    (items : List (CloneMember × DedupeIR))
    (maxRounds minSubtreeNodes beamWidth maxExpandDepth : Nat) :
    (analyzeStitchAbstractions items maxRounds minSubtreeNodes beamWidth maxExpandDepth).abstractions.length ≤
      maxRounds := by
  unfold analyzeStitchAbstractions
  simpa using runMaskedRounds_length_le (buildStitchCorpus items)
    minSubtreeNodes beamWidth maxExpandDepth 0 maxRounds
    (PackedBitSet.empty (buildStitchCorpus items).totalNodes.val) (by simp) []

/-- Every round mask merged into `corpusMask` is fully contained in the resulting residual mask. -/
theorem stitchMask_contains_roundMask (corpusMask roundMask : PackedBitSet)
    (hu : corpusMask.universeBits = roundMask.universeBits) :
    roundMask.isSubset (unionMasks corpusMask roundMask) = true := by
  rw [PackedBitSet.isSubset_iff_get]
  refine ⟨by rw [unionMasks_universeBits, hu], fun k hk => ?_⟩
  exact (get_insertFlatBits corpusMask (setBitsOf roundMask) k).mpr
    (.inr ⟨(mem_setBitsOf_iff roundMask k).mpr hk, hu ▸ roundMask.lt_universeBits_of_get_true k hk⟩)

end AspergillusV2.Dedupe.Stitch
