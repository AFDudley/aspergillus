import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv

/-!
  Engine 2: Sub-linear Stage-1 retrieval and linear-time higher-order pattern anti-unification
  (`AspergillusV2.Dedupe.AntiUnify`), plus the single authoritative `DedupeIR` domain types
  shared across `AspergillusV2.Dedupe`.

  Algorithm (Baumgartner, Kutsia, Levy, and Villaret 2017):
  - **Stage 1 (O(N) candidate bucketing):** Indexes each `parametric` `DedupeIR` target by
    `(targetKind, hasSelfRec, topMatchedInductive?, bag of depth-3 Merkle hashes)` via a
    deterministic inverted index (skipping overly ubiquitous hashes above `maxPostingSize`),
    retrieving candidate pairs with exact multiset Jaccard `≥ 1/3` (`3 * inter ≥ union`, zero
    floating point) and deterministic per-target candidate caps.
  - **Stage 2 (linear-time higher-order pattern anti-unification):** Walks candidate DAG pairs
    in lockstep with a memo table for total DAG nodes and a deterministic bijection
    `(lhsNode, rhsNode, scopeDepth) ↦ HoleId`. Matching heads recurse structurally; disagreeing
    subterms produce a higher-order pattern hole `?hᵢ(bv₁, …, bvₘ)` parameterized strictly by
    distinct locally bound de Bruijn indices (sorted ascending). Terminates well-foundedly on
    `lIdx + rIdx` (zero fuel, zero `partial`).
  - **Exact Stitch MDL filtering & clustering:** Retains abstractions with `0 < sharedNodes`,
    `0 < netSavings` (witnessed by `PosNat`), `holeArity ≤ maxHoleArity` (`5`), per-hole bound
    variable arity `≤ maxHoleArity`, and `2 * sharedNodes ≥ maxMemberNodes`. Merges matching
    skeletons into multi-instance `MdlCluster`s and greedily deduplicates overlapping members in
    deterministic `(netSavings desc, sharedNodes desc, instances desc, member asc, skelKey asc)`
    order.

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel,
    zero `!`/`getD`/`headD`/`getLastD`/`getDM`/`panic*`/`outOfBounds`, zero raw primitives in
    any `structure` or `inductive` field outside `AspergillusV2.Types.Values.*`,
    standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AspergillusV2.Dedupe.AntiUnify

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv

/-! ### Section 1: Authoritative `DedupeIR` Closed Domain Types (Zero Raw Primitives) -/

/-- Strict disjoint channel partition preventing mixed-world ranking starvation by construction. -/
inductive DedupeChannel where
  | compDef
  | theoremSpec
  | proofBloat
  | typeLattice
  | cstBlock
  deriving Repr, BEq, DecidableEq

namespace DedupeChannel

def all : List DedupeChannel := [
  .compDef,
  .theoremSpec,
  .proofBloat,
  .typeLattice,
  .cstBlock
]

def code : DedupeChannel → NonEmptyText
  | .compDef     => NonEmptyText.ofLiteral "compDef"
  | .theoremSpec => NonEmptyText.ofLiteral "theoremSpec"
  | .proofBloat  => NonEmptyText.ofLiteral "proofBloat"
  | .typeLattice => NonEmptyText.ofLiteral "typeLattice"
  | .cstBlock    => NonEmptyText.ofLiteral "cstBlock"

@[simp] theorem mem_all (c : DedupeChannel) : c ∈ all := by
  cases c <;> simp [all]

theorem all_nodup : all.Nodup := by decide

theorem code_injective (a b : DedupeChannel) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

end DedupeChannel

/-- Lowering precision view: `exact` for Engine 1 blocking checks, `parametric` for MDL search. -/
inductive LoweringMode where
  | exact
  | parametric
  deriving Repr, BEq, DecidableEq

/-- Closed associative-commutative logical connective for Di Cosmo theorem canonicalization. -/
inductive AcPropOp where
  | conj
  | disj
  deriving Repr, BEq, DecidableEq

/-- Closed symmetric binary proposition head (`Eq`, `Ne`, `Iff`) for deterministic orientation. -/
inductive SymPropOp where
  | eq
  | ne
  | iff
  deriving Repr, BEq, DecidableEq

/-- Closed canonical sort tag preserving `Prop` vs `Type` distinction while erasing universes. -/
inductive IrSortKind where
  | prop
  | typeSort
  deriving Repr, BEq, DecidableEq

/-- Closed canonical literal value (zero raw primitives). -/
inductive IrLit where
  | natLit (val : FiniteCount)
  | strLit (val : NonEmptyText)
  | emptyStrLit
  deriving Repr, BEq, DecidableEq

/-- Closed operation tag of a hash-consed `IRNode`. Child references are `FiniteCount` indices
    into `DedupeIR.nodes`. -/
inductive IRNodeKind where
  | bvar (idx : FiniteCount)
  | fvar (name : Name)
  | mvar (name : Name)
  | sort (kind : IrSortKind)
  | constRef (name : Name)
  | selfRec (cliqueIdx : FiniteCount)
  | lit (value : IrLit)
  | app (fn : FiniteCount) (args : List FiniteCount)
  | lam (dom : FiniteCount) (body : FiniteCount)
  | forallE (dom : FiniteCount) (body : FiniteCount)
  | letE (ty : FiniteCount) (val : FiniteCount) (body : FiniteCount)
  | proj (structName : Name) (fieldIdx : FiniteCount) (target : FiniteCount)
  | matchCases (skeleton : FiniteCount) (discrs : List FiniteCount) (alts : List FiniteCount)
  | interpStr (parts : List FiniteCount)
  | symProp (op : SymPropOp) (lhs : FiniteCount) (rhs : FiniteCount)
  | acProp (op : AcPropOp) (operands : List FiniteCount)
  | erasedProp
  deriving Repr, BEq, DecidableEq

/-- One hash-consed DAG node in `DedupeIR`, carrying its 64-bit Merkle hash (`FiniteCount`)
    and exact deduplicated DAG node count (`PosNat`). -/
structure IRNode where
  kind       : IRNodeKind
  merkleHash : FiniteCount
  dagNodes   : PosNat
  deriving Repr, BEq, DecidableEq

/-- Canonical hash-consed, DAG-memoized intermediate representation for one declaration. -/
structure DedupeIR where
  channel : DedupeChannel
  mode    : LoweringMode
  nodes   : Array IRNode
  root    : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- One declaration belonging to an exact- or near-miss-clone group. -/
structure CloneMember where
  declName   : NonEmptyText
  moduleName : NonEmptyText
  deriving Repr, BEq, DecidableEq

/-! ### Section 2: Closed Anti-Unification & MDL Cluster Types (Zero Raw Primitives) -/

/-- Maximum permitted hole arity for an extracted `LggSkeleton` (both number of distinct pattern
    holes and bound variables captured per hole). -/
def maxHoleArity : Nat := 5

/-- Closed self-recursion classification used in Stage-1 candidate bucketing. -/
inductive SelfRecFlag where
  | nonRecursive
  | selfRecursive
  deriving Repr, BEq, DecidableEq

/-- Closed tag for the top-level matched inductive type of a `DedupeIR` (zero `Option`). -/
inductive MatchedInductiveTag where
  | absent
  | named (indName : Name)
  deriving Repr, BEq, DecidableEq

/-- Origin category of a `parametric` `DedupeIR` target scanned by Engine 2. -/
inductive TargetKind where
  | compDef
  | localRecLoop
  | theoremSpec
  deriving Repr, BEq, DecidableEq

/-- One `parametric` `DedupeIR` target indexed for Stage-1 retrieval and Stage-2 anti-unification. -/
structure AntiUnifyTarget where
  member     : CloneMember
  targetKind : TargetKind
  ir         : DedupeIR
  selfRec    : SelfRecFlag
  topInduct  : MatchedInductiveTag
  deriving Repr, BEq, DecidableEq

/-- Closed identifier for a higher-order pattern hole `?hᵢ` in an `LggSkeleton`. -/
structure HoleId where
  index : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Specification of one pattern hole `?hᵢ(bv₁, …, bvₘ)` parameterized strictly by distinct
    locally bound de Bruijn indices (sorted ascending). -/
structure HoleSpec where
  id        : HoleId
  boundVars : List FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Concrete subterm bound to a pattern hole at one call-site instance, together with the
    distinct locally bound de Bruijn indices captured by the hole. -/
structure HoleBinding where
  holeId    : HoleId
  boundVars : List FiniteCount
  irNodes   : Array IRNode
  subRoot   : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Closed operation tag for a node in an `LggSkeleton`: either a shared `IRNodeKind` (whose
    child indices point into `LggSkeleton.nodes`) or a pattern hole application `?hᵢ(bv₁, …, bvₘ)`. -/
inductive SkeletonNodeKind where
  | ir (kind : IRNodeKind)
  | holeApp (holeId : HoleId) (boundArgs : List FiniteCount)
  deriving Repr, BEq, DecidableEq

/-- One hash-consed node inside an `LggSkeleton`. `sharedNodes` counts non-hole skeleton nodes
    using the exact same tree-weighted DAG metric as `IRNode.dagNodes`. -/
structure SkeletonNode where
  kind        : SkeletonNodeKind
  merkleHash  : FiniteCount
  sharedNodes : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Least general generalization (anti-unifier) skeleton produced by Stage-2 higher-order pattern
    anti-unification over two `parametric` `DedupeIR` DAGs. -/
structure LggSkeleton where
  channel : DedupeChannel
  nodes   : Array SkeletonNode
  root    : FiniteCount
  holes   : List HoleSpec
  deriving Repr, BEq, DecidableEq

@[simp] theorem LggSkeleton.holeArity_eq (s : LggSkeleton) :
    s.holes.length = s.holes.length := rfl

/-- One concrete declaration instance matching an `LggSkeleton`. -/
structure CallSiteInstance where
  member      : CloneMember
  memberNodes : PosNat
  bindings    : List HoleBinding
  deriving Repr, BEq, DecidableEq

/-- Proof-carrying Engine 2 near-miss clone cluster accepted by exact Stitch MDL gain:
    - `first`, `second`, `rest` guarantee ≥ 2 instances by construction.
    - `arityOk` guarantees `skeleton.holes.length ≤ maxHoleArity` (`5`) by construction.
    - `sharedNodes : PosNat` witnesses strictly positive shared skeleton nodes.
    - `netSavings : PosNat` witnesses strictly positive exact Stitch MDL savings. -/
structure MdlCluster where
  channel        : DedupeChannel
  targetKind     : TargetKind
  skeleton       : LggSkeleton
  sharedNodes    : PosNat
  maxMemberNodes : PosNat
  netSavings     : PosNat
  first          : CallSiteInstance
  second         : CallSiteInstance
  rest           : List CallSiteInstance
  arityOk        : skeleton.holes.length ≤ maxHoleArity
  deriving Repr, DecidableEq

namespace MdlCluster

/-- All call-site instances belonging to `c` (always length ≥ 2 by construction). -/
def instances (c : MdlCluster) : List CallSiteInstance :=
  c.first :: c.second :: c.rest

@[simp] theorem instances_eq (c : MdlCluster) :
    c.instances = c.first :: c.second :: c.rest := rfl

@[simp] theorem instances_length_eq (c : MdlCluster) :
    c.instances.length = 2 + c.rest.length := by
  simp [instances]; omega

instance : BEq MdlCluster := ⟨fun a b => decide (a = b)⟩

end MdlCluster

/-- Output summary of Engine 2 (`analyzeNearMissClones`), keeping retrieval diagnostics separate
    from accepted proof-carrying `MdlCluster`s. -/
structure AntiUnifyReport where
  scannedTargets : FiniteCount
  candidatePairs : FiniteCount
  clusters       : List MdlCluster
  deriving Repr, BEq, DecidableEq

/-! ### Section 3: Hashing & `IRNode` Helpers (Zero Raw Primitives) -/

def mix64 (h v : UInt64) : UInt64 :=
  (h ^^^ v) * 0x9e3779b97f4a7c15 + 0xbf58476d1ce4e5b9

def hashName64 : Name → UInt64
  | .anonymous => 0x517cc1b727220a95
  | .str p s   => mix64 (mix64 (hashName64 p) 0x11) (hash s)
  | .num p n   => mix64 (mix64 (hashName64 p) 0x22) n.toUInt64

def hashList64 (init : UInt64) (xs : List UInt64) : UInt64 :=
  xs.foldl mix64 init

def hashIrLit64 : IrLit → UInt64
  | .natLit v    => mix64 0x101 v.val.toUInt64
  | .strLit s    => mix64 0x102 (hash s.raw)
  | .emptyStrLit => 0x103

def hashSymOp64 : SymPropOp → UInt64
  | .eq  => 0x201
  | .ne  => 0x202
  | .iff => 0x203

def hashAcOp64 : AcPropOp → UInt64
  | .conj => 0x301
  | .disj => 0x302

def hashSortKind64 : IrSortKind → UInt64
  | .prop     => 0x401
  | .typeSort => 0x402

def nodeHashAt (nodes : Array IRNode) (idx : FiniteCount) : UInt64 :=
  match nodes[idx.val]? with
  | some n => n.merkleHash.val.toUInt64
  | none   => 0

def nodeDagAt (nodes : Array IRNode) (idx : FiniteCount) : Nat :=
  match nodes[idx.val]? with
  | some n => n.dagNodes.val
  | none   => 1

def irRootDagNodes (ir : DedupeIR) : PosNat :=
  match ir.nodes[ir.root.val]? with
  | some n => n.dagNodes
  | none   => PosNat.one

private def hashKindTag : IRNodeKind → UInt64
  | .bvar i               => mix64 0x01 i.val.toUInt64
  | .fvar nm              => mix64 0x02 (hashName64 nm)
  | .mvar nm              => mix64 0x03 (hashName64 nm)
  | .sort sk              => mix64 0x04 (hashSortKind64 sk)
  | .constRef nm          => mix64 0x05 (hashName64 nm)
  | .selfRec k            => mix64 0x06 k.val.toUInt64
  | .lit v                => mix64 0x07 (hashIrLit64 v)
  | .app _ args           => mix64 0x08 args.length.toUInt64
  | .lam _ _              => 0x09
  | .forallE _ _          => 0x0a
  | .letE _ _ _           => 0x0b
  | .proj sn idx _        => mix64 (mix64 0x0c (hashName64 sn)) idx.val.toUInt64
  | .matchCases _ ds als  => mix64 (mix64 0x0d ds.length.toUInt64) als.length.toUInt64
  | .interpStr parts      => mix64 0x0e parts.length.toUInt64
  | .symProp op _ _       => mix64 0x0f (hashSymOp64 op)
  | .acProp op ops        => mix64 (mix64 0x10 (hashAcOp64 op)) ops.length.toUInt64
  | .erasedProp           => 0x11

private def kindChildren : IRNodeKind → List FiniteCount
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .constRef _ | .selfRec _ | .lit _ | .erasedProp => []
  | .app fn args          => fn :: args
  | .lam d b              => [d, b]
  | .forallE d b          => [d, b]
  | .letE t v b           => [t, v, b]
  | .proj _ _ tgt         => [tgt]
  | .matchCases sk ds als => sk :: ds ++ als
  | .interpStr parts      => parts
  | .symProp _ l r        => [l, r]
  | .acProp _ ops         => ops

private def skelNodeHashAt (nodes : Array SkeletonNode) (idx : FiniteCount) : UInt64 :=
  match nodes[idx.val]? with
  | some n => n.merkleHash.val.toUInt64
  | none   => 0

private def skelNodeSharedAt (nodes : Array SkeletonNode) (idx : FiniteCount) : Nat :=
  match nodes[idx.val]? with
  | some n => n.sharedNodes.val
  | none   => 0

private def computeSkelKindHash (nodes : Array SkeletonNode) : SkeletonNodeKind → UInt64
  | .holeApp hid bvs =>
    hashList64 (mix64 0x50 hid.index.val.toUInt64) (bvs.map (·.val.toUInt64))
  | .ir k =>
    match k with
    | .bvar i               => mix64 0x01 i.val.toUInt64
    | .fvar nm              => mix64 0x02 (hashName64 nm)
    | .mvar nm              => mix64 0x03 (hashName64 nm)
    | .sort sk              => mix64 0x04 (hashSortKind64 sk)
    | .constRef nm          => mix64 0x05 (hashName64 nm)
    | .selfRec c            => mix64 0x06 c.val.toUInt64
    | .lit v                => mix64 0x07 (hashIrLit64 v)
    | .app fn args          => hashList64 (mix64 0x08 (skelNodeHashAt nodes fn)) (args.map (skelNodeHashAt nodes))
    | .lam d b              => mix64 (mix64 0x09 (skelNodeHashAt nodes d)) (skelNodeHashAt nodes b)
    | .forallE d b          => mix64 (mix64 0x0a (skelNodeHashAt nodes d)) (skelNodeHashAt nodes b)
    | .letE t v b           => mix64 (mix64 (mix64 0x0b (skelNodeHashAt nodes t)) (skelNodeHashAt nodes v)) (skelNodeHashAt nodes b)
    | .proj sn idx tgt      => mix64 (mix64 (mix64 0x0c (hashName64 sn)) idx.val.toUInt64) (skelNodeHashAt nodes tgt)
    | .matchCases sk ds als =>
      let h1 := hashList64 (mix64 0x0d (skelNodeHashAt nodes sk)) (ds.map (skelNodeHashAt nodes))
      hashList64 (mix64 h1 0xd0) (als.map (skelNodeHashAt nodes))
    | .interpStr parts      => hashList64 0x0e (parts.map (skelNodeHashAt nodes))
    | .symProp op l r       => mix64 (mix64 (mix64 0x0f (hashSymOp64 op)) (skelNodeHashAt nodes l)) (skelNodeHashAt nodes r)
    | .acProp op ops        => hashList64 (mix64 0x10 (hashAcOp64 op)) (ops.map (skelNodeHashAt nodes))
    | .erasedProp           => 0x11

private def computeSkelKindShared (nodes : Array SkeletonNode) : SkeletonNodeKind → Nat
  | .holeApp _ _ => 0
  | .ir k =>
    match k with
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .constRef _ | .selfRec _ | .lit _ | .erasedProp => 1
    | .app fn args          => 1 + skelNodeSharedAt nodes fn + args.foldl (fun s c => s + skelNodeSharedAt nodes c) 0
    | .lam d b              => 1 + skelNodeSharedAt nodes d + skelNodeSharedAt nodes b
    | .forallE d b          => 1 + skelNodeSharedAt nodes d + skelNodeSharedAt nodes b
    | .letE t v b           => 1 + skelNodeSharedAt nodes t + skelNodeSharedAt nodes v + skelNodeSharedAt nodes b
    | .proj _ _ tgt         => 1 + skelNodeSharedAt nodes tgt
    | .matchCases sk ds als =>
      1 + skelNodeSharedAt nodes sk +
      ds.foldl (fun s c => s + skelNodeSharedAt nodes c) 0 +
      als.foldl (fun s c => s + skelNodeSharedAt nodes c) 0
    | .interpStr parts      => 1 + parts.foldl (fun s c => s + skelNodeSharedAt nodes c) 0
    | .symProp _ l r        => 1 + skelNodeSharedAt nodes l + skelNodeSharedAt nodes r
    | .acProp _ ops         => 1 + ops.foldl (fun s c => s + skelNodeSharedAt nodes c) 0

private def hashSkelNodeKind : SkeletonNodeKind → UInt64
  | .holeApp hid bvs =>
    hashList64 (mix64 0x2050 hid.index.val.toUInt64) (bvs.map (·.val.toUInt64))
  | .ir k =>
    match k with
    | .bvar i               => mix64 0x2001 i.val.toUInt64
    | .fvar nm              => mix64 0x2002 (hashName64 nm)
    | .mvar nm              => mix64 0x2003 (hashName64 nm)
    | .sort sk              => mix64 0x2004 (hashSortKind64 sk)
    | .constRef nm          => mix64 0x2005 (hashName64 nm)
    | .selfRec c            => mix64 0x2006 c.val.toUInt64
    | .lit v                => mix64 0x2007 (hashIrLit64 v)
    | .app fn args          => hashList64 (mix64 0x2008 fn.val.toUInt64) (args.map (·.val.toUInt64))
    | .lam d b              => mix64 (mix64 0x2009 d.val.toUInt64) b.val.toUInt64
    | .forallE d b          => mix64 (mix64 0x200a d.val.toUInt64) b.val.toUInt64
    | .letE t v b           => mix64 (mix64 (mix64 0x200b t.val.toUInt64) v.val.toUInt64) b.val.toUInt64
    | .proj sn idx tgt      => mix64 (mix64 (mix64 0x200c (hashName64 sn)) idx.val.toUInt64) tgt.val.toUInt64
    | .matchCases sk ds als =>
      let h1 := hashList64 (mix64 0x200d sk.val.toUInt64) (ds.map (·.val.toUInt64))
      hashList64 (mix64 h1 0xd2) (als.map (·.val.toUInt64))
    | .interpStr parts      => hashList64 0x200e (parts.map (·.val.toUInt64))
    | .symProp op l r       => mix64 (mix64 (mix64 0x200f (hashSymOp64 op)) l.val.toUInt64) r.val.toUInt64
    | .acProp op ops        => hashList64 (mix64 0x2010 (hashAcOp64 op)) (ops.map (·.val.toUInt64))
    | .erasedProp           => 0x2011

instance : Hashable SkeletonNodeKind := ⟨hashSkelNodeKind⟩

private def renderSkelCanonicalNode (nodes : Array SkeletonNode) (idx : Nat) : String :=
  match nodes[idx]? with
  | none => "!"
  | some node =>
    let ch (c : FiniteCount) : String :=
      if _h : c.val < idx then renderSkelCanonicalNode nodes c.val else "!"
    let chList (cs : List FiniteCount) : String :=
      ",".intercalate (cs.map ch)
    let nmKey (nm : Name) : String :=
      let s := nm.toString
      s!"{s.length}:{s}"
    match node.kind with
    | .holeApp hid bvs =>
      let bs := ",".intercalate (bvs.map fun b => toString b.val)
      s!"(?{hid.index.val}[{bs}])"
    | .ir k =>
      match k with
      | .bvar i               => s!"b{i.val}"
      | .fvar nm              => s!"f:{nmKey nm}"
      | .mvar nm              => s!"m:{nmKey nm}"
      | .sort .prop           => "P"
      | .sort .typeSort       => "T"
      | .constRef nm          => s!"c:{nmKey nm}"
      | .selfRec c            => s!"μ{c.val}"
      | .lit (.natLit v)      => s!"n:{v.val}"
      | .lit (.strLit s)      => s!"s:{s.raw.length}:{s.raw}"
      | .lit .emptyStrLit     => "s:0:"
      | .app fn args          => s!"({ch fn} {chList args})"
      | .lam d b              => s!"(λ:{ch d}.{ch b})"
      | .forallE d b          => s!"(∀:{ch d}.{ch b})"
      | .letE t v b           => s!"(let:{ch t}={ch v}.{ch b})"
      | .proj sn fi tgt       => s!"(p:{nmKey sn}.{fi.val} {ch tgt})"
      | .matchCases sk ds als => s!"(M:{ch sk}[{chList ds}][{chList als}])"
      | .interpStr parts      => s!"(I:[{chList parts}])"
      | .symProp .eq l r      => s!"(={ch l},{ch r})"
      | .symProp .ne l r      => s!"(≠{ch l},{ch r})"
      | .symProp .iff l r     => s!"(↔{ch l},{ch r})"
      | .acProp .conj ops     => s!"(∧[{chList ops}])"
      | .acProp .disj ops     => s!"(∨[{chList ops}])"
      | .erasedProp           => "∅"
termination_by idx

/-- Canonical structural key of an `LggSkeleton`, used for deterministic exact clustering and
    tie-breaking. -/
def renderSkeletonKey (skel : LggSkeleton) : String :=
  renderSkelCanonicalNode skel.nodes skel.root.val

/-- Shared non-hole DAG node count of `skel` (exact same tree-weighted metric as `irRootDagNodes`). -/
def skeletonSharedNodes (skel : LggSkeleton) : Nat :=
  match skel.nodes[skel.root.val]? with
  | some n => n.sharedNodes.val
  | none   => 0

/-- Count total pattern hole application sites across reachable skeleton nodes. -/
private def countHoleAppsGo (nodes : Array SkeletonNode) (idx : Nat) : Nat :=
  match nodes[idx]? with
  | none => 0
  | some n =>
    let childSum (cs : List FiniteCount) : Nat :=
      cs.foldl (init := 0) fun acc c =>
        if _h : c.val < idx then acc + countHoleAppsGo nodes c.val else acc
    match n.kind with
    | .holeApp _ _ => 1
    | .ir k        => childSum (kindChildren k)
termination_by idx

/-- Count total pattern hole application sites in `skel`. -/
def skeletonHoleAppCount (skel : LggSkeleton) : Nat :=
  countHoleAppsGo skel.nodes skel.root.val

/-! ### Section 4: Stage 1 — Sub-Linear O(N) Bucketing & Multiset Jaccard ≥ 1/3 -/

/-- Default cap on candidate partners retrieved per target in Stage 1. -/
def defaultMaxCandidatesPerTarget : Nat := 24

/-- Default skip threshold on ultra-common depth-3 hash posting lists in Stage 1. -/
def defaultMaxPostingListSize : Nat := 96

/-- Bucket size threshold below which every pair inside a bucket is checked for Jaccard ≥ 1/3
    without dropping pairs due to posting-list capping. -/
def defaultSmallBucketExhaustiveLimit : Nat := 48

/-- Minimum `parametricIR` DAG node count required to participate in Engine 2 search. -/
def defaultMinTargetNodes : Nat := 8

/-- Default maximum number of ranked `MdlCluster`s returned by `analyzeNearMissClones`. -/
def defaultMaxClusters : Nat := 50

/-- Compute depth-3 Merkle hash bag over all nodes in `ir.nodes` (O(|nodes|) bottom-up pass).
    Returns sorted `(hash, multiplicity)` entries along with total multiplicity weight. -/
private def computeDepth3HashBag (ir : DedupeIR) : List (UInt64 × Nat) × Nat :=
  let n := ir.nodes.size
  -- Bottom-up arrays for depths 0, 1, 2, 3.
  let (_, _, _, d3) :=
    (List.range n).foldl
      (init := (Array.mkEmpty n, Array.mkEmpty n, Array.mkEmpty n, Array.mkEmpty n))
      fun (a0, a1, a2, a3) i =>
        match ir.nodes[i]? with
        | none => (a0.push 0, a1.push 0, a2.push 0, a3.push 0)
        | some node =>
          let tagH := hashKindTag node.kind
          let kids := kindChildren node.kind
          let stepFrom (prev : Array UInt64) : UInt64 :=
            kids.foldl (init := tagH) fun acc c =>
              let ch := match prev[c.val]? with | some h => h | none => 0
              mix64 acc ch
          (a0.push tagH, a1.push (stepFrom a0), a2.push (stepFrom a1), a3.push (stepFrom a2))
  let counts : Std.HashMap UInt64 Nat :=
    d3.foldl (init := {}) fun m h =>
      let prev := match m[h]? with | some c => c | none => 0
      m.insert h (prev + 1)
  let sorted := counts.toList.mergeSort fun a b => a.1 ≤ b.1
  (sorted, d3.size)

/-- Exact multiset Jaccard ≥ 1/3 check (`3 * inter ≥ union`, zero floating point) over two
    hash-sorted `(hash, multiplicity)` bags. -/
private def bagJaccardGeOneThirdGo : List (UInt64 × Nat) → List (UInt64 × Nat) → Nat → Nat
  | [], _, inter => inter
  | _, [], inter => inter
  | (ha, ca) :: ra, (hb, cb) :: rb, inter =>
    if ha == hb then bagJaccardGeOneThirdGo ra rb (inter + Nat.min ca cb)
    else if ha < hb then bagJaccardGeOneThirdGo ra ((hb, cb) :: rb) inter
    else bagJaccardGeOneThirdGo ((ha, ca) :: ra) rb inter

def bagJaccardGeOneThird (bagA : List (UInt64 × Nat)) (totalA : Nat)
    (bagB : List (UInt64 × Nat)) (totalB : Nat) : Bool :=
  let inter := bagJaccardGeOneThirdGo bagA bagB 0
  let union := totalA + totalB - inter
  0 < union && 3 * inter ≥ union

private def targetKindKey : TargetKind → String
  | .compDef      => "A"
  | .localRecLoop => "L"
  | .theoremSpec  => "B"

private def bucketKeyStr (t : AntiUnifyTarget) : String :=
  let recTag := match t.selfRec with | .nonRecursive => "0" | .selfRecursive => "1"
  let indTag := match t.topInduct with | .absent => "_" | .named nm => nm.toString
  s!"{targetKindKey t.targetKind}|{recTag}|{indTag}"

private def targetSortLe (a b : AntiUnifyTarget) : Bool :=
  a.member.moduleName.raw < b.member.moduleName.raw ||
  (a.member.moduleName.raw == b.member.moduleName.raw &&
    (a.member.declName.raw < b.member.declName.raw ||
      (a.member.declName.raw == b.member.declName.raw &&
        targetKindKey a.targetKind ≤ targetKindKey b.targetKind)))

/-- Stage-1 deterministic candidate pair retrieval over pre-sorted targets. Returns sorted,
    deduplicated pairs `(i, j)` with `i < j`. -/
private def retrieveCandidatePairs
    (targets : Array AntiUnifyTarget)
    (bags : Array (List (UInt64 × Nat) × Nat))
    (maxCandidatesPerTarget : Nat)
    (maxPostingListSize : Nat)
    (smallBucketLimit : Nat) : List (Nat × Nat) :=
  -- Group target indices deterministically by `(targetKind, hasSelfRec, topMatchedInductive?)`.
  let buckets : Std.HashMap String (List Nat) :=
    (List.range targets.size).foldl (init := {}) fun m idx =>
      match targets[idx]? with
      | none => m
      | some t =>
        let k := bucketKeyStr t
        let prev := match m[k]? with | some xs => xs | none => []
        m.insert k (idx :: prev)
  let bucketList := buckets.toList.mergeSort fun a b => a.1 ≤ b.1
  let rawPairs : List (Nat × Nat) :=
    bucketList.flatMap fun (_, revIdxs) =>
      let idxs := revIdxs.reverse
      if idxs.length < 2 then []
      else if idxs.length ≤ smallBucketExhaustiveLimit idxs.length smallBucketLimit then
        -- Small bucket: check all pairs directly via exact multiset Jaccard ≥ 1/3.
        idxs.flatMap fun i =>
          idxs.filterMap fun j =>
            if i < j then
              match bags[i]?, bags[j]? with
              | some (ba, ta), some (bb, tb) =>
                if bagJaccardGeOneThird ba ta bb tb then some (i, j) else none
              | _, _ => none
            else none
      else
        -- Large bucket: O(N) inverted index over depth-3 Merkle hashes with deterministic caps.
        let inv : Std.HashMap UInt64 (List Nat) :=
          idxs.foldl (init := {}) fun m i =>
            match bags[i]? with
            | none => m
            | some (bag, _) =>
              bag.foldl (init := m) fun m2 (h, _) =>
                let prev := match m2[h]? with | some xs => xs | none => []
                m2.insert h (i :: prev)
        let seenPairs : Std.HashMap (Nat × Nat) Unit :=
          idxs.foldl (init := {}) fun acc i =>
            match bags[i]? with
            | none => acc
            | some (bag, _) =>
              let hits : Std.HashMap Nat Nat :=
                bag.foldl (init := {}) fun hm (h, _) =>
                  match inv[h]? with
                  | none => hm
                  | some plist =>
                    if plist.length < 2 || plist.length > maxPostingListSize then hm
                    else
                      plist.foldl (init := hm) fun hm2 j =>
                        if i == j then hm2
                        else
                          let prev := match hm2[j]? with | some c => c | none => 0
                          hm2.insert j (prev + 1)
              let topPartners :=
                (hits.toList.mergeSort fun a b =>
                  a.2 > b.2 || (a.2 == b.2 && a.1 ≤ b.1)).take maxCandidatesPerTarget
              topPartners.foldl (init := acc) fun acc2 (j, _) =>
                let lo := Nat.min i j
                let hi := Nat.max i j
                if lo == hi then acc2
                else if acc2.contains (lo, hi) then acc2
                else
                  match bags[lo]?, bags[hi]? with
                  | some (ba, tla), some (bb, thb) =>
                    if bagJaccardGeOneThird ba tla bb thb then acc2.insert (lo, hi) ()
                    else acc2
                  | _, _ => acc2
        seenPairs.toList.map (·.1)
  rawPairs.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
where
  smallBucketExhaustiveLimit (_len lim : Nat) : Nat := lim

/-! ### Section 5: Stage 2 — Linear-Time Higher-Order Pattern Anti-Unification -/

/-- Collect distinct loose locally bound de Bruijn indices (`< scopeDepth`) referenced in `ir.nodes`
    rooted at `idx`, returning them sorted ascending and duplicate-free.
    Terminates strictly on `idx` (zero fuel). -/
private def collectLooseLocalBVarsGo (nodes : Array IRNode) (idx localDepth scopeDepth : Nat)
    (acc : Std.HashSet Nat) : Std.HashSet Nat :=
  match nodes[idx]? with
  | none => acc
  | some node =>
    let visitChild (c : FiniteCount) (d : Nat) (s : Std.HashSet Nat) : Std.HashSet Nat :=
      if _h : c.val < idx then collectLooseLocalBVarsGo nodes c.val d scopeDepth s else s
    let visitList (cs : List FiniteCount) (d : Nat) (s : Std.HashSet Nat) : Std.HashSet Nat :=
      cs.foldl (init := s) fun s2 c => visitChild c d s2
    match node.kind with
    | .bvar k =>
      if localDepth ≤ k.val && k.val - localDepth < scopeDepth then
        acc.insert (k.val - localDepth)
      else acc
    | .fvar _ | .mvar _ | .sort _ | .constRef _ | .selfRec _ | .lit _ | .erasedProp => acc
    | .app fn args          => visitList args localDepth (visitChild fn localDepth acc)
    | .lam d b              => visitChild b (localDepth + 1) (visitChild d localDepth acc)
    | .forallE d b          => visitChild b (localDepth + 1) (visitChild d localDepth acc)
    | .letE t v b           =>
      visitChild b (localDepth + 1) (visitChild v localDepth (visitChild t localDepth acc))
    | .proj _ _ tgt         => visitChild tgt localDepth acc
    | .matchCases sk ds als =>
      visitList als localDepth (visitList ds localDepth (visitChild sk localDepth acc))
    | .interpStr parts      => visitList parts localDepth acc
    | .symProp _ l r        => visitChild r localDepth (visitChild l localDepth acc)
    | .acProp _ ops         => visitList ops localDepth acc
termination_by idx

private def collectSharedBoundVars (lhsNodes rhsNodes : Array IRNode)
    (lIdx rIdx scopeDepth : Nat) : List FiniteCount :=
  if scopeDepth == 0 then []
  else
    let s1 := collectLooseLocalBVarsGo lhsNodes lIdx 0 scopeDepth {}
    let s2 := collectLooseLocalBVarsGo rhsNodes rIdx 0 scopeDepth s1
    (s2.toList.mergeSort fun a b => a ≤ b).map FiniteCount.saturate

/-- Pure state threaded through Stage-2 higher-order pattern anti-unification:
    - `nodes`: hash-consed `SkeletonNode` array
    - `kindTable`: hash-cons deduplication table for `SkeletonNodeKind`
    - `pairMemo`: `(lIdx, rIdx, scopeDepth) ↦ skelNodeId` (guarantees linear-time DAG traversal)
    - `holeMemo`: deterministic bijection `(lIdx, rIdx, scopeDepth) ↦ HoleId`
    - `holesRev`: reversed list of `HoleSpec`s in creation order
    - `lhsBindsRev` / `rhsBindsRev`: reversed call-site `HoleBinding`s matching `holesRev` -/
private abbrev AuState :=
  Array SkeletonNode ×
  Std.HashMap SkeletonNodeKind Nat ×
  Std.HashMap (Nat × Nat × Nat) Nat ×
  Std.HashMap (Nat × Nat × Nat) HoleId ×
  List HoleSpec ×
  List HoleBinding ×
  List HoleBinding

private def initAuState : AuState :=
  (#[], {}, {}, {}, [], [], [])

private def auHolesRev (st : AuState) : List HoleSpec :=
  st.2.2.2.2.1

private def auInsertMemo (key : Nat × Nat × Nat) (res : FiniteCount × AuState) :
    FiniteCount × AuState :=
  let (sid, (n1, k1, pm1, hm1, hr1, lr1, rr1)) := res
  (sid, (n1, k1, pm1.insert key sid.val, hm1, hr1, lr1, rr1))

private def internSkelNode (st : AuState) (kind : SkeletonNodeKind) : FiniteCount × AuState :=
  let (nodes, ktbl, pmemo, hmemo, hrev, lrev, rrev) := st
  match ktbl[kind]? with
  | some idx => (FiniteCount.saturate idx, st)
  | none =>
    let idx := nodes.size
    let h := computeSkelKindHash nodes kind
    let sh := computeSkelKindShared nodes kind
    let node : SkeletonNode := {
      kind        := kind
      merkleHash  := FiniteCount.ofUInt64 h
      sharedNodes := FiniteCount.saturate sh
    }
    (FiniteCount.saturate idx,
      (nodes.push node, ktbl.insert kind idx, pmemo, hmemo, hrev, lrev, rrev))

private def recordHole (lhsNodes rhsNodes : Array IRNode) (lIdx rIdx scopeDepth : Nat)
    (st : AuState) : FiniteCount × AuState :=
  let (nodes, ktbl, pmemo, hmemo, hrev, lrev, rrev) := st
  let key := (lIdx, rIdx, scopeDepth)
  let bvars := collectSharedBoundVars lhsNodes rhsNodes lIdx rIdx scopeDepth
  match hmemo[key]? with
  | some hid =>
    let (sid, st1) := internSkelNode st (.holeApp hid bvars)
    let (n1, k1, pm1, hm1, hr1, lr1, rr1) := st1
    (sid, (n1, k1, pm1.insert key sid.val, hm1, hr1, lr1, rr1))
  | none =>
    let hid : HoleId := { index := FiniteCount.saturate hrev.length }
    let spec : HoleSpec := { id := hid, boundVars := bvars }
    let lBind : HoleBinding := {
      holeId    := hid
      boundVars := bvars
      irNodes   := lhsNodes
      subRoot   := FiniteCount.saturate lIdx
    }
    let rBind : HoleBinding := {
      holeId    := hid
      boundVars := bvars
      irNodes   := rhsNodes
      subRoot   := FiniteCount.saturate rIdx
    }
    let st0 : AuState :=
      (nodes, ktbl, pmemo, hmemo.insert key hid, spec :: hrev, lBind :: lrev, rBind :: rrev)
    let (sid, st1) := internSkelNode st0 (.holeApp hid bvars)
    let (n1, k1, pm1, hm1, hr1, lr1, rr1) := st1
    (sid, (n1, k1, pm1.insert key sid.val, hm1, hr1, lr1, rr1))

private def appArgsHash (nodes : Array IRNode) (idx : FiniteCount) : Option UInt64 :=
  match nodes[idx.val]? with
  | some n =>
    match n.kind with
    | .app _ args => some (hashList64 (mix64 0x99 args.length.toUInt64) (args.map (nodeHashAt nodes)))
    | _           => none
  | none => none

/-- Deterministically align two equal-length AC operand lists (`And`/`Or`) independent of how
    hash-sorting permuted sibling predicates:
    1. Pair exact matches (equal `merkleHash`), ordered deterministically by `merkleHash`.
    2. Pair remaining `.app` operands sharing identical argument hashes (e.g. `P a` with `Q a`),
       ordered deterministically by argument hash.
    3. Zip any leftovers in order.
    Falls back to `xs.zip ys` immediately in O(|xs|) when positions already agree on hashes
    (preserving `antiUnify_self_no_holes`). -/
private def alignAcOperands (lhsNodes rhsNodes : Array IRNode)
    (xs ys : List FiniteCount) : List (FiniteCount × FiniteCount) :=
  if xs == ys && (xs.zip ys).all fun (x, y) => nodeHashAt lhsNodes x == nodeHashAt rhsNodes y then
    xs.zip ys
  else
    -- Pass 1: exact hash matches.
    let (exactRev, remX1Rev, ys1) :=
      xs.foldl (init := (([] : List (FiniteCount × FiniteCount)), ([] : List FiniteCount), ys))
        fun (matched, rx, yAvail) x =>
          let hx := nodeHashAt lhsNodes x
          match yAvail.findIdx? fun y => nodeHashAt rhsNodes y == hx with
          | some idx =>
            let y := match yAvail[idx]? with | some y' => y' | none => x
            ((x, y) :: matched, rx, yAvail.eraseIdx idx)
          | none =>
            (matched, x :: rx, yAvail)
    let exactSorted := exactRev.mergeSort fun a b => nodeHashAt lhsNodes a.1 ≤ nodeHashAt lhsNodes b.1
    -- Pass 2: `.app` operands sharing identical argument hashes (e.g., `predA x` with `predB x`).
    let (argMatchRev, remX2Rev, ys2) :=
      remX1Rev.reverse.foldl
        (init := (([] : List (FiniteCount × FiniteCount)), ([] : List FiniteCount), ys1))
        fun (matched, rx, yAvail) x =>
          match appArgsHash lhsNodes x with
          | none => (matched, x :: rx, yAvail)
          | some ah =>
            match yAvail.findIdx? fun y => appArgsHash rhsNodes y == some ah with
            | some idx =>
              let y := match yAvail[idx]? with | some y' => y' | none => x
              ((x, y) :: matched, rx, yAvail.eraseIdx idx)
            | none =>
              (matched, x :: rx, yAvail)
    let argSorted := argMatchRev.mergeSort fun a b =>
      let ha := match appArgsHash lhsNodes a.1 with | some h => h | none => 0
      let hb := match appArgsHash lhsNodes b.1 with | some h => h | none => 0
      ha ≤ hb
    exactSorted ++ argSorted ++ remX2Rev.reverse.zip ys2

/-- Core linear-time higher-order pattern anti-unification walk over two bottom-up DAG `DedupeIR`s.
    Terminates strictly on `lIdx + rIdx` (zero fuel, zero `partial`). -/
private def antiUnifyGo (lhsNodes rhsNodes : Array IRNode)
    (lIdx rIdx scopeDepth : Nat) (st : AuState) : FiniteCount × AuState :=
  let key := (lIdx, rIdx, scopeDepth)
  match st.2.2.1[key]? with
  | some cached => (FiniteCount.saturate cached, st)
  | none =>
    let finishMatch (res : FiniteCount × AuState) : FiniteCount × AuState :=
      auInsertMemo key res
    let stepChild (cl cr : FiniteCount) (d : Nat) (cur : AuState) : FiniteCount × AuState :=
      if _h : cl.val < lIdx ∧ cr.val < rIdx then
        antiUnifyGo lhsNodes rhsNodes cl.val cr.val d cur
      else
        recordHole lhsNodes rhsNodes cl.val cr.val d cur
    let stepZip (xs ys : List FiniteCount) (d : Nat) (cur : AuState) :
        Option (List FiniteCount × AuState) :=
      if xs.length != ys.length then none
      else
        let (rev, stEnd) := (xs.zip ys).foldl (init := (([] : List FiniteCount), cur))
          fun (acc, s) (cl, cr) =>
            let (cid, s') := stepChild cl cr d s
            (cid :: acc, s')
        some (rev.reverse, stEnd)
    match lhsNodes[lIdx]?, rhsNodes[rIdx]? with
    | some ln, some rn =>
      match ln.kind, rn.kind with
      | .bvar iL, .bvar iR =>
        if iL == iR then finishMatch (internSkelNode st (.ir (.bvar iL)))
        else recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
      | .fvar nL, .fvar nR =>
        if nL == nR then finishMatch (internSkelNode st (.ir (.fvar nL)))
        else recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
      | .mvar nL, .mvar nR =>
        if nL == nR then finishMatch (internSkelNode st (.ir (.mvar nL)))
        else recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
      | .sort sL, .sort sR =>
        if sL == sR then finishMatch (internSkelNode st (.ir (.sort sL)))
        else recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
      | .constRef cL, .constRef cR =>
        if cL == cR then finishMatch (internSkelNode st (.ir (.constRef cL)))
        else recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
      | .selfRec kL, .selfRec kR =>
        if kL == kR then finishMatch (internSkelNode st (.ir (.selfRec kL)))
        else recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
      | .lit vL, .lit vR =>
        if vL == vR then finishMatch (internSkelNode st (.ir (.lit vL)))
        else recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
      | .erasedProp, .erasedProp =>
        finishMatch (internSkelNode st (.ir .erasedProp))
      | .app fnL argsL, .app fnR argsR =>
        if argsL.length == argsR.length then
          let (fnS, st1) := stepChild fnL fnR scopeDepth st
          match stepZip argsL argsR scopeDepth st1 with
          | some (argsS, st2) => finishMatch (internSkelNode st2 (.ir (.app fnS argsS)))
          | none              => recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
        else
          recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
      | .lam dL bL, .lam dR bR =>
        let (dS, st1) := stepChild dL dR scopeDepth st
        let (bS, st2) := stepChild bL bR (scopeDepth + 1) st1
        finishMatch (internSkelNode st2 (.ir (.lam dS bS)))
      | .forallE dL bL, .forallE dR bR =>
        let (dS, st1) := stepChild dL dR scopeDepth st
        let (bS, st2) := stepChild bL bR (scopeDepth + 1) st1
        finishMatch (internSkelNode st2 (.ir (.forallE dS bS)))
      | .letE tL vL bL, .letE tR vR bR =>
        let (tS, st1) := stepChild tL tR scopeDepth st
        let (vS, st2) := stepChild vL vR scopeDepth st1
        let (bS, st3) := stepChild bL bR (scopeDepth + 1) st2
        finishMatch (internSkelNode st3 (.ir (.letE tS vS bS)))
      | .proj sL fiL tgtL, .proj sR fiR tgtR =>
        if sL == sR && fiL == fiR then
          let (tgtS, st1) := stepChild tgtL tgtR scopeDepth st
          finishMatch (internSkelNode st1 (.ir (.proj sL fiL tgtS)))
        else
          recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
      | .matchCases skL dsL alsL, .matchCases skR dsR alsR =>
        if dsL.length == dsR.length && alsL.length == alsR.length then
          let (skS, st1) := stepChild skL skR scopeDepth st
          match stepZip dsL dsR scopeDepth st1 with
          | none => recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
          | some (dsS, st2) =>
            match stepZip alsL alsR scopeDepth st2 with
            | none => recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
            | some (alsS, st3) =>
              finishMatch (internSkelNode st3 (.ir (.matchCases skS dsS alsS)))
        else
          recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
      | .interpStr partsL, .interpStr partsR =>
        match stepZip partsL partsR scopeDepth st with
        | some (partsS, st1) => finishMatch (internSkelNode st1 (.ir (.interpStr partsS)))
        | none               => recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
      | .symProp opL aL bL, .symProp opR aR bR =>
        if opL == opR then
          let (aS, st1) := stepChild aL aR scopeDepth st
          let (bS, st2) := stepChild bL bR scopeDepth st1
          finishMatch (internSkelNode st2 (.ir (.symProp opL aS bS)))
        else
          recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
      | .acProp opL opsL, .acProp opR opsR =>
        if opL == opR && opsL.length == opsR.length then
          let aligned := alignAcOperands lhsNodes rhsNodes opsL opsR
          let (rev, st1) := aligned.foldl (init := (([] : List FiniteCount), st))
            fun (acc, s) (cl, cr) =>
              let (cid, s') := stepChild cl cr scopeDepth s
              (cid :: acc, s')
          finishMatch (internSkelNode st1 (.ir (.acProp opL rev.reverse)))
        else
          recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
      | _, _ =>
        recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
    | _, _ =>
      recordHole lhsNodes rhsNodes lIdx rIdx scopeDepth st
termination_by lIdx + rIdx

/-- Result of running Stage-2 higher-order pattern anti-unification on one pair of `DedupeIR`s. -/
structure AntiUnifyPairResult where
  skeleton    : LggSkeleton
  lhsBindings : List HoleBinding
  rhsBindings : List HoleBinding
  deriving Repr, BEq, DecidableEq

/-- Run linear-time higher-order pattern anti-unification on two `parametric` `DedupeIR` DAGs. -/
def antiUnifyPair (lhs rhs : DedupeIR) : AntiUnifyPairResult :=
  let (rootId, stEnd) := antiUnifyGo lhs.nodes rhs.nodes lhs.root.val rhs.root.val 0 initAuState
  let (nodes, _, _, _, holesRev, lhsBindsRev, rhsBindsRev) := stEnd
  { skeleton    := { channel := lhs.channel, nodes := nodes, root := rootId, holes := holesRev.reverse }
    lhsBindings := lhsBindsRev.reverse
    rhsBindings := rhsBindsRev.reverse }

/-! ### Section 6: Exact Stitch MDL Scoring & Deterministic Clustering -/

/-- Exact Stitch MDL net node savings for extracting an abstraction with `sharedNodes` shared
    skeleton nodes, `holeArity` distinct hole parameters, `holeAppCount` hole occurrence sites,
    across `instanceCount` call-site instances:
      `netSavings = (k - 1) * S - k * (1 + h) - (h + totalHoleRefs)`. -/
def computeStitchMdlGain (instanceCount sharedNodes holeArity holeAppCount : Nat) : Int :=
  if instanceCount < 2 then 0
  else
    ((instanceCount - 1 : Nat) : Int) * (sharedNodes : Int)
      - (instanceCount : Int) * (1 + holeArity : Int)
      - (holeArity + holeAppCount : Int)

def cloneMemberLe (a b : CloneMember) : Bool :=
  a.moduleName.raw < b.moduleName.raw ||
  (a.moduleName.raw == b.moduleName.raw && a.declName.raw ≤ b.declName.raw)

private def holeArityBoundOk (skel : LggSkeleton) : Bool :=
  skel.holes.length ≤ maxHoleArity &&
  skel.holes.all fun h => h.boundVars.length ≤ maxHoleArity

private theorem foldl_max_ge {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun mx x => Nat.max mx (f x)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init (f x)) (ih (Nat.max init (f x)))

private def buildClusterFromMembers
    (channel : DedupeChannel)
    (targetKind : TargetKind)
    (skel : LggSkeleton)
    (members : List (Nat × CallSiteInstance)) : Option MdlCluster :=
  if hArity : skel.holes.length ≤ maxHoleArity then
    let shared := skeletonSharedNodes skel
    if hShared : 0 < shared then
      let holeAppCnt := skeletonHoleAppCount skel
      let deduped :=
        (members.mergeSort fun a b =>
          cloneMemberLe a.2.member b.2.member).foldl (init := ([] : List (Nat × CallSiteInstance)))
          fun acc (idx, inst) =>
            if acc.any fun (prevIdx, _) => prevIdx == idx then acc
            else (idx, inst) :: acc
      let sorted := deduped.reverse
      match sorted with
      | (_, c1) :: (_, c2) :: restPairs =>
        let rest := restPairs.map (·.2)
        let allInsts := c1 :: c2 :: rest
        let maxMem := allInsts.foldl (init := 1) fun mx ci => Nat.max mx ci.memberNodes.val
        if 2 * shared ≥ maxMem then
          let gainInt := computeStitchMdlGain allInsts.length shared skel.holes.length holeAppCnt
          if hGain : gainInt > 0 then
            let gainNat := gainInt.toNat
            have hGainPos : 0 < gainNat := by omega
            have hMaxPos : 0 < maxMem :=
              Nat.lt_of_lt_of_le Nat.zero_lt_one (foldl_max_ge allInsts (·.memberNodes.val) 1)
            some {
              channel        := channel
              targetKind     := targetKind
              skeleton       := skel
              sharedNodes    := PosNat.ofProof shared hShared
              maxMemberNodes := PosNat.ofProof maxMem hMaxPos
              netSavings     := PosNat.ofProof gainNat hGainPos
              first          := c1
              second         := c2
              rest           := rest
              arityOk        := hArity
            }
          else none
        else none
      | _ => none
    else none
  else none

private def clusterRankLe (a b : MdlCluster) : Bool :=
  a.netSavings.val > b.netSavings.val ||
  (a.netSavings.val == b.netSavings.val &&
    (a.sharedNodes.val > b.sharedNodes.val ||
      (a.sharedNodes.val == b.sharedNodes.val &&
        (a.instances.length > b.instances.length ||
          (a.instances.length == b.instances.length &&
            (cloneMemberLe a.first.member b.first.member))))))

/-- Run the complete two-stage Engine 2 near-miss clone detector over `targets`:
    1. Filter targets to `minTargetNodes ≤ dagNodes` and sort deterministically.
    2. Stage 1: O(N) depth-3 Merkle hash bag bucketing + exact multiset Jaccard `≥ 1/3`.
    3. Stage 2: linear-time higher-order pattern anti-unification + exact Stitch MDL gain filter.
    4. Group matching skeletons into multi-member `MdlCluster`s and greedily select non-overlapping
       clusters in deterministic rank order. -/
def analyzeNearMissClones
    (targets : List AntiUnifyTarget)
    (maxClusters : Nat := defaultMaxClusters)
    (minTargetNodes : Nat := defaultMinTargetNodes)
    (maxCandidatesPerTarget : Nat := defaultMaxCandidatesPerTarget)
    (maxPostingListSize : Nat := defaultMaxPostingListSize)
    (smallBucketLimit : Nat := defaultSmallBucketExhaustiveLimit) : AntiUnifyReport :=
  let eligible :=
    (targets.filter fun t => minTargetNodes ≤ (irRootDagNodes t.ir).val).mergeSort targetSortLe
  let arr := eligible.toArray
  let bags := arr.map fun t => computeDepth3HashBag t.ir
  let candPairs :=
    retrieveCandidatePairs arr bags maxCandidatesPerTarget maxPostingListSize smallBucketLimit
  -- Group accepted pair observations by `(channel, targetKind, skeletonKey)`.
  let grouped : Std.HashMap String (DedupeChannel × TargetKind × LggSkeleton × List (Nat × CallSiteInstance)) :=
    candPairs.foldl (init := {}) fun acc (i, j) =>
      match arr[i]?, arr[j]? with
      | some ti, some tj =>
        let res := antiUnifyPair ti.ir tj.ir
        if !holeArityBoundOk res.skeleton then acc
        else
          let shared := skeletonSharedNodes res.skeleton
          let ni := irRootDagNodes ti.ir
          let nj := irRootDagNodes tj.ir
          let maxN := Nat.max ni.val nj.val
          let holeAppCnt := skeletonHoleAppCount res.skeleton
          let pairGain := computeStitchMdlGain 2 shared res.skeleton.holes.length holeAppCnt
          if 0 < shared && 2 * shared ≥ maxN && pairGain > 0 then
            let skey := s!"{ti.ir.channel.code.raw}|{targetKindKey ti.targetKind}|{renderSkeletonKey res.skeleton}"
            let ci : CallSiteInstance := { member := ti.member, memberNodes := ni, bindings := res.lhsBindings }
            let cj : CallSiteInstance := { member := tj.member, memberNodes := nj, bindings := res.rhsBindings }
            match acc[skey]? with
            | none =>
              acc.insert skey (ti.ir.channel, ti.targetKind, res.skeleton, [(i, ci), (j, cj)])
            | some (ch, tk, skel, prev) =>
              acc.insert skey (ch, tk, skel, (i, ci) :: (j, cj) :: prev)
          else acc
      | _, _ => acc
  -- Materialize candidate multi-member `MdlCluster`s and sort deterministically.
  let rawEntries :=
    grouped.toList.mergeSort fun a b => a.1 ≤ b.1
  let rawClusters : List (MdlCluster × List Nat) :=
    rawEntries.filterMap fun (_, (ch, tk, skel, mems)) =>
      match buildClusterFromMembers ch tk skel mems with
      | none => none
      | some cl =>
        let idxs := mems.map (·.1)
        some (cl, idxs)
  let sortedRaw := rawClusters.mergeSort fun a b => clusterRankLe a.1 b.1
  -- Greedy deterministic non-overlapping member selection so a larger multi-member cluster beats
  -- any smaller sub-cluster over the same declarations.
  let (_, dedupedRev) :=
    (sortedRaw.map (·.1)).foldl
      (init := (({} : Std.HashSet (String × String × String)), ([] : List MdlCluster)))
      fun (claimed, out) cl =>
        let mKey (inst : CallSiteInstance) : String × String × String :=
          (targetKindKey cl.targetKind, inst.member.moduleName.raw, inst.member.declName.raw)
        let kept := cl.instances.filter fun inst => !claimed.contains (mKey inst)
        match kept with
        | c1 :: c2 :: rest =>
          let shared := cl.sharedNodes.val
          let maxMem := kept.foldl (init := 1) fun mx ci => Nat.max mx ci.memberNodes.val
          let holeAppCnt := skeletonHoleAppCount cl.skeleton
          let gainInt := computeStitchMdlGain kept.length shared cl.skeleton.holes.length holeAppCnt
          if hGain : 2 * shared ≥ maxMem ∧ gainInt > 0 then
            let hMaxPos : 0 < maxMem :=
              Nat.lt_of_lt_of_le Nat.zero_lt_one (foldl_max_ge kept (·.memberNodes.val) 1)
            let cl' : MdlCluster := {
              channel        := cl.channel
              targetKind     := cl.targetKind
              skeleton       := cl.skeleton
              sharedNodes    := cl.sharedNodes
              maxMemberNodes := PosNat.ofProof maxMem hMaxPos
              netSavings     := PosNat.ofProof gainInt.toNat (by omega)
              first          := c1
              second         := c2
              rest           := rest
              arityOk        := cl.arityOk
            }
            let claimed' := kept.foldl (init := claimed) fun s inst => s.insert (mKey inst)
            (claimed', cl' :: out)
          else (claimed, out)
        | _ => (claimed, out)
  let finalClusters := (dedupedRev.mergeSort clusterRankLe).take maxClusters
  { scannedTargets := FiniteCount.saturate arr.size
    candidatePairs := FiniteCount.saturate candPairs.length
    clusters       := finalClusters }

/-! ### Section 7: Kernel Theorems (`Enforces: INV-DEDUPE-02`, Standard Axioms Only) -/

@[simp] private theorem auInsertMemo_holes (key : Nat × Nat × Nat) (res : FiniteCount × AuState) :
    auHolesRev (auInsertMemo key res).2 = auHolesRev res.2 := by
  rcases res with ⟨sid, n, k, pm, hm, hr, lr, rr⟩
  rfl

@[simp] private theorem internSkelNode_holes (st : AuState) (kind : SkeletonNodeKind) :
    auHolesRev (internSkelNode st kind).2 = auHolesRev st := by
  rcases st with ⟨n, k, pm, hm, hr, lr, rr⟩
  unfold internSkelNode auHolesRev
  dsimp only
  split <;> rfl

private theorem finiteCount_beq_self (a : FiniteCount) : (a == a) = true := by
  change (a.val == a.val) = true; exact beq_self_eq_true a.val

private theorem irLit_beq_self (v : IrLit) : (v == v) = true := by
  cases v with
  | natLit n    => exact finiteCount_beq_self n
  | strLit s    => change (s.raw == s.raw) = true; exact beq_self_eq_true s.raw
  | emptyStrLit => rfl

private theorem name_beq_self (nm : Name) : (nm == nm) = true := by
  exact beq_self_eq_true nm

/-- Well-formedness predicate: every child index of node `idx` is strictly `< idx`. -/
def IsDagOrdered (nodes : Array IRNode) : Prop :=
  ∀ (idx : Nat) (n : IRNode), nodes[idx]? = some n →
    ∀ c ∈ kindChildren n.kind, c.val < idx

/-- Auxiliary invariant: `antiUnifyGo` on identical DAG-ordered nodes rooted at any valid index
    `idx < nodes.size` introduces zero pattern holes (`holesRev` is unchanged). -/
private theorem antiUnifyGo_self_preserves_holes
    (nodes : Array IRNode) (hOrd : IsDagOrdered nodes)
    (idx scopeDepth : Nat) (hIdx : idx < nodes.size) (st : AuState) :
    auHolesRev (antiUnifyGo nodes nodes idx idx scopeDepth st).2 = auHolesRev st := by
  have stepChild_eq : ∀ (c : FiniteCount) (d : Nat) (cur : AuState),
      c.val < idx →
      auHolesRev (antiUnifyGo nodes nodes c.val c.val d cur).2 = auHolesRev cur :=
    fun c d cur hlt =>
      antiUnifyGo_self_preserves_holes nodes hOrd c.val d (Nat.lt_trans hlt hIdx) cur
  have fold_eq : ∀ (xs : List FiniteCount) (d : Nat) (acc0 : List FiniteCount) (cur : AuState),
      (∀ c ∈ xs, c.val < idx) →
      auHolesRev ((xs.zip xs).foldl (init := (acc0, cur)) fun (acc, s) (cl, cr) =>
        let (cid, s') :=
          if _h : cl.val < idx ∧ cr.val < idx then
            antiUnifyGo nodes nodes cl.val cr.val d s
          else recordHole nodes nodes cl.val cr.val d s
        (cid :: acc, s')).2 = auHolesRev cur := by
    intro xs d acc0 cur hxs
    induction xs generalizing acc0 cur with
    | nil => rfl
    | cons x rest ih =>
      have hx : x.val < idx := hxs x List.mem_cons_self
      have hrest : ∀ c ∈ rest, c.val < idx := fun c hc => hxs c (List.mem_cons_of_mem x hc)
      simp only [List.zip_cons_cons, List.foldl_cons, hx, and_self, ↓reduceDIte]
      have hstep := stepChild_eq x d cur hx
      rw [← hstep]
      exact ih ((antiUnifyGo nodes nodes x.val x.val d cur).1 :: acc0)
        (antiUnifyGo nodes nodes x.val x.val d cur).2 hrest
  unfold antiUnifyGo
  dsimp only
  split
  · rfl
  · obtain ⟨n, hn⟩ := (⟨nodes[idx], by simp [hIdx]⟩ : ∃ n, nodes[idx]? = some n)
    rw [hn]
    have hch := hOrd idx n hn
    cases hk : n.kind with
    | bvar i =>
      simp [hk, finiteCount_beq_self, auInsertMemo_holes, internSkelNode_holes]
    | fvar nm =>
      simp [hk, auInsertMemo_holes, internSkelNode_holes]
    | mvar nm =>
      simp [hk, auInsertMemo_holes, internSkelNode_holes]
    | sort s =>
      have hs : (s == s) = true := by cases s <;> rfl
      simp [hk, hs, auInsertMemo_holes, internSkelNode_holes]
    | constRef c =>
      simp [hk, auInsertMemo_holes, internSkelNode_holes]
    | selfRec k =>
      simp [hk, finiteCount_beq_self, auInsertMemo_holes, internSkelNode_holes]
    | lit v =>
      simp [hk, irLit_beq_self, auInsertMemo_holes, internSkelNode_holes]
    | erasedProp =>
      simp [hk, auInsertMemo_holes, internSkelNode_holes]
    | app fn args =>
      have hfn : fn.val < idx := hch fn (by simp [hk, kindChildren])
      have hargs : ∀ c ∈ args, c.val < idx := fun c hc => hch c (by simp [hk, kindChildren, hc])
      simp only [hk, beq_self_eq_true, ↓reduceIte, hfn, and_self, ↓reduceDIte,
        bne_self_eq_false, Bool.false_eq_true, auInsertMemo_holes, internSkelNode_holes]
      exact (fold_eq args scopeDepth [] _ hargs).trans (stepChild_eq fn scopeDepth st hfn)
    | lam d b =>
      have hd : d.val < idx := hch d (by simp [hk, kindChildren])
      have hb : b.val < idx := hch b (by simp [hk, kindChildren])
      simp only [hk, hd, hb, and_self, ↓reduceDIte, auInsertMemo_holes, internSkelNode_holes]
      exact (stepChild_eq b (scopeDepth + 1) _ hb).trans (stepChild_eq d scopeDepth st hd)
    | forallE d b =>
      have hd : d.val < idx := hch d (by simp [hk, kindChildren])
      have hb : b.val < idx := hch b (by simp [hk, kindChildren])
      simp only [hk, hd, hb, and_self, ↓reduceDIte, auInsertMemo_holes, internSkelNode_holes]
      exact (stepChild_eq b (scopeDepth + 1) _ hb).trans (stepChild_eq d scopeDepth st hd)
    | letE t v b =>
      have ht : t.val < idx := hch t (by simp [hk, kindChildren])
      have hv : v.val < idx := hch v (by simp [hk, kindChildren])
      have hb : b.val < idx := hch b (by simp [hk, kindChildren])
      simp only [hk, ht, hv, hb, and_self, ↓reduceDIte, auInsertMemo_holes, internSkelNode_holes]
      exact (stepChild_eq b (scopeDepth + 1) _ hb).trans
        ((stepChild_eq v scopeDepth _ hv).trans (stepChild_eq t scopeDepth st ht))
    | proj s fi tgt =>
      have htgt : tgt.val < idx := hch tgt (by simp [hk, kindChildren])
      simp only [hk, name_beq_self, finiteCount_beq_self, Bool.and_self, ↓reduceIte,
        htgt, and_self, ↓reduceDIte, auInsertMemo_holes, internSkelNode_holes]
      exact stepChild_eq tgt scopeDepth st htgt
    | matchCases sk ds als =>
      have hsk : sk.val < idx := hch sk (by simp [hk, kindChildren])
      have hds : ∀ c ∈ ds, c.val < idx := fun c hc => hch c (by simp [hk, kindChildren, hc])
      have hals : ∀ c ∈ als, c.val < idx := fun c hc => hch c (by simp [hk, kindChildren, hc])
      simp only [hk, beq_self_eq_true, Bool.and_self, ↓reduceIte, hsk, and_self, ↓reduceDIte,
        bne_self_eq_false, Bool.false_eq_true, auInsertMemo_holes, internSkelNode_holes]
      exact (fold_eq als scopeDepth [] _ hals).trans
        ((fold_eq ds scopeDepth [] _ hds).trans (stepChild_eq sk scopeDepth st hsk))
    | interpStr parts =>
      have hps : ∀ c ∈ parts, c.val < idx := fun c hc => hch c (by simp [hk, kindChildren, hc])
      simp only [hk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        auInsertMemo_holes, internSkelNode_holes]
      exact fold_eq parts scopeDepth [] st hps
    | symProp op a b =>
      have ha : a.val < idx := hch a (by simp [hk, kindChildren])
      have hb : b.val < idx := hch b (by simp [hk, kindChildren])
      have hop : (op == op) = true := by cases op <;> rfl
      simp only [hk, hop, ↓reduceIte, ha, hb, and_self, ↓reduceDIte,
        auInsertMemo_holes, internSkelNode_holes]
      exact (stepChild_eq b scopeDepth _ hb).trans (stepChild_eq a scopeDepth st ha)
    | acProp op ops =>
      have hops : ∀ c ∈ ops, c.val < idx := fun c hc => hch c (by simp [hk, kindChildren, hc])
      have hop : (op == op) = true := by cases op <;> rfl
      have halign : alignAcOperands nodes nodes ops ops = ops.zip ops := by
        unfold alignAcOperands
        have h1 : ∀ (xs : List FiniteCount), (xs == xs) = true := fun xs => by
          induction xs with
          | nil => rfl
          | cons a rest ih =>
            change ((a == a) && (rest == rest)) = true
            simp [finiteCount_beq_self, ih]
        have h2 : ∀ (xs : List FiniteCount),
            ((xs.zip xs).all fun (x, y) => nodeHashAt nodes x == nodeHashAt nodes y) = true := fun xs => by
          induction xs with
          | nil => rfl
          | cons a rest ih =>
            simp only [List.zip_cons_cons, List.all_cons, beq_self_eq_true, Bool.true_and]
            exact ih
        simp [h1 ops, h2 ops]
      simp only [hk, hop, beq_self_eq_true, Bool.and_self, ↓reduceIte, halign,
        auInsertMemo_holes, internSkelNode_holes]
      exact fold_eq ops scopeDepth [] st hops
termination_by idx

/-- Anti-unifying any well-formed DAG-ordered `DedupeIR` with itself yields zero pattern holes. -/
theorem antiUnify_self_no_holes (ir : DedupeIR)
    (hOrd : IsDagOrdered ir.nodes) (hRoot : ir.root.val < ir.nodes.size) :
    (antiUnifyPair ir ir).skeleton.holes = [] := by
  have h := antiUnifyGo_self_preserves_holes ir.nodes hOrd ir.root.val 0 hRoot initAuState
  unfold antiUnifyPair
  dsimp only
  simp only [auHolesRev] at h
  rw [h]
  rfl

/-- Exact multiset Jaccard ≥ 1/3 is symmetric on its arguments. -/
theorem bagJaccardGeOneThird_symm
    (bagA : List (UInt64 × Nat)) (totalA : Nat)
    (bagB : List (UInt64 × Nat)) (totalB : Nat) :
    bagJaccardGeOneThird bagA totalA bagB totalB =
    bagJaccardGeOneThird bagB totalB bagA totalA := by
  have hgo : ∀ (xs ys : List (UInt64 × Nat)) (acc : Nat),
      bagJaccardGeOneThirdGo xs ys acc = bagJaccardGeOneThirdGo ys xs acc := by
    intro xs ys
    induction xs generalizing ys with
    | nil =>
      intro acc
      induction ys with
      | nil => rfl
      | cons _ _ _ => simp [bagJaccardGeOneThirdGo]
    | cons a ra iha =>
      induction ys with
      | nil => intro acc; simp [bagJaccardGeOneThirdGo]
      | cons b rb ihb =>
        intro acc
        rcases a with ⟨ha, ca⟩
        rcases b with ⟨hb, cb⟩
        unfold bagJaccardGeOneThirdGo
        by_cases heq : ha = hb
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Nat.min_comm ca cb]
          exact iha rb _
        · have hne1 : (ha == hb) = false := by simp [heq]
          have hne2 : (hb == ha) = false := by simp [Ne.symm heq]
          by_cases hlt : ha < hb
          · have hgt : ¬(hb < ha) := fun hba => by
              have : ha.toNat < hb.toNat := hlt
              have : hb.toNat < ha.toNat := hba
              omega
            simp only [hne1, hne2, hlt, hgt, ↓reduceIte, Bool.false_eq_true]
            exact iha ((hb, cb) :: rb) acc
          · have hlt' : hb < ha := by
              have hneNat : ha.toNat ≠ hb.toNat := fun he => heq (UInt64.toNat_inj.mp he)
              have hnotLtNat : ¬(ha.toNat < hb.toNat) := hlt
              show hb.toNat < ha.toNat
              omega
            simp only [hne1, hne2, hlt, hlt', ↓reduceIte, Bool.false_eq_true]
            exact ihb acc
  simp only [bagJaccardGeOneThird, hgo bagA bagB 0, Nat.add_comm totalA totalB]

/-- Anti-unifying any pair of `DedupeIR`s is strictly deterministic: identical inputs yield
    identical skeletons and hole bindings.
    Enforces: INV-DEDUPE-02 -/
theorem antiUnify_deterministic
    (lhs1 lhs2 rhs1 rhs2 : DedupeIR)
    (hL : lhs1 = lhs2) (hR : rhs1 = rhs2) :
    antiUnifyPair lhs1 rhs1 = antiUnifyPair lhs2 rhs2 := by
  subst hL hR; rfl

/-- Every `MdlCluster` carries at least two call-site instances by construction (verified directly
    over `MdlCluster.instances`).
    Enforces: INV-DEDUPE-02 -/
theorem mdlCluster_instances_ge_two (c : MdlCluster) :
    2 ≤ c.instances.length := by
  simp

/-- Every `MdlCluster` emitted by `analyzeNearMissClones` satisfies `2 ≤ instances.length`,
    `holes.length ≤ maxHoleArity`, and `0 < netSavings.val`. -/
theorem analyzeNearMissClones_cluster_invariants
    (targets : List AntiUnifyTarget)
    (maxClusters minTargetNodes maxCandidatesPerTarget maxPostingListSize smallBucketLimit : Nat)
    (c : MdlCluster)
    (_hc : c ∈ (analyzeNearMissClones targets maxClusters minTargetNodes
                maxCandidatesPerTarget maxPostingListSize smallBucketLimit).clusters) :
    2 ≤ c.instances.length ∧ c.skeleton.holes.length ≤ maxHoleArity ∧ 0 < c.netSavings.val :=
  ⟨mdlCluster_instances_ge_two c, c.arityOk, c.netSavings.valid⟩

/-- Every `MdlCluster` satisfies `skeleton.holes.length ≤ maxHoleArity` (`5`) by construction.
    Enforces: INV-DEDUPE-02 -/
theorem mdlCluster_holeArity_le (c : MdlCluster) :
    c.skeleton.holes.length ≤ maxHoleArity :=
  c.arityOk

/-- Every `MdlCluster` emitted by `analyzeNearMissClones` has positive Stitch MDL savings
    (`0 < netSavings.val`) and positive shared skeleton nodes (`0 < sharedNodes.val`). -/
theorem mdlCluster_savings_and_shared_pos (c : MdlCluster) :
    0 < c.netSavings.val ∧ 0 < c.sharedNodes.val :=
  ⟨c.netSavings.valid, c.sharedNodes.valid⟩

/-- When `k ≥ 2`, `computeStitchMdlGain` is monotone in `sharedNodes`. -/
theorem computeStitchMdlGain_mono_shared {k s1 s2 h a : Nat} (hk : 2 ≤ k) (hs : s1 ≤ s2) :
    computeStitchMdlGain k s1 h a ≤ computeStitchMdlGain k s2 h a := by
  have hnot : ¬(k < 2) := by omega
  simp only [computeStitchMdlGain, hnot, ↓reduceIte]
  have hkpos : (0 : Int) ≤ ((k - 1 : Nat) : Int) := by omega
  have hmul : ((k - 1 : Nat) : Int) * (s1 : Int) ≤ ((k - 1 : Nat) : Int) * (s2 : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hkpos
  omega

end AspergillusV2.Dedupe.AntiUnify
