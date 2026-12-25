import Lean
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.KernelEnv
import AspergillusV2.TypeDoctrine
import AspergillusV2.Dedupe.AntiUnify
import AspergillusV2.Dedupe.Stitch
import AspergillusV2.Dedupe.CstClones

/-!
  Single authoritative Lean 4 deduplication core (`AspergillusV2.Dedupe`).

  Slice 1 delivers:
  - Strict closed channel partition (`DedupeChannel`: `compDef | theoremSpec | proofBloat |
    typeLattice | cstBlock`), closing mixed-world ranking starvation by construction.
  - DAG-memoized, hash-consed `DedupeIR` lowering over `Lean.Environment` (`loadExts := false`-safe):
    - Well-founded and structural recursion body recovery (`_unsafe_rec`, `_sunfold`, `_unary`,
      `_mutual`, `WellFounded.fix`, `WellFounded.Nat.fix`).
    - Local/shared matcher lowering into first-class `IRNodeKind.matchCases` using
      `Lean.Meta.Match.Extension.extension.getModuleEntries` (`loadExts := false`-safe).
    - μ-self-recursion canonicalization (`.selfRec 0` for self-recursion; `.selfRec k` in
      deterministic DFS order for mutual-recursion cliques).
    - `BinderInfo`-driven elaboration erasure from `env.constants`: erases `.mdata`, universe
      levels, `.instImplicit` dictionaries, and `Prop` proof arguments in `exact` mode;
      additionally erases `.implicit`/`.strictImplicit` type arguments and collapses `s!"..."`
      `HAppend`/`ToString` chains into atomic `.interpStr` nodes in `parametric` mode.
  - Engine 1 (100%-precision blocking `ViolationTag`s via O(N) `HashMap` bucketing + exact
    structural verification):
    - `duplicateDefinition`: exact α/μ clones across non-trivial Channel A computational defs.
    - `duplicateTheoremStatement`: all-scope (public & private, same-module & cross-module)
      Channel B theorem duplicates modulo Di Cosmo / Rittri canonicalization (floated & sorted
      independent `Prop` hypotheses, currying-flattened `And` hypotheses, deterministic
      `Eq`/`Ne`/`Iff` orientation, AC-sorted `And`/`Or`, private-prefix stripping).
  - Channel C1 (`proofBloatHotspots`): DAG-memoized per-theorem `dagNodes(thm.value)` and
    unfolded-constant attribution, kept structurally separate from clone rankings.

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel,
    zero `!`/`getD`/`headD`/`getLastD`/`getDM`/`panic*`/`outOfBounds`, zero raw primitives in
    any `structure` or `inductive` field, standard axioms only.
-/

namespace AspergillusV2.Dedupe

open Lean
open AspergillusV2.Types.Values
open AspergillusV2.KernelEnv
open AspergillusV2.TypeDoctrine

/-! ### Section 1: Closed Domain Types (Re-exported from `AntiUnify` + Engine 1 / Report Types) -/

export AspergillusV2.Dedupe.AntiUnify (
  DedupeChannel
  LoweringMode
  AcPropOp
  SymPropOp
  IrSortKind
  IrLit
  IRNodeKind
  IRNode
  DedupeIR
  CloneMember
  SelfRecFlag
  MatchedInductiveTag
  TargetKind
  AntiUnifyTarget
  HoleId
  HoleSpec
  HoleBinding
  SkeletonNodeKind
  SkeletonNode
  LggSkeleton
  CallSiteInstance
  MdlCluster
  AntiUnifyReport
  AntiUnifyPairResult
  maxHoleArity
  mix64
  hashName64
  hashList64
  hashIrLit64
  hashSymOp64
  hashAcOp64
  hashSortKind64
  nodeHashAt
  nodeDagAt
  irRootDagNodes
  antiUnifyPair
  analyzeNearMissClones
  renderSkeletonKey
  skeletonSharedNodes
  skeletonHoleAppCount
  computeStitchMdlGain
  bagJaccardGeOneThird
  cloneMemberLe
  IsDagOrdered
  antiUnify_self_no_holes
  mdlCluster_instances_ge_two
  mdlCluster_savings_and_shared_pos
)

export AspergillusV2.Dedupe.Stitch (
  maxStitchHoleArity
  defaultMinSubtreeNodes
  defaultMaxRounds
  defaultBeamWidth
  defaultMaxExpandDepth
  StitchCorpusEntry
  StitchCorpus
  StitchSite
  StitchAbstraction
  StitchReport
  buildStitchCorpus
  analyzeStitchAbstractions
  masksDisjoint
  masksDisjointBool
  insertFlatBits
  applyMaskBits
  setBitsOf
  stitchAbstraction_sites_ge_two
  stitchAbstraction_bounds
  stitchMask_monotone
  stitchMask_disjoint_of_unmasked
  analyzeStitchAbstractions_bounded
  stitchMask_contains_roundMask
)

export AspergillusV2.Dedupe.CstClones (
  defaultMinTacticCstNodes
  defaultMinFixtureCstNodes
  CstBlockKind
  CstCloneSite
  CstBlockEntry
  CstCloneGroup
  CstCloneReport
  extractCstBlocksFromCommand
  analyzeCstClones
  cstCloneGroup_sites_ge_two
  cstCloneGroup_positive_metrics
  analyzeCstClones_channels_disjoint
  analyzeCstClones_empty
)

/-- Channel A exact α/μ computational definition clone group (blocking `duplicateDefinition`). -/
structure ExactDefCloneGroup where
  merkleHash : FiniteCount
  irNodes    : PosNat
  members    : List CloneMember
  deriving Repr, BEq, DecidableEq

/-- Channel B exact Di Cosmo theorem statement clone group (blocking `duplicateTheoremStatement`). -/
structure ExactTheoremCloneGroup where
  merkleHash : FiniteCount
  irNodes    : PosNat
  members    : List CloneMember
  deriving Repr, BEq, DecidableEq

/-- Top unfolded-constant attribution inside a bloated elaborated proof term. -/
structure UnfoldedConstAttribution where
  constName   : NonEmptyText
  occurrences : PosNat
  deriving Repr, BEq, DecidableEq

/-- Channel C1 proof-term elaboration explosion hotspot (isolated from expression-dedupe). -/
structure ProofBloatHotspot where
  declName     : NonEmptyText
  moduleName   : NonEmptyText
  dagNodes     : PosNat
  typeDagNodes : PosNat
  topConstants : List UnfoldedConstAttribution
  deriving Repr, BEq, DecidableEq

/-- Single authoritative deduplication report partitioned cleanly by channel (Engines 1, 2 & 3 +
    Channel C1 proof-bloat hotspots). -/
structure DedupeReport where
  scannedCompDefs    : FiniteCount
  scannedTheorems    : FiniteCount
  exactDefClones     : List ExactDefCloneGroup
  exactTheoremClones : List ExactTheoremCloneGroup
  nearMissClusters   : List MdlCluster
  stitchAbstractions : List StitchAbstraction
  proofBloatHotspots      : List ProofBloatHotspot
  proofBloatHotspotsTotal : FiniteCount
  deriving Repr

instance : BEq DedupeReport := ⟨fun a b =>
  a.scannedCompDefs == b.scannedCompDefs &&
  a.scannedTheorems == b.scannedTheorems &&
  a.exactDefClones == b.exactDefClones &&
  a.exactTheoremClones == b.exactTheoremClones &&
  a.nearMissClusters == b.nearMissClusters &&
  a.stitchAbstractions == b.stitchAbstractions &&
  a.proofBloatHotspots == b.proofBloatHotspots &&
  a.proofBloatHotspotsTotal == b.proofBloatHotspotsTotal⟩

/-! ### Section 2: Internal Closed Enums & Hashing Helpers (Zero Raw Primitives) -/

private inductive ArgSlotPolicy where
  | keepExactAndParam
  | keepExactOnly
  | alwaysErase
  deriving Repr, BEq, DecidableEq

private def computeKindMerkleHash (nodes : Array IRNode) : IRNodeKind → UInt64
  | .bvar i               => mix64 0x01 i.val.toUInt64
  | .fvar nm              => mix64 0x02 (hashName64 nm)
  | .mvar nm              => mix64 0x03 (hashName64 nm)
  | .sort sk              => mix64 0x04 (hashSortKind64 sk)
  | .constRef nm          => mix64 0x05 (hashName64 nm)
  | .selfRec k            => mix64 0x06 k.val.toUInt64
  | .lit v                => mix64 0x07 (hashIrLit64 v)
  | .app fn args          => hashList64 (mix64 0x08 (nodeHashAt nodes fn)) (args.map (nodeHashAt nodes))
  | .lam d b              => mix64 (mix64 0x09 (nodeHashAt nodes d)) (nodeHashAt nodes b)
  | .forallE d b          => mix64 (mix64 0x0a (nodeHashAt nodes d)) (nodeHashAt nodes b)
  | .letE t v b           => mix64 (mix64 (mix64 0x0b (nodeHashAt nodes t)) (nodeHashAt nodes v)) (nodeHashAt nodes b)
  | .proj sn idx tgt      => mix64 (mix64 (mix64 0x0c (hashName64 sn)) idx.val.toUInt64) (nodeHashAt nodes tgt)
  | .matchCases sk ds als =>
    let h1 := hashList64 (mix64 0x0d (nodeHashAt nodes sk)) (ds.map (nodeHashAt nodes))
    hashList64 (mix64 h1 0xd0) (als.map (nodeHashAt nodes))
  | .interpStr parts      => hashList64 0x0e (parts.map (nodeHashAt nodes))
  | .symProp op l r       => mix64 (mix64 (mix64 0x0f (hashSymOp64 op)) (nodeHashAt nodes l)) (nodeHashAt nodes r)
  | .acProp op ops        => hashList64 (mix64 0x10 (hashAcOp64 op)) (ops.map (nodeHashAt nodes))
  | .erasedProp           => 0x11

private def computeKindDagNodes (nodes : Array IRNode) : IRNodeKind → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .constRef _ | .selfRec _ | .lit _ | .erasedProp => 1
  | .app fn args          => 1 + nodeDagAt nodes fn + args.foldl (fun s c => s + nodeDagAt nodes c) 0
  | .lam d b              => 1 + nodeDagAt nodes d + nodeDagAt nodes b
  | .forallE d b          => 1 + nodeDagAt nodes d + nodeDagAt nodes b
  | .letE t v b           => 1 + nodeDagAt nodes t + nodeDagAt nodes v + nodeDagAt nodes b
  | .proj _ _ tgt         => 1 + nodeDagAt nodes tgt
  | .matchCases sk ds als =>
    1 + nodeDagAt nodes sk +
    ds.foldl (fun s c => s + nodeDagAt nodes c) 0 +
    als.foldl (fun s c => s + nodeDagAt nodes c) 0
  | .interpStr parts      => 1 + parts.foldl (fun s c => s + nodeDagAt nodes c) 0
  | .symProp _ l r        => 1 + nodeDagAt nodes l + nodeDagAt nodes r
  | .acProp _ ops         => 1 + ops.foldl (fun s c => s + nodeDagAt nodes c) 0

private theorem computeKindDagNodes_pos (nodes : Array IRNode) (k : IRNodeKind) :
    0 < computeKindDagNodes nodes k := by
  cases k <;> simp [computeKindDagNodes] <;> omega

private def hashIRNodeKind : IRNodeKind → UInt64
  | .bvar i               => mix64 0x1001 i.val.toUInt64
  | .fvar nm              => mix64 0x1002 (hashName64 nm)
  | .mvar nm              => mix64 0x1003 (hashName64 nm)
  | .sort sk              => mix64 0x1004 (hashSortKind64 sk)
  | .constRef nm          => mix64 0x1005 (hashName64 nm)
  | .selfRec k            => mix64 0x1006 k.val.toUInt64
  | .lit v                => mix64 0x1007 (hashIrLit64 v)
  | .app fn args          => hashList64 (mix64 0x1008 fn.val.toUInt64) (args.map (·.val.toUInt64))
  | .lam d b              => mix64 (mix64 0x1009 d.val.toUInt64) b.val.toUInt64
  | .forallE d b          => mix64 (mix64 0x100a d.val.toUInt64) b.val.toUInt64
  | .letE t v b           => mix64 (mix64 (mix64 0x100b t.val.toUInt64) v.val.toUInt64) b.val.toUInt64
  | .proj sn idx tgt      => mix64 (mix64 (mix64 0x100c (hashName64 sn)) idx.val.toUInt64) tgt.val.toUInt64
  | .matchCases sk ds als =>
    let h1 := hashList64 (mix64 0x100d sk.val.toUInt64) (ds.map (·.val.toUInt64))
    hashList64 (mix64 h1 0xd1) (als.map (·.val.toUInt64))
  | .interpStr parts      => hashList64 0x100e (parts.map (·.val.toUInt64))
  | .symProp op l r       => mix64 (mix64 (mix64 0x100f (hashSymOp64 op)) l.val.toUInt64) r.val.toUInt64
  | .acProp op ops        => hashList64 (mix64 0x1010 (hashAcOp64 op)) (ops.map (·.val.toUInt64))
  | .erasedProp           => 0x1011

instance : Hashable IRNodeKind := ⟨hashIRNodeKind⟩

/-! ### Section 3: DAG-Memoized `Expr` Metrics & Channel C1 Proof Bloat -/

private def exprDagWalk (e : Expr) (st : Nat × Std.HashSet Expr) : Nat × Std.HashSet Expr :=
  if st.2.contains e then st
  else
    let st0 := (st.1 + 1, st.2.insert e)
    match e with
    | .app f a         => exprDagWalk a (exprDagWalk f st0)
    | .lam _ d b _     => exprDagWalk b (exprDagWalk d st0)
    | .forallE _ d b _ => exprDagWalk b (exprDagWalk d st0)
    | .letE _ t v b _  => exprDagWalk b (exprDagWalk v (exprDagWalk t st0))
    | .mdata _ b       => exprDagWalk b st0
    | .proj _ _ b      => exprDagWalk b st0
    | _                => st0

private theorem exprDagWalk_fst_ge (e : Expr) (st : Nat × Std.HashSet Expr) :
    st.1 ≤ (exprDagWalk e st).1 := by
  induction e generalizing st with
  | app f a ihf iha =>
    unfold exprDagWalk
    split
    · exact Nat.le_refl _
    · dsimp only
      have h1 := ihf (st.1 + 1, st.2.insert (.app f a))
      have h2 := iha (exprDagWalk f (st.1 + 1, st.2.insert (.app f a)))
      omega
  | lam n d b bi ihd ihb =>
    unfold exprDagWalk
    split
    · exact Nat.le_refl _
    · dsimp only
      have h1 := ihd (st.1 + 1, st.2.insert (.lam n d b bi))
      have h2 := ihb (exprDagWalk d (st.1 + 1, st.2.insert (.lam n d b bi)))
      omega
  | forallE n d b bi ihd ihb =>
    unfold exprDagWalk
    split
    · exact Nat.le_refl _
    · dsimp only
      have h1 := ihd (st.1 + 1, st.2.insert (.forallE n d b bi))
      have h2 := ihb (exprDagWalk d (st.1 + 1, st.2.insert (.forallE n d b bi)))
      omega
  | letE n t v b nd iht ihv ihb =>
    unfold exprDagWalk
    split
    · exact Nat.le_refl _
    · dsimp only
      have h1 := iht (st.1 + 1, st.2.insert (.letE n t v b nd))
      have h2 := ihv (exprDagWalk t (st.1 + 1, st.2.insert (.letE n t v b nd)))
      have h3 := ihb (exprDagWalk v (exprDagWalk t (st.1 + 1, st.2.insert (.letE n t v b nd))))
      omega
  | mdata m b ihb =>
    unfold exprDagWalk
    split
    · exact Nat.le_refl _
    · dsimp only
      have h1 := ihb (st.1 + 1, st.2.insert (.mdata m b))
      omega
  | proj sn i b ihb =>
    unfold exprDagWalk
    split
    · exact Nat.le_refl _
    · dsimp only
      have h1 := ihb (st.1 + 1, st.2.insert (.proj sn i b))
      omega
  | _ =>
    unfold exprDagWalk
    split <;> simp <;> omega

/-- Exact DAG-memoized node count of `e` (visits each shared `.olean` `Expr` subterm once;
    strictly structural recursion, zero `partial`, zero fuel). -/
def exprDagNodeCount (e : Expr) : Nat :=
  (exprDagWalk e (0, {})).1

theorem exprDagNodeCount_pos (e : Expr) : 0 < exprDagNodeCount e := by
  unfold exprDagNodeCount
  have hnot : (({} : Std.HashSet Expr).contains e) = false := by simp
  unfold exprDagWalk
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  cases e with
  | app f a =>
    dsimp only
    have h1 := exprDagWalk_fst_ge f (1, ({} : Std.HashSet Expr).insert (.app f a))
    have h2 := exprDagWalk_fst_ge a (exprDagWalk f (1, ({} : Std.HashSet Expr).insert (.app f a)))
    omega
  | lam n d b bi =>
    dsimp only
    have h1 := exprDagWalk_fst_ge d (1, ({} : Std.HashSet Expr).insert (.lam n d b bi))
    have h2 := exprDagWalk_fst_ge b (exprDagWalk d (1, ({} : Std.HashSet Expr).insert (.lam n d b bi)))
    omega
  | forallE n d b bi =>
    dsimp only
    have h1 := exprDagWalk_fst_ge d (1, ({} : Std.HashSet Expr).insert (.forallE n d b bi))
    have h2 := exprDagWalk_fst_ge b (exprDagWalk d (1, ({} : Std.HashSet Expr).insert (.forallE n d b bi)))
    omega
  | letE n t v b nd =>
    dsimp only
    have h1 := exprDagWalk_fst_ge t (1, ({} : Std.HashSet Expr).insert (.letE n t v b nd))
    have h2 := exprDagWalk_fst_ge v (exprDagWalk t (1, ({} : Std.HashSet Expr).insert (.letE n t v b nd)))
    have h3 := exprDagWalk_fst_ge b (exprDagWalk v (exprDagWalk t (1, ({} : Std.HashSet Expr).insert (.letE n t v b nd))))
    omega
  | mdata m b =>
    dsimp only
    have h1 := exprDagWalk_fst_ge b (1, ({} : Std.HashSet Expr).insert (.mdata m b))
    omega
  | proj sn i b =>
    dsimp only
    have h1 := exprDagWalk_fst_ge b (1, ({} : Std.HashSet Expr).insert (.proj sn i b))
    omega
  | _ => dsimp only; omega

private def exprDagConstWalk (e : Expr)
    (st : Std.HashSet Expr × Std.HashMap Name Nat) :
    Std.HashSet Expr × Std.HashMap Name Nat :=
  match e with
  | .const nm _ =>
    let u := userName nm
    let prev := match st.2[u]? with | some k => k | none => 0
    (st.1, st.2.insert u (prev + 1))
  | .app f a =>
    if st.1.contains e then st
    else exprDagConstWalk a (exprDagConstWalk f (st.1.insert e, st.2))
  | .lam _ d b _ =>
    if st.1.contains e then st
    else exprDagConstWalk b (exprDagConstWalk d (st.1.insert e, st.2))
  | .forallE _ d b _ =>
    if st.1.contains e then st
    else exprDagConstWalk b (exprDagConstWalk d (st.1.insert e, st.2))
  | .letE _ t v b _ =>
    if st.1.contains e then st
    else exprDagConstWalk b (exprDagConstWalk v (exprDagConstWalk t (st.1.insert e, st.2)))
  | .mdata _ b =>
    if st.1.contains e then st
    else exprDagConstWalk b (st.1.insert e, st.2)
  | .proj _ _ b =>
    if st.1.contains e then st
    else exprDagConstWalk b (st.1.insert e, st.2)
  | _ => st

private def topConstAttributions (e : Expr) (maxTop : Nat) : List UnfoldedConstAttribution :=
  let (_, counts) := exprDagConstWalk e ({}, {})
  let items : List (String × Nat) :=
    counts.toList.filterMap fun (nm, cnt) =>
      if 0 < cnt then some (nm.toString, cnt) else none
  let sorted := items.mergeSort fun a b =>
    a.2 > b.2 || (a.2 == b.2 && a.1 ≤ b.1)
  (sorted.take maxTop).filterMap fun (s, cnt) =>
    if h : 0 < cnt then
      some { constName := NonEmptyText.ofOr "<const>" s, occurrences := PosNat.ofProof cnt h }
    else none

/-! ### Section 4: `loadExts := false`-Safe Metadata, `Prop` & `BinderInfo` Analysis -/

/-- Collect `MatcherInfo` for every matcher registered in `.olean` module entries of `env`
    across `modSet` (`loadExts := false`-safe). -/
def collectMatcherInfoMap (env : Environment) (modSet : Std.HashSet String) :
    Std.HashMap Name Lean.Meta.MatcherInfo :=
  env.header.moduleNames.toList.zipIdx.foldl (init := {}) fun acc (mn, idx) =>
    if modSet.contains mn.toString then
      (Lean.Meta.Match.Extension.extension.getModuleEntries env idx).foldl (init := acc) fun m e =>
        m.insert e.name e.info
    else acc

private def isPropReturnTypeMap (constMap : Std.HashMap Name ConstantInfo) (ty : Expr) : Bool :=
  unfoldTypeAliasHead constMap (fun x => peelMData (returnTypeOf x))
    (fun ret => match ret with | .sort .zero => .stop true | .sort _ => .stop false | _ => .unfold)
    (fun _ => false) ty

private def isPropConstHead (constMap : Std.HashMap Name ConstantInfo) (h : Name) : Bool :=
  match constMap[h]? with
  | some (.inductInfo iv) => isPropReturnTypeMap constMap iv.type
  | some (.defnInfo dv)   => isPropReturnTypeMap constMap dv.type
  | some (.axiomInfo av)  => isPropReturnTypeMap constMap av.type
  | some (.opaqueInfo ov) => isPropReturnTypeMap constMap ov.type
  | _                     => false

/-- True iff an expression of type `dom` (under `binderReturnsProp`, where entry `k` indicates
    that `.bvar k` has a type whose return sort is `Prop`, i.e., `Prop` or `A → ... → Prop`) is
    proof-irrelevant (`dom : Prop`). Note: `Prop` itself has type `Type 0`, NOT `Prop`. -/
private def isPropTypedDomain (constMap : Std.HashMap Name ConstantInfo)
    (binderReturnsProp : List Bool) : Expr → Bool
  | .mdata _ b => isPropTypedDomain constMap binderReturnsProp b
  | .forallE _ d b _ =>
    let dRetProp := isPropReturnTypeMap constMap d
    isPropTypedDomain constMap (dRetProp :: binderReturnsProp) b
  | .sort _ => false
  | .bvar k =>
    match binderReturnsProp[k]? with
    | some b => b
    | none   => false
  | e =>
    match (peelMData e).getAppFn with
    | .const h _ => isPropConstHead constMap h
    | .bvar k    =>
      match binderReturnsProp[k]? with
      | some b => b
      | none   => false
    | _          => false

/-- Proof-irrelevant / `Subsingleton` `Type`-valued typeclasses whose instances carry no
    distinguishing computational behavior and may safely be erased in `exact` mode.
    Computational dictionaries (`Inhabited`, `BEq`, `Ord`, `Add`, `HAdd`, ...) are kept distinct
    in `exact` mode so `@Inhabited.default Nat ⟨0⟩` and `⟨99⟩` never collide. -/
private def subsingletonInstClassHeads : List Name := [
  ``Decidable,
  ``DecidableEq,
  ``DecidablePred,
  ``DecidableRel,
  ``DecidableLE,
  ``DecidableLT,
  ``Subsingleton
]

private def isSubsingletonInstDomain (constMap : Std.HashMap Name ConstantInfo)
    (dom : Expr) : Bool :=
  match (unfoldTypeHead constMap (peelMData (returnTypeOf dom))).getAppFn with
  | .const h _ => subsingletonInstClassHeads.contains h
  | _          => false

private def computeArgPoliciesGo (constMap : Std.HashMap Name ConstantInfo)
    (binderReturnsProp : List Bool) (acc : List ArgSlotPolicy) : Expr → List ArgSlotPolicy
  | .mdata _ b => computeArgPoliciesGo constMap binderReturnsProp acc b
  | .forallE _ dom body bi =>
    let domIsProp := isPropTypedDomain constMap binderReturnsProp dom
    let domRetProp := isPropReturnTypeMap constMap dom
    let policy : ArgSlotPolicy :=
      if domIsProp then .alwaysErase
      else if bi == .instImplicit then
        if isSubsingletonInstDomain constMap dom then .alwaysErase else .keepExactOnly
      else if bi == .implicit || bi == .strictImplicit then .keepExactOnly
      else .keepExactAndParam
    computeArgPoliciesGo constMap (domRetProp :: binderReturnsProp) (policy :: acc) body
  | _ => acc.reverse

private def getArgPolicies (constMap : Std.HashMap Name ConstantInfo)
    (cache : Std.HashMap Name (List ArgSlotPolicy)) (c : Name) :
    List ArgSlotPolicy × Std.HashMap Name (List ArgSlotPolicy) :=
  match cache[c]? with
  | some ps => (ps, cache)
  | none =>
    let ps :=
      match constMap[c]? with
      | some ci => computeArgPoliciesGo constMap [] [] ci.type
      | none    => []
    (ps, cache.insert c ps)

private def shouldKeepArg (mode : LoweringMode) : ArgSlotPolicy → Bool
  | .keepExactAndParam => true
  | .keepExactOnly     => match mode with | .exact => true | .parametric => false
  | .alwaysErase       => false

/-! ### Section 5: Structural App-Spine, `s!"..."` Folding, and Recursion Body Recovery -/

private def collectAppSpineGo (e : Expr) (acc : List Expr) : Expr × List Expr :=
  match e with
  | .app f a => collectAppSpineGo f (a :: acc)
  | other    => (other, acc)

private theorem collectAppSpineGo_fn_le (e : Expr) (acc : List Expr) :
    exprSize (collectAppSpineGo e acc).1 ≤ exprSize e := by
  induction e generalizing acc with
  | app f a ihf _ =>
    simp only [collectAppSpineGo, exprSize]
    have h := ihf (a :: acc)
    omega
  | _ => simp [collectAppSpineGo]

private theorem collectAppSpineGo_args_lt (e : Expr) (acc : List Expr) (bound : Nat)
    (he : exprSize e ≤ bound) (hacc : ∀ x ∈ acc, exprSize x < bound) :
    ∀ x ∈ (collectAppSpineGo e acc).2, exprSize x < bound := by
  induction e generalizing acc with
  | app f a ihf _ =>
    simp only [collectAppSpineGo]
    have hf : exprSize f ≤ bound := by simp only [exprSize] at he; omega
    have ha : exprSize a < bound := by simp only [exprSize] at he; omega
    apply ihf (a :: acc) hf
    intro x hx
    cases hx with
    | head => exact ha
    | tail _ hmem => exact hacc x hmem
  | _ =>
    simp only [collectAppSpineGo]
    exact hacc

private theorem collectAppSpine_app_fn_lt (f a : Expr) :
    exprSize (collectAppSpineGo (.app f a) []).1 < exprSize (.app f a) := by
  simp only [collectAppSpineGo, exprSize]
  have h := collectAppSpineGo_fn_le f [a]
  omega

private theorem collectAppSpine_app_args_lt (f a : Expr) :
    ∀ x ∈ (collectAppSpineGo (.app f a) []).2, exprSize x < exprSize (.app f a) := by
  apply collectAppSpineGo_args_lt (.app f a) [] (exprSize (.app f a)) (Nat.le_refl _)
  intro _ h; cases h

private theorem peelMData_exprSize_le (e : Expr) : exprSize (peelMData e) ≤ exprSize e := by
  induction e with
  | mdata _ inner ih => simp only [peelMData, exprSize]; omega
  | _ => exact Nat.le_refl _

private def isStringConstExpr (e : Expr) : Bool :=
  match peelMData e with
  | .const nm _ => nm == ``String
  | _           => false

private def unwrapToStringArg (e : Expr) : Expr :=
  match peelMData e with
  | .app f0 a0 =>
    let sp := collectAppSpineGo (.app f0 a0) []
    match peelMData sp.1, sp.2 with
    | .const nm _, [_, _, inner] =>
      if nm == ``ToString.toString then inner else e
    | _, _ => e
  | _ => e

private theorem unwrapToStringArg_exprSize_le (e : Expr) :
    exprSize (unwrapToStringArg e) ≤ exprSize e := by
  unfold unwrapToStringArg
  have hpeel := peelMData_exprSize_le e
  split
  · rename_i f0 a0 heq
    rw [heq] at hpeel
    have hargs := collectAppSpine_app_args_lt f0 a0
    dsimp only
    split
    · rename_i nm lvls a1 a2 inner hfn hargEq
      split
      · have hlt := hargs inner (by rw [hargEq]; simp)
        omega
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

private def isStringAppendCall (e : Expr) : Option (Expr × Expr) :=
  match peelMData e with
  | .app f0 a0 =>
    let sp := collectAppSpineGo (.app f0 a0) []
    match peelMData sp.1, sp.2 with
    | .const nm _, [t1, t2, t3, _, lhs, rhs] =>
      if nm == ``HAppend.hAppend && isStringConstExpr t1 && isStringConstExpr t2 && isStringConstExpr t3 then
        some (lhs, rhs)
      else none
    | .const nm _, [t1, _, lhs, rhs] =>
      if nm == ``Append.append && isStringConstExpr t1 then
        some (lhs, rhs)
      else none
    | _, _ => none
  | _ => none

private theorem isStringAppendCall_lt {e lhs rhs : Expr} (h : isStringAppendCall e = some (lhs, rhs)) :
    exprSize lhs < exprSize e ∧ exprSize rhs < exprSize e := by
  unfold isStringAppendCall at h
  have hpeel := peelMData_exprSize_le e
  split at h
  · rename_i f0 a0 heq
    rw [heq] at hpeel
    have hargsLt := collectAppSpine_app_args_lt f0 a0
    dsimp only at h
    split at h
    · rename_i nm lvls t1 t2 t3 inst l r hfn hargEq
      split at h
      · injection h with hp
        injection hp with hl hr
        subst hl hr
        have h1 := hargsLt l (by rw [hargEq]; simp)
        have h2 := hargsLt r (by rw [hargEq]; simp)
        omega
      · cases h
    · rename_i nm lvls t1 inst l r hfn hargEq
      split at h
      · injection h with hp
        injection hp with hl hr
        subst hl hr
        have h1 := hargsLt l (by rw [hargEq]; simp)
        have h2 := hargsLt r (by rw [hargEq]; simp)
        omega
      · cases h
    · cases h
  · cases h

/-- Flatten a nested `String` `HAppend`/`Append` chain into its atomic pieces (structurally
    decreasing on `exprSize e`, zero fuel). -/
private def flattenStringAppend (e : Expr) : List Expr :=
  match h : isStringAppendCall e with
  | some (lhs, rhs) =>
    have _ := (isStringAppendCall_lt h).1
    have _ := (isStringAppendCall_lt h).2
    flattenStringAppend lhs ++ flattenStringAppend rhs
  | none => [e]
termination_by exprSize e

private theorem flattenStringAppend_lt (e : Expr) :
    ∀ x ∈ flattenStringAppend e, exprSize x ≤ exprSize e := by
  unfold flattenStringAppend
  split
  · rename_i lhs rhs h
    have hlt := isStringAppendCall_lt h
    intro x hx
    cases List.mem_append.mp hx with
    | inl hl =>
      have := flattenStringAppend_lt lhs x hl
      omega
    | inr hr =>
      have := flattenStringAppend_lt rhs x hr
      omega
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact Nat.le_refl _
termination_by exprSize e

private def isStringLitOrToString (e : Expr) : Bool :=
  match peelMData e with
  | .lit (.strVal _) => true
  | appE@(.app _ _) =>
    match peelMData (collectAppSpineGo appE []).1 with
    | .const nm _ => nm == ``ToString.toString
    | _           => false
  | _ => false

/-- Recover the clean user-written recursive body of a computational definition:
    1. Prefer `<nm>._unsafe_rec` (emitted by Lean 4 for structural, single-arg WF, multi-arg
       `_unary`, and mutual `_mutual` definitions — completely free of `brecOn`/`PSigma`/`PSum`/
       `WellFounded.fix`/`_proof_N` scaffolding).
    2. Otherwise prefer `<nm>._sunfold` if present.
    3. Otherwise unwrap explicit `WellFounded.fix` / `WellFounded.Nat.fix` or `<nm>._unary` /
       `<nm>._mutual` wrappers if present.
    4. Otherwise return `dv.value` directly. -/
private def unwrapWellFoundedStep (e : Expr) : Expr :=
  match peelMData e with
  | .app f0 a0 =>
    let sp := collectAppSpineGo (.app f0 a0) []
    match peelMData sp.1, sp.2 with
    | .const nm _, [_, _, _, stepFn] =>
      if nm == ``WellFounded.Nat.fix then stepFn else e
    | .const nm _, [_, _, _, a4, a5] =>
      if nm == ``WellFounded.fix then a5
      else if nm == ``WellFounded.Nat.fix then a4
      else e
    | .const nm _, [_, _, _, _, stepFn, _] =>
      if nm == ``WellFounded.fix then stepFn else e
    | _, _ => e
  | _ => e

private def recoverDefBody (constMap : Std.HashMap Name ConstantInfo) (nm : Name)
    (dv : DefinitionVal) : Expr :=
  match constMap[nm ++ `_unsafe_rec]? with
  | some (.defnInfo urv) => urv.value
  | _ =>
    match constMap[nm ++ `_sunfold]? with
    | some (.defnInfo sv) => sv.value
    | _ =>
      let stripped := peelMData (stripLams dv.value)
      match stripped.getAppFn with
      | .const c _ =>
        if c == nm ++ `_unary || c == nm ++ `_mutual then
          match constMap[c]? with
          | some (.defnInfo cv) => unwrapWellFoundedStep cv.value
          | _ => unwrapWellFoundedStep dv.value
        else
          unwrapWellFoundedStep dv.value
      | _ => unwrapWellFoundedStep dv.value

/-- Collect constants in deterministic left-to-right DFS encounter order from `e` (DAG-memoized). -/
private def collectConstsDfsOrder (e : Expr)
    (st : Std.HashSet Expr × List Name) : Std.HashSet Expr × List Name :=
  if st.1.contains e then st
  else
    let seen := st.1.insert e
    match e with
    | .const nm _      => (seen, nm :: st.2)
    | .app f a         => collectConstsDfsOrder a (collectConstsDfsOrder f (seen, st.2))
    | .lam _ d b _     => collectConstsDfsOrder b (collectConstsDfsOrder d (seen, st.2))
    | .forallE _ d b _ => collectConstsDfsOrder b (collectConstsDfsOrder d (seen, st.2))
    | .letE _ t v b _  => collectConstsDfsOrder b (collectConstsDfsOrder v (collectConstsDfsOrder t (seen, st.2)))
    | .mdata _ b       => collectConstsDfsOrder b (seen, st.2)
    | .proj _ _ b      => collectConstsDfsOrder b (seen, st.2)
    | _                => (seen, st.2)

/-- Compiler-generated recursion-companion name suffixes stripped when mapping mutual-clique
    references back to their base member name. -/
private def recCompanionSuffixes : List String :=
  ["_unsafe_rec", "_unary", "_mutual"]

/-- Strip compiler-generated recursion-companion suffixes (`_unsafe_rec`, `_unary`, `_mutual`)
    to recover the base mutual-clique member name. -/
private def stripRecCompanionSuffix : Name → Name
  | .str p s => if recCompanionSuffixes.contains s then p else .str p s
  | other    => other

/-- Transitive DFS walk over a mutual-recursion clique starting from `nm`, assigning sibling
    indices in deterministic call-graph discovery order (terminating strictly on
    `cliqueConsts.size - visited.length` via `visitedCardMeasure_lt`, zero fuel). -/
private def walkCliqueDfs
    (constMap : Std.HashMap Name ConstantInfo)
    (cliqueConsts : Std.HashMap Name ConstantInfo)
    (visited : List Name) (hnd : visited.Nodup) (hsub : ∀ n ∈ visited, n ∈ cliqueConsts)
    (orderRev : List Name) (selfMap : Std.HashMap Name Nat) (nextIdx : Nat)
    (stack : List Name) : Std.HashMap Name Nat × List Name × Nat :=
  let insertFamily (m : Std.HashMap Name Nat) (base : Name) (idx : Nat) : Std.HashMap Name Nat :=
    ((((m.insert base idx).insert (base ++ `_unsafe_rec) idx).insert (base ++ `_unary) idx).insert (base ++ `_mutual) idx)
  match stack with
  | [] => (selfMap, orderRev, nextIdx)
  | cur :: rest =>
    match hfind : cliqueConsts[cur]? with
    | none =>
      walkCliqueDfs constMap cliqueConsts visited hnd hsub orderRev selfMap nextIdx rest
    | some (.defnInfo cdv) =>
      if hnot : cur ∉ visited then
        have hmem : cur ∈ cliqueConsts := (Std.HashMap.getElem?_eq_some_iff.mp hfind).1
        have hnd' : (cur :: visited).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
        have hsub' : ∀ n ∈ cur :: visited, n ∈ cliqueConsts := fun n hn =>
          match List.mem_cons.mp hn with
          | .inl heq => heq ▸ hmem
          | .inr htl => hsub n htl
        let (selfMap', orderRev', nextIdx') :=
          if selfMap.contains cur then (selfMap, orderRev, nextIdx)
          else (insertFamily selfMap cur nextIdx, cur :: orderRev, nextIdx + 1)
        let curBody := recoverDefBody constMap cur cdv
        let (_, revConsts) := collectConstsDfsOrder curBody ({}, [])
        let callees :=
          revConsts.reverse.filterMap fun c =>
            let base := stripRecCompanionSuffix c
            if cliqueConsts.contains base && !(cur :: visited).contains base then some base
            else none
        walkCliqueDfs constMap cliqueConsts (cur :: visited) hnd' hsub'
          orderRev' selfMap' nextIdx' (callees ++ rest)
      else
        walkCliqueDfs constMap cliqueConsts visited hnd hsub orderRev selfMap nextIdx rest
    | some _ =>
      walkCliqueDfs constMap cliqueConsts visited hnd hsub orderRev selfMap nextIdx rest
termination_by (cliqueConsts.size - visited.length, stack.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (visitedCardMeasure_lt cliqueConsts visited cur hnd hsub ‹_› ‹_›)
    | (apply Prod.Lex.right; omega)

/-- Build μ-self-recursion canonicalization map together with the deterministic transitive DFS
    mutual-recursion clique list (`[nm, ...]`): maps `nm` (and its `_unsafe_rec`/`_unary`/
    `_mutual` companions) to `0`, and any mutual-clique siblings in `dv.all` in deterministic
    transitive call-graph DFS order to `1, 2, ...`. -/
private def buildSelfRecClique (constMap : Std.HashMap Name ConstantInfo)
    (nm : Name) (dv : DefinitionVal) : Std.HashMap Name Nat × List Name :=
  let insertFamily (m : Std.HashMap Name Nat) (base : Name) (idx : Nat) : Std.HashMap Name Nat :=
    ((((m.insert base idx).insert (base ++ `_unsafe_rec) idx).insert (base ++ `_unary) idx).insert (base ++ `_mutual) idx)
  let m0 := insertFamily {} nm 0
  if dv.all.length ≤ 1 then (m0, [nm])
  else
    let cliqueConsts : Std.HashMap Name ConstantInfo :=
      dv.all.foldl (init := {}) fun m c =>
        match constMap[c]? with
        | some ci => m.insert c ci
        | none    => m
    let (m1, orderRev1, nextIdx) :=
      walkCliqueDfs constMap cliqueConsts [] List.nodup_nil (fun _ h => nomatch h)
        [nm] m0 1 [nm]
    -- Assign any genuinely unreachable clique members deterministically by name order.
    let remaining := (dv.all.filter fun c => !m1.contains c).mergeSort fun a b => a.toString ≤ b.toString
    let (m2, orderRev2, _) :=
      remaining.foldl (init := (m1, orderRev1, nextIdx)) fun (acc, ord, k) c =>
        (insertFamily acc c k, c :: ord, k + 1)
    (m2, orderRev2.reverse)

private def buildSelfRecMap (constMap : Std.HashMap Name ConstantInfo)
    (nm : Name) (dv : DefinitionVal) : Std.HashMap Name Nat :=
  (buildSelfRecClique constMap nm dv).1

/-! ### Section 6: Hash-Consed DAG `DedupeIR` Lowering Engine -/

/-- Pure hash-consing & memoization state threaded through `DedupeIR` lowering (tuple alias;
    zero raw primitives in domain structs):
    `(nodes, kindTable, exprMemo, policyCache, matcherSkelCache)`. -/
private abbrev LowerState :=
  Array IRNode ×
  Std.HashMap IRNodeKind Nat ×
  Std.HashMap Expr Nat ×
  Std.HashMap Name (List ArgSlotPolicy) ×
  Std.HashMap Name Nat

private def initLowerState
    (policyCache : Std.HashMap Name (List ArgSlotPolicy)) : LowerState :=
  (#[], {}, {}, policyCache, {})

private def internNode (st : LowerState) (kind : IRNodeKind) : FiniteCount × LowerState :=
  let (nodes, ktbl, ememo, pcache, mcache) := st
  match ktbl[kind]? with
  | some idx => (FiniteCount.saturate idx, st)
  | none =>
    let idx := nodes.size
    let h := computeKindMerkleHash nodes kind
    let d := computeKindDagNodes nodes kind
    let node : IRNode := {
      kind       := kind
      merkleHash := FiniteCount.ofUInt64 h
      dagNodes   := PosNat.ofProof d (computeKindDagNodes_pos nodes kind)
    }
    let nodes' := nodes.push node
    let ktbl' := ktbl.insert kind idx
    (FiniteCount.saturate idx, (nodes', ktbl', ememo, pcache, mcache))

/-- Render a deterministic canonical structural key of `ir` rooted at `idx` (terminates strictly
    on `idx`, zero fuel). Length-prefixes names and string literals so even guillemet-quoted names
    containing punctuation are strictly injective. Used both for hash-tie breaking in
    `compareNodeId` (insertion-order independence) and to partition hash buckets of size ≥ 2 so
    64-bit hash collisions can never cause a false positive in Engine 1. -/
private def renderCanonicalNodeGo (nodes : Array IRNode) (idx : Nat)
    (seen : Std.HashMap Nat Nat) : String × Std.HashMap Nat Nat :=
  if let some id := seen[idx]? then (s!"@{id}", seen)
  else match nodes[idx]? with
  | none => ("!", seen)
  | some node =>
    let id := seen.size
    let seen0 := seen.insert idx id
    let ch (c : FiniteCount) : StateM (Std.HashMap Nat Nat) String := fun s =>
      if _h : c.val < idx then renderCanonicalNodeGo nodes c.val s else ("!", s)
    let chList (cs : List FiniteCount) : StateM (Std.HashMap Nat Nat) String := do
      pure (",".intercalate (← cs.mapM ch))
    let nmKey (nm : Name) : String :=
      let s := nm.toString
      s!"{s.length}:{s}"
    let (body, seenEnd) := (do
      match node.kind with
      | .bvar k               => pure s!"b{k.val}"
      | .fvar nm              => pure s!"f:{nmKey nm}"
      | .mvar nm              => pure s!"m:{nmKey nm}"
      | .sort .prop           => pure "P"
      | .sort .typeSort       => pure "T"
      | .constRef nm          => pure s!"c:{nmKey nm}"
      | .selfRec k            => pure s!"μ{k.val}"
      | .lit (.natLit v)      => pure s!"n:{v.raw}"
      | .lit (.strLit s)      => pure s!"s:{s.raw.length}:{s.raw}"
      | .lit .emptyStrLit     => pure "s:0:"
      | .app fn args          => pure s!"({← ch fn} {← chList args})"
      | .lam d b              => pure s!"(λ:{← ch d}.{← ch b})"
      | .forallE d b          => pure s!"(∀:{← ch d}.{← ch b})"
      | .letE t v b           => pure s!"(let:{← ch t}={← ch v}.{← ch b})"
      | .proj sn fi tgt       => pure s!"(p:{nmKey sn}.{fi.val} {← ch tgt})"
      | .matchCases sk ds als => pure s!"(M:{← ch sk}[{← chList ds}][{← chList als}])"
      | .interpStr parts      => pure s!"(I:[{← chList parts}])"
      | .symProp .eq l r      => pure s!"(={← ch l},{← ch r})"
      | .symProp .ne l r      => pure s!"(≠{← ch l},{← ch r})"
      | .symProp .iff l r     => pure s!"(↔{← ch l},{← ch r})"
      | .acProp .conj ops     => pure s!"(∧[{← chList ops}])"
      | .acProp .disj ops     => pure s!"(∨[{← chList ops}])"
      | .erasedProp           => pure "∅").run seen0
    (s!"#{id}:{body}", seenEnd)
termination_by idx

private def renderCanonicalNode (nodes : Array IRNode) (idx : Nat) : String :=
  (renderCanonicalNodeGo nodes idx {}).1

/-- Deterministic insertion-order-independent comparison of two `DedupeIR` node IDs within the
    SAME node table (primary key: 64-bit Merkle hash; exact hash-tie breaker via canonical
    structural key so orientation never depends on source/insertion order). -/
private def compareNodeId (nodes : Array IRNode) (a b : FiniteCount) : Ordering :=
  if a.val == b.val then .eq
  else
    let ha := nodeHashAt nodes a
    let hb := nodeHashAt nodes b
    if ha < hb then .lt
    else if ha > hb then .gt
    else compare (renderCanonicalNode nodes a.val) (renderCanonicalNode nodes b.val)

private def nodeIdLe (nodes : Array IRNode) (a b : FiniteCount) : Bool :=
  match compareNodeId nodes a b with
  | .gt => false
  | _   => true

private def orientPair (nodes : Array IRNode) (a b : FiniteCount) : FiniteCount × FiniteCount :=
  if nodeIdLe nodes a b then (a, b) else (b, a)

private def isBinPropApp? (opName : Name) (e : Expr) : Option (Expr × Expr) :=
  match peelMData e with
  | .app f0 a0 =>
    let sp := collectAppSpineGo (.app f0 a0) []
    match peelMData sp.1, sp.2 with
    | .const nm _, [lhs, rhs] => if nm == opName then some (lhs, rhs) else none
    | _, _ => none
  | _ => none

private theorem isBinPropApp_lt {opName : Name} {e lhs rhs : Expr}
    (h : isBinPropApp? opName e = some (lhs, rhs)) :
    exprSize lhs < exprSize e ∧ exprSize rhs < exprSize e := by
  unfold isBinPropApp? at h
  have hpeel := peelMData_exprSize_le e
  split at h
  · rename_i f0 a0 heq
    rw [heq] at hpeel
    have hargs := collectAppSpine_app_args_lt f0 a0
    dsimp only at h
    split at h
    · rename_i nm lvls l r hfn hargEq
      split at h
      · injection h with hp
        injection hp with hl hr
        subst hl hr
        have h1 := hargs l (by rw [hargEq]; simp)
        have h2 := hargs r (by rw [hargEq]; simp)
        omega
      · cases h
    · cases h
  · cases h

/-- Flatten nested binary `opName` (`And` or `Or`) applications structurally. -/
private def flattenBinProp (opName : Name) (e : Expr) : List Expr :=
  match h : isBinPropApp? opName e with
  | some (lhs, rhs) =>
    have _ := (isBinPropApp_lt h).1
    have _ := (isBinPropApp_lt h).2
    flattenBinProp opName lhs ++ flattenBinProp opName rhs
  | none => [e]
termination_by exprSize e

private theorem flattenBinProp_le (opName : Name) (e : Expr) :
    ∀ x ∈ flattenBinProp opName e, exprSize x ≤ exprSize e := by
  unfold flattenBinProp
  split
  · rename_i lhs rhs h
    have hlt := isBinPropApp_lt h
    intro x hx
    cases List.mem_append.mp hx with
    | inl h1 => have := flattenBinProp_le opName lhs x h1; omega
    | inr h2 => have := flattenBinProp_le opName rhs x h2; omega
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _
termination_by exprSize e

private def isEqApp? (e : Expr) : Option (Expr × Expr) :=
  match peelMData e with
  | .app f0 a0 =>
    let sp := collectAppSpineGo (.app f0 a0) []
    match peelMData sp.1, sp.2 with
    | .const nm _, [_, a, b] => if nm == ``Eq then some (a, b) else none
    | _, _ => none
  | _ => none

private theorem isEqApp_lt {e a b : Expr} (h : isEqApp? e = some (a, b)) :
    exprSize a < exprSize e ∧ exprSize b < exprSize e := by
  unfold isEqApp? at h
  have hpeel := peelMData_exprSize_le e
  split at h
  · rename_i f0 a0 heq
    rw [heq] at hpeel
    have hargs := collectAppSpine_app_args_lt f0 a0
    dsimp only at h
    split at h
    · rename_i nm lvls ty l r hfn hargEq
      split at h
      · injection h with hp
        injection hp with ha hb
        subst ha hb
        have h1 := hargs l (by rw [hargEq]; simp)
        have h2 := hargs r (by rw [hargEq]; simp)
        omega
      · cases h
    · cases h
  · cases h

/-- Core well-founded, DAG-memoized `DedupeIR` lowering pass.
    Terminates strictly on `(constMap.size - unfolded.length, exprSize e)` with zero `partial`
    and zero arbitrary fuel (`visitedCardMeasure_lt`). -/
private def lowerExprGo
    (constMap : Std.HashMap Name ConstantInfo)
    (matcherMap : Std.HashMap Name Lean.Meta.MatcherInfo)
    (mode : LoweringMode)
    (diCosmo : Bool)
    (selfRecMap : Std.HashMap Name Nat)
    (unfolded : List Name) (hnd : unfolded.Nodup) (hsub : ∀ n ∈ unfolded, n ∈ constMap)
    (e : Expr) (st : LowerState) : FiniteCount × LowerState :=
  let (nodes0, ktbl0, ememo0, pcache0, mcache0) := st
  match if unfolded.isEmpty then ememo0[e]? else none with
  | some cached => (FiniteCount.saturate cached, st)
  | none =>
    let recordMemo (res : FiniteCount × LowerState) : FiniteCount × LowerState :=
      if unfolded.isEmpty then
        let (rid, (n, k, em, pc, mc)) := res
        (rid, (n, k, em.insert e rid.val, pc, mc))
      else res
    let lowerList (xs : List Expr) (hlt : ∀ x ∈ xs, exprSize x < exprSize e) (cur : LowerState) :
        List FiniteCount × LowerState :=
      let (revIds, stEnd) :=
        xs.attach.foldl (init := (([] : List FiniteCount), cur)) fun (acc, s) ⟨x, hx⟩ =>
          have _ : exprSize x < exprSize e := hlt x hx
          let (id, s') := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub x s
          (id :: acc, s')
      (revIds.reverse, stEnd)
    match hE : e with
    | .mdata _ inner =>
      recordMemo (lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub inner st)
    | .bvar idx =>
      recordMemo (internNode st (.bvar (FiniteCount.saturate idx)))
    | .fvar fid =>
      recordMemo (internNode st (.fvar fid.name))
    | .mvar mid =>
      recordMemo (internNode st (.mvar mid.name))
    | .sort lvl =>
      let sk := match lvl with | .zero => .prop | _ => .typeSort
      recordMemo (internNode st (.sort sk))
    | .lit (.natVal n) =>
      recordMemo (internNode st (.lit (.natLit (NonEmptyText.ofOr "0" (toString n)))))
    | .lit (.strVal s) =>
      let litVal : IrLit :=
        match NonEmptyText.parse s with
        | .ok ne   => .strLit ne
        | .error _ => .emptyStrLit
      recordMemo (internNode st (.lit litVal))
    | .const nm _ =>
      match selfRecMap[nm]? with
      | some k => recordMemo (internNode st (.selfRec (FiniteCount.saturate k)))
      | none   =>
        if (lastNameComponent (userName nm)).startsWith "_sparseCasesOn" then
          match hFind : constMap[nm]? with
          | some (.defnInfo sdv) =>
            if hnot : nm ∉ unfolded then
              have hmem : nm ∈ constMap := (Std.HashMap.getElem?_eq_some_iff.mp hFind).1
              have hnd' : (nm :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
              have hsub' : ∀ n ∈ nm :: unfolded, n ∈ constMap := fun n hn =>
                match List.mem_cons.mp hn with
                | .inl heq => heq ▸ hmem
                | .inr htl => hsub n htl
              recordMemo (lowerExprGo constMap matcherMap mode false {} (nm :: unfolded) hnd' hsub' sdv.value st)
            else recordMemo (internNode st (.constRef nm))
          | _ => recordMemo (internNode st (.constRef nm))
        else recordMemo (internNode st (.constRef nm))
    | .lam _ dom body _ =>
      let (dId, st1) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub dom st
      let (bId, st2) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub body st1
      recordMemo (internNode st2 (.lam dId bId))
    | .forallE _ dom body _ =>
      let (dId, st1) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub dom st
      let (bId, st2) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub body st1
      recordMemo (internNode st2 (.forallE dId bId))
    | .letE _ ty val body _ =>
      let (tId, st1) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub ty st
      let (vId, st2) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub val st1
      let (bId, st3) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub body st2
      recordMemo (internNode st3 (.letE tId vId bId))
    | .proj structName idx target =>
      let (tId, st1) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub target st
      recordMemo (internNode st1 (.proj structName (FiniteCount.saturate idx) tId))
    | .app f0 a0 =>
      -- Check parametric `s!"..."` String HAppend/ToString chain folding first.
      if mode == .parametric && (isStringAppendCall (.app f0 a0)).isSome then
        let flatParts := flattenStringAppend (.app f0 a0)
        if flatParts.any isStringLitOrToString then
          let (nonLitParts, stEnd) :=
            flatParts.attach.foldl (init := (([] : List FiniteCount), st)) fun (acc, s) ⟨p, hp⟩ =>
              let unwrapped := unwrapToStringArg p
              match peelMData unwrapped with
              | .lit (.strVal _) => (acc, s)
              | _ =>
                have hfp : exprSize p ≤ exprSize (.app f0 a0) := flattenStringAppend_lt (.app f0 a0) p hp
                have hunw : exprSize unwrapped ≤ exprSize p := unwrapToStringArg_exprSize_le p
                if hlt : exprSize unwrapped < exprSize (.app f0 a0) then
                  let (pid, s') := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub unwrapped s
                  (pid :: acc, s')
                else (acc, s)
          recordMemo (internNode stEnd (.interpStr nonLitParts.reverse))
        else
          -- Non-interpolated plain string concatenation: fall through to standard app lowering.
          let sp := collectAppSpineGo (.app f0 a0) []
          let fnRaw := sp.1
          let args := sp.2
          have hfnLt : exprSize fnRaw < exprSize (.app f0 a0) := collectAppSpine_app_fn_lt f0 a0
          have hargsLt : ∀ x ∈ args, exprSize x < exprSize (.app f0 a0) := collectAppSpine_app_args_lt f0 a0
          let (fnId, st1) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub fnRaw st
          let (argIds, st2) := lowerList args (by simpa [hE] using hargsLt) st1
          recordMemo (internNode st2 (.app fnId argIds))
      else
        let sp := collectAppSpineGo (.app f0 a0) []
        let fnRaw := sp.1
        let args := sp.2
        have hfnLt : exprSize fnRaw < exprSize (.app f0 a0) := collectAppSpine_app_fn_lt f0 a0
        have hargsLt : ∀ x ∈ args, exprSize x < exprSize (.app f0 a0) := collectAppSpine_app_args_lt f0 a0
        let fnPeeled := peelMData fnRaw
        match fnPeeled with
        | .const c _ =>
          -- Di Cosmo symmetric & AC proposition canonicalization (Channel B).
          if diCosmo && c == ``Eq && args.length == 3 then
            match args with
            | [_, lhs, rhs] =>
              have hl : exprSize lhs < exprSize (.app f0 a0) := hargsLt lhs (by simp)
              have hr : exprSize rhs < exprSize (.app f0 a0) := hargsLt rhs (by simp)
              let (lId, st1) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub lhs st
              let (rId, st2) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub rhs st1
              let (lo, hi) := orientPair st2.1 lId rId
              recordMemo (internNode st2 (.symProp .eq lo hi))
            | _ => recordMemo (internNode st (.constRef c))
          else if diCosmo && c == ``Ne && args.length == 3 then
            match args with
            | [_, lhs, rhs] =>
              have hl : exprSize lhs < exprSize (.app f0 a0) := hargsLt lhs (by simp)
              have hr : exprSize rhs < exprSize (.app f0 a0) := hargsLt rhs (by simp)
              let (lId, st1) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub lhs st
              let (rId, st2) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub rhs st1
              let (lo, hi) := orientPair st2.1 lId rId
              recordMemo (internNode st2 (.symProp .ne lo hi))
            | _ => recordMemo (internNode st (.constRef c))
          else if diCosmo && c == ``Not && args.length == 1 then
            match args with
            | [inner] =>
              have hinnerLt : exprSize inner < exprSize (.app f0 a0) := hargsLt inner (by simp)
              match hEqInner : isEqApp? inner with
              | some (lhs, rhs) =>
                have hl : exprSize lhs < exprSize (.app f0 a0) := by
                  have := (isEqApp_lt hEqInner).1; omega
                have hr : exprSize rhs < exprSize (.app f0 a0) := by
                  have := (isEqApp_lt hEqInner).2; omega
                let (lId, st1) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub lhs st
                let (rId, st2) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub rhs st1
                let (lo, hi) := orientPair st2.1 lId rId
                recordMemo (internNode st2 (.symProp .ne lo hi))
              | none =>
                let (fnId, st1) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub fnRaw st
                let (inId, st2) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub inner st1
                recordMemo (internNode st2 (.app fnId [inId]))
            | _ => recordMemo (internNode st (.constRef c))
          else if diCosmo && c == ``Iff && args.length == 2 then
            match args with
            | [lhs, rhs] =>
              have hl : exprSize lhs < exprSize (.app f0 a0) := hargsLt lhs (by simp)
              have hr : exprSize rhs < exprSize (.app f0 a0) := hargsLt rhs (by simp)
              let (lId, st1) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub lhs st
              let (rId, st2) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub rhs st1
              let (lo, hi) := orientPair st2.1 lId rId
              recordMemo (internNode st2 (.symProp .iff lo hi))
            | _ => recordMemo (internNode st (.constRef c))
          else if diCosmo && (c == ``And || c == ``Or) && args.length == 2 then
            let acOp : AcPropOp := if c == ``And then .conj else .disj
            let opName : Name := if c == ``And then ``And else ``Or
            match args with
            | [lhs, rhs] =>
              have hl : exprSize lhs < exprSize (.app f0 a0) := hargsLt lhs (by simp)
              have hr : exprSize rhs < exprSize (.app f0 a0) := hargsLt rhs (by simp)
              let flat := flattenBinProp opName lhs ++ flattenBinProp opName rhs
              have hflatLt : ∀ x ∈ flat, exprSize x < exprSize (.app f0 a0) := by
                intro x hx
                cases List.mem_append.mp hx with
                | inl h1 => have := flattenBinProp_le opName lhs x h1; omega
                | inr h2 => have := flattenBinProp_le opName rhs x h2; omega
              let (opIds, st1) := lowerList flat (by simpa [hE] using hflatLt) st
              let sortedOps := opIds.mergeSort (nodeIdLe st1.1)
              recordMemo (internNode st1 (.acProp acOp sortedOps))
            | _ => recordMemo (internNode st (.constRef c))
          else
            -- Matcher lowering (`Match.Extension`, `loadExts := false`-safe).
            match matcherMap[c]? with
            | some minfo =>
              let discrStart := minfo.numParams + 1
              let altStart := discrStart + minfo.numDiscrs
              let altEnd := altStart + minfo.numAlts
              if altEnd ≤ args.length then
                let discrExprs := (args.drop discrStart).take minfo.numDiscrs
                let altExprs := (args.drop altStart).take minfo.numAlts
                let extraExprs := args.drop altEnd
                have hdiscrLt : ∀ x ∈ discrExprs, exprSize x < exprSize (.app f0 a0) := fun x hx =>
                  hargsLt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
                have haltLt : ∀ x ∈ altExprs, exprSize x < exprSize (.app f0 a0) := fun x hx =>
                  hargsLt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
                have hextraLt : ∀ x ∈ extraExprs, exprSize x < exprSize (.app f0 a0) := fun x hx =>
                  hargsLt x (List.mem_of_mem_drop hx)
                -- Compute or retrieve the matcher's own pattern-dispatch skeleton (independent of
                -- the matcher's declaring-function name so identical matches across modules collide).
                let (skelId, stSkel) :=
                  match st.2.2.2.2[c]? with
                  | some cachedSkel => (FiniteCount.saturate cachedSkel, st)
                  | none =>
                    match hFind : constMap[c]? with
                    | some (.defnInfo mdv) =>
                      if hnot : c ∉ unfolded then
                        have hmem : c ∈ constMap := (Std.HashMap.getElem?_eq_some_iff.mp hFind).1
                        have hnd' : (c :: unfolded).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
                        have hsub' : ∀ n ∈ c :: unfolded, n ∈ constMap := fun n hn =>
                          match List.mem_cons.mp hn with
                          | .inl heq => heq ▸ hmem
                          | .inr htl => hsub n htl
                        let (sid, (n1, k1, em1, pc1, mc1)) :=
                          lowerExprGo constMap matcherMap mode false {} (c :: unfolded) hnd' hsub' mdv.value st
                        (sid, (n1, k1, em1, pc1, mc1.insert c sid.val))
                      else
                        internNode st (.constRef c)
                    | _ => internNode st (.constRef c)
                let (discrIds, st1) := lowerList discrExprs (by simpa [hE] using hdiscrLt) stSkel
                let (altIds, st2) := lowerList altExprs (by simpa [hE] using haltLt) st1
                let (matchId, st3) := internNode st2 (.matchCases skelId discrIds altIds)
                if extraExprs.isEmpty then
                  recordMemo (matchId, st3)
                else
                  let (extraIds, st4) := lowerList extraExprs (by simpa [hE] using hextraLt) st3
                  recordMemo (internNode st4 (.app matchId extraIds))
              else
                let (fnId, st1) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub fnRaw st
                let (argIds, st2) := lowerList args (by simpa [hE] using hargsLt) st1
                recordMemo (internNode st2 (.app fnId argIds))
            | none =>
              -- Standard constant application with `BinderInfo` & `Prop`-argument erasure.
              let (policies, pcache1) := getArgPolicies constMap st.2.2.2.1 c
              let stP : LowerState := (st.1, st.2.1, st.2.2.1, pcache1, st.2.2.2.2)
              let (fnId, st1) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub fnRaw stP
              let (_, revKept, st2) :=
                args.attach.foldl (init := (policies, ([] : List FiniteCount), st1))
                  fun (ps, acc, cur) ⟨a, haMem⟩ =>
                    let (pol, psRest) :=
                      match ps with
                      | p :: pr => (p, pr)
                      | []      => (.keepExactAndParam, [])
                    have ha : exprSize a < exprSize (.app f0 a0) := hargsLt a haMem
                    if shouldKeepArg mode pol then
                      let (aid, cur') :=
                        lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub a cur
                      (psRest, aid :: acc, cur')
                    else
                      (psRest, acc, cur)
              let keptIds := revKept.reverse
              if keptIds.isEmpty then
                recordMemo (fnId, st2)
              else
                recordMemo (internNode st2 (.app fnId keptIds))
        | _ =>
          let (fnId, st1) := lowerExprGo constMap matcherMap mode diCosmo selfRecMap unfolded hnd hsub fnRaw st
          let (argIds, st2) := lowerList args (by simpa [hE] using hargsLt) st1
          recordMemo (internNode st2 (.app fnId argIds))
termination_by (constMap.size - unfolded.length, exprSize e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (visitedCardMeasure_lt constMap unfolded _ hnd hsub ‹_› ‹_›)
    | (apply Prod.Lex.right; first | assumption | (simp only [exprSize]; omega))

/-- Lower one `Expr` into a hash-consed `DedupeIR`. -/
private def lowerExpr
    (constMap : Std.HashMap Name ConstantInfo)
    (matcherMap : Std.HashMap Name Lean.Meta.MatcherInfo)
    (channel : DedupeChannel)
    (mode : LoweringMode)
    (diCosmo : Bool)
    (selfRecMap : Std.HashMap Name Nat)
    (policyCache : Std.HashMap Name (List ArgSlotPolicy))
    (e : Expr) : DedupeIR × Std.HashMap Name (List ArgSlotPolicy) :=
  let st0 := initLowerState policyCache
  let (rootId, st1) :=
    lowerExprGo constMap matcherMap mode diCosmo selfRecMap
      [] List.nodup_nil (fun _ h => nomatch h) e st0
  ({ channel := channel, mode := mode, nodes := st1.1, root := rootId }, st1.2.2.2.1)

/-! ### Section 7: Di Cosmo / Rittri Outer-Telescope Canonicalization (Channel B) -/

private def peelForallBindersGo (acc : List (Expr × BinderInfo)) : Expr → List (Expr × BinderInfo) × Expr
  | .mdata _ b         => peelForallBindersGo acc b
  | .forallE _ d b bi  => peelForallBindersGo ((d, bi) :: acc) b
  | other              => (acc.reverse, other)

/-- Check whether node `idx` (in a bottom-up `DedupeIR` node array where every child index `< idx`)
    contains a loose `.bvar (target + localDepth)`. Terminates structurally on `idx` (zero fuel). -/
private def irHasLooseBVarAtGo (nodes : Array IRNode) (idx localDepth target : Nat)
    (memo : Std.HashMap (Nat × Nat) Bool) : Bool × Std.HashMap (Nat × Nat) Bool :=
  if let some hit := memo[(idx, localDepth)]? then (hit, memo)
  else match nodes[idx]? with
  | none => (false, memo)
  | some node =>
    let ch (acc : Bool × Std.HashMap (Nat × Nat) Bool) (c : FiniteCount) (d : Nat) :=
      if acc.1 then acc
      else if _h : c.val < idx then irHasLooseBVarAtGo nodes c.val d target acc.2
      else (false, acc.2)
    let chL (acc : Bool × Std.HashMap (Nat × Nat) Bool) (cs : List FiniteCount) (d : Nat) :=
      cs.foldl (init := acc) fun cur c => ch cur c d
    let init := (false, memo)
    let (res, memo') := match node.kind with
      | .bvar k => (k.val == target + localDepth, memo)
      | .fvar _ | .mvar _ | .sort _ | .constRef _ | .selfRec _ | .lit _ | .erasedProp => init
      | .app fn args => chL (ch init fn localDepth) args localDepth
      | .lam d b | .forallE d b => ch (ch init d localDepth) b (localDepth + 1)
      | .letE t v b => ch (ch (ch init t localDepth) v localDepth) b (localDepth + 1)
      | .proj _ _ tgt => ch init tgt localDepth
      | .matchCases sk ds als => chL (chL (ch init sk localDepth) ds localDepth) als localDepth
      | .interpStr parts | .acProp _ parts => chL init parts localDepth
      | .symProp _ l r => ch (ch init l localDepth) r localDepth
    (res, memo'.insert (idx, localDepth) res)
termination_by idx

private def irHasLooseBVarAt (nodes : Array IRNode) (idx localDepth target : Nat) : Bool :=
  (irHasLooseBVarAtGo nodes idx localDepth target {}).1

/-- Remap free de Bruijn indices above `localDepth` in node `idx` according to `remapFree`
    (terminating strictly on `idx`, zero fuel). -/
private def irRemapBVarsGo (srcNodes : Array IRNode) (remapFree : Nat → Nat)
    (idx localDepth : Nat) (st : LowerState) (memo : Std.HashMap (Nat × Nat) FiniteCount) :
    FiniteCount × LowerState × Std.HashMap (Nat × Nat) FiniteCount :=
  if let some hit := memo[(idx, localDepth)]? then (hit, st, memo)
  else match srcNodes[idx]? with
  | none =>
    let (id, st') := internNode st .erasedProp
    (id, st', memo)
  | some node =>
    let mapChild (c : FiniteCount) (d : Nat) (cur : _) :=
      if _h : c.val < idx then irRemapBVarsGo srcNodes remapFree c.val d cur.1 cur.2
      else
        let (cid, s') := internNode cur.1 .erasedProp
        (cid, s', cur.2)
    let mapList (cs : List FiniteCount) (d : Nat) (cur : _) :=
      let (rev, sEnd) := cs.foldl (init := ([], cur)) fun (acc, s) c =>
        let (cid, s') := mapChild c d s
        (cid :: acc, s')
      (rev.reverse, sEnd)
    let internNode (cur : LowerState × Std.HashMap (Nat × Nat) FiniteCount) (k : IRNodeKind) :=
      let (id, s') := Dedupe.internNode cur.1 k
      (id, s', cur.2.insert (idx, localDepth) id)
    let st := (st, memo)
    match node.kind with
    | .bvar k =>
      let newIdx :=
        if k.val < localDepth then k.val
        else localDepth + remapFree (k.val - localDepth)
      internNode st (.bvar (FiniteCount.saturate newIdx))
    | k@(.fvar _) | k@(.mvar _) | k@(.sort _) | k@(.constRef _)
    | k@(.selfRec _) | k@(.lit _) | k@(.erasedProp) => internNode st k
    | .app fn args =>
      let (fn', st1) := mapChild fn localDepth st
      let (args', st2) := mapList args localDepth st1
      internNode st2 (.app fn' args')
    | .lam d b =>
      let (d', st1) := mapChild d localDepth st
      let (b', st2) := mapChild b (localDepth + 1) st1
      internNode st2 (.lam d' b')
    | .forallE d b =>
      let (d', st1) := mapChild d localDepth st
      let (b', st2) := mapChild b (localDepth + 1) st1
      internNode st2 (.forallE d' b')
    | .letE t v b =>
      let (t', st1) := mapChild t localDepth st
      let (v', st2) := mapChild v localDepth st1
      let (b', st3) := mapChild b (localDepth + 1) st2
      internNode st3 (.letE t' v' b')
    | .proj sn fi tgt =>
      let (tgt', st1) := mapChild tgt localDepth st
      internNode st1 (.proj sn fi tgt')
    | .matchCases sk ds als =>
      let (sk', st1) := mapChild sk localDepth st
      let (ds', st2) := mapList ds localDepth st1
      let (als', st3) := mapList als localDepth st2
      internNode st3 (.matchCases sk' ds' als')
    | .interpStr parts =>
      let (parts', st1) := mapList parts localDepth st
      internNode st1 (.interpStr parts')
    | .symProp op l r =>
      let (l', st1) := mapChild l localDepth st
      let (r', st2) := mapChild r localDepth st1
      let (lo, hi) := orientPair st2.1.1 l' r'
      internNode st2 (.symProp op lo hi)
    | .acProp op ops =>
      let (ops', st1) := mapList ops localDepth st
      let sorted := ops'.mergeSort (nodeIdLe st1.1.1)
      internNode st1 (.acProp op sorted)
termination_by idx

private def irRemapBVars (srcNodes : Array IRNode) (remapFree : Nat → Nat)
    (idx localDepth : Nat) (st : LowerState) : FiniteCount × LowerState :=
  let (id, st', _) := irRemapBVarsGo srcNodes remapFree idx localDepth st {}
  (id, st')

/-- Extract top-level conjuncts from a lowered `Prop` hypothesis (`P ∧ Q → R` ≃ `P → Q → R`). -/
private def splitConjHypothesis (nodes : Array IRNode) (id : FiniteCount) : List FiniteCount :=
  match nodes[id.val]? with
  | some n =>
    match n.kind with
    | .acProp .conj ops => ops
    | _                 => [id]
  | none => [id]

/-- Di Cosmo / Rittri canonical lowering for Channel B theorem statements:
    1. Peels the leading `forallE` telescope and lowers each binder domain + conclusion with
       `diCosmo := true` (symmetric `Eq`/`Ne`/`Iff` orientation, AC-sorted `And`/`Or`,
       `.instImplicit`/`Prop`-argument erasure, private-name stripping).
    2. Floats all non-dependent `Prop` hypotheses (not referenced by any later binder domain or
       conclusion) to the end of the telescope, remapping data-binder de Bruijn indices cleanly.
    3. Flattens curried `P ∧ Q` hypotheses and sorts all independent `Prop` hypotheses
       deterministically by `(merkleHash, nodeId)`. -/
private def lowerTheoremSpec
    (constMap : Std.HashMap Name ConstantInfo)
    (matcherMap : Std.HashMap Name Lean.Meta.MatcherInfo)
    (policyCache : Std.HashMap Name (List ArgSlotPolicy))
    (ty : Expr) : DedupeIR × Std.HashMap Name (List ArgSlotPolicy) :=
  let (binders, conclExpr) := peelForallBindersGo [] ty
  let st0 := initLowerState policyCache
  -- Track `binderReturnsProp` along the telescope while lowering each binder domain.
  let (_, loweredBindersRev, stAfterBinders) :=
    binders.foldl
      (init := (([] : List Bool), ([] : List (FiniteCount × Bool)), st0))
      fun (brp, acc, cur) (dom, _bi) =>
        let isPropHyp := isPropTypedDomain constMap brp dom
        let domRetProp := isPropReturnTypeMap constMap dom
        let (domId, cur') :=
          lowerExprGo constMap matcherMap .exact true {}
            [] List.nodup_nil (fun _ h => nomatch h) dom cur
        (domRetProp :: brp, (domId, isPropHyp) :: acc, cur')
  let loweredBinders := loweredBindersRev.reverse.toArray
  let (conclId, stRaw) :=
    lowerExprGo constMap matcherMap .exact true {}
      [] List.nodup_nil (fun _ h => nomatch h) conclExpr stAfterBinders
  let nBinders := loweredBinders.size
  -- Decide which binder positions are independent `Prop` hypotheses (never referenced after them).
  let isIndependentProp (i : Nat) : Bool :=
    match loweredBinders[i]? with
    | none => false
    | some (_, isPropHyp) =>
      if !isPropHyp then false
      else
        let usedInConcl := irHasLooseBVarAt stRaw.1 conclId.val 0 (nBinders - 1 - i)
        if usedInConcl then false
        else
          !(List.range (nBinders - (i + 1))).any fun offset =>
            let j := i + 1 + offset
            match loweredBinders[j]? with
            | some (domJ, _) => irHasLooseBVarAt stRaw.1 domJ.val 0 (j - 1 - i)
            | none           => false
  let keptPositions : Array Nat :=
    (List.range nBinders).foldl (init := #[]) fun acc i =>
      if isIndependentProp i then acc else acc.push i
  let floatedPositions : Array Nat :=
    (List.range nBinders).foldl (init := #[]) fun acc i =>
      if isIndependentProp i then acc.push i else acc
  -- Map original binder position `p` to its new position among `keptPositions`.
  let keptPosMap : Std.HashMap Nat Nat :=
    keptPositions.toList.zipIdx.foldl (init := {}) fun m (origPos, newPos) =>
      m.insert origPos newPos
  let numKept := keptPositions.size
  -- Helper: remap a free de Bruijn index `k` from scope depth `origDepth` to `newDepth`.
  let mkRemap (origDepth newDepth : Nat) (k : Nat) : Nat :=
    if k < origDepth then
      let origPos := origDepth - 1 - k
      match keptPosMap[origPos]? with
      | some newPos => newDepth - 1 - newPos
      | none        => k
    else
      newDepth + (k - origDepth)
  -- Rebuild into a fresh hash-consed `LowerState` (preserving `policyCache`).
  let stCanon0 := initLowerState stRaw.2.2.2.1
  -- 1. Remap each kept binder domain at its new position `newPos`.
  let (keptDomIdsRev, st1) :=
    keptPositions.toList.zipIdx.foldl (init := (([] : List FiniteCount), stCanon0))
      fun (acc, s) (origPos, newPos) =>
        match loweredBinders[origPos]? with
        | some (domId, _) =>
          let (newDomId, s') := irRemapBVars stRaw.1 (mkRemap origPos newPos) domId.val 0 s
          (newDomId :: acc, s')
        | none => (acc, s)
  -- 2. Remap each floated independent `Prop` hypothesis into the final data scope `numKept`,
  --    then flatten top-level `And` conjuncts and sort deterministically.
  let (floatedHypIdsRev, st2) :=
    floatedPositions.toList.foldl (init := (([] : List FiniteCount), st1))
      fun (acc, s) origPos =>
        match loweredBinders[origPos]? with
        | some (domId, _) =>
          let (newHypId, s') := irRemapBVars stRaw.1 (mkRemap origPos numKept) domId.val 0 s
          let splitHyps := splitConjHypothesis s'.1 newHypId
          (splitHyps.reverse ++ acc, s')
        | none => (acc, s)
  let sortedHyps := floatedHypIdsRev.reverse.mergeSort (nodeIdLe st2.1)
  -- 3. Remap conclusion into the final data scope `numKept`, shifting past `sortedHyps.length`
  --    non-dependent `Prop` binders so de Bruijn indices stay well-scoped.
  let hypCount := sortedHyps.length
  let conclRemap (k : Nat) : Nat :=
    mkRemap nBinders numKept k + hypCount
  let (conclCanonId, st3) := irRemapBVars stRaw.1 conclRemap conclId.val 0 st2
  -- 4. Wrap conclusion with sorted independent `Prop` hypotheses (shifted to their exact binder
  --    depth `numKept + idx`), then wrap with kept binders from right to left.
  let (withHypsId, st4) :=
    (sortedHyps.zipIdx.reverse).foldl (init := (conclCanonId, st3)) fun (bodyId, s) (hypId, idx) =>
      -- Hypothesis at index `idx` sits under `idx` preceding floated `Prop` binders.
      let (shiftedHypId, s1) :=
        if idx == 0 then (hypId, s)
        else irRemapBVars s.1 (fun k => k + idx) hypId.val 0 s
      internNode s1 (.forallE shiftedHypId bodyId)
  let (finalRoot, st5) :=
    keptDomIdsRev.foldl (init := (withHypsId, st4)) fun (bodyId, s) domId =>
      internNode s (.forallE domId bodyId)
  ({ channel := .theoremSpec, mode := .exact, nodes := st5.1, root := finalRoot }, st5.2.2.2.1)

/-! ### Section 8: Exact Structural Equivalence Check (Zero Hash-Collision False Positives) -/

private def renderCanonicalIR (ir : DedupeIR) : String :=
  renderCanonicalNode ir.nodes ir.root.val

private def irRootHash (ir : DedupeIR) : UInt64 :=
  nodeHashAt ir.nodes ir.root

/-! ### Section 9: Public Entry Points (Engine 1 + Channel C1 Proof Bloat + `parametricIR`) -/

/-- Default minimum `exactIR` DAG node floor for blocking `duplicateDefinition` (excludes
    trivial 1-line aliases, unit constants, and scalar literals). -/
def defaultMinExactDefNodes : Nat := 8

/-- Default minimum DAG node threshold for Channel C1 `proofBloatHotspots`. -/
def defaultMinProofBloatNodes : Nat := 500

/-- Default cap on Channel C1 `proofBloatHotspots`. -/
def defaultMaxProofBloatHotspots : Nat := 25

/-- Lower one computational definition into its `parametricIR` using precomputed `constMap`
    and `matcherMap` (O(1) amortised setup across whole-repository scans). -/
def lowerCompDefParametricPrepared
    (constMap : Std.HashMap Name ConstantInfo)
    (matcherMap : Std.HashMap Name Lean.Meta.MatcherInfo)
    (nm : Name) (dv : DefinitionVal) : DedupeIR :=
  let body := recoverDefBody constMap nm dv
  let selfRecMap := buildSelfRecMap constMap nm dv
  (lowerExpr constMap matcherMap .compDef .parametric false selfRecMap {} body).1

/-- Lower one computational definition into its `parametricIR` (erasing `.implicit`/`.strictImplicit`
    type args and folding `s!"..."` `HAppend`/`ToString` chains into atomic `.interpStr` nodes). -/
def lowerCompDefParametric (env : Environment) (targetModules : List NonEmptyText)
    (nm : Name) (dv : DefinitionVal) : DedupeIR :=
  let constMap := envConstMap env
  let modSet : Std.HashSet String := targetModules.foldl (fun s m => s.insert m.raw) {}
  let matcherMap := collectMatcherInfoMap env modSet
  lowerCompDefParametricPrepared constMap matcherMap nm dv

private def exactDefGroupLe (a b : ExactDefCloneGroup) : Bool :=
  let aFirst := match a.members with | m :: _ => (m.moduleName.raw, m.declName.raw) | [] => ("", "")
  let bFirst := match b.members with | m :: _ => (m.moduleName.raw, m.declName.raw) | [] => ("", "")
  aFirst.1 < bFirst.1 ||
  (aFirst.1 == bFirst.1 && (aFirst.2 < bFirst.2 || (aFirst.2 == bFirst.2 && a.merkleHash.val ≤ b.merkleHash.val)))

private def exactThmGroupLe (a b : ExactTheoremCloneGroup) : Bool :=
  let aFirst := match a.members with | m :: _ => (m.moduleName.raw, m.declName.raw) | [] => ("", "")
  let bFirst := match b.members with | m :: _ => (m.moduleName.raw, m.declName.raw) | [] => ("", "")
  aFirst.1 < bFirst.1 ||
  (aFirst.1 == bFirst.1 && (aFirst.2 < bFirst.2 || (aFirst.2 == bFirst.2 && a.merkleHash.val ≤ b.merkleHash.val)))

private def proofBloatLe (a b : ProofBloatHotspot) : Bool :=
  a.dagNodes.val > b.dagNodes.val ||
  (a.dagNodes.val == b.dagNodes.val &&
    (a.moduleName.raw < b.moduleName.raw ||
      (a.moduleName.raw == b.moduleName.raw && a.declName.raw ≤ b.declName.raw)))

/-- Partition a hash bucket of size ≥ 2 into exact structural clone sub-groups (zero false
    positives from 64-bit hash collisions). -/
private def partitionExactBucket (items : List (CloneMember × DedupeIR × String)) :
    List (UInt64 × PosNat × List CloneMember) :=
  let byKey : Std.HashMap String (UInt64 × PosNat × List CloneMember) :=
    items.foldl (init := {}) fun acc (mem, ir, key) =>
      match acc[key]? with
      | none => acc.insert key (irRootHash ir, irRootDagNodes ir, [mem])
      | some (h, sz, ms) => acc.insert key (h, sz, mem :: ms)
  byKey.toList.filterMap fun (_, (h, sz, ms)) =>
    if ms.length ≥ 2 then
      some (h, sz, ms.mergeSort cloneMemberLe)
    else none

private def irHasSelfRec (ir : DedupeIR) : SelfRecFlag :=
  if ir.nodes.any fun n => match n.kind with | .selfRec _ => true | _ => false then
    .selfRecursive
  else
    .nonRecursive

private def matcherDiscrInductiveHead (constMap : Std.HashMap Name ConstantInfo)
    (matcherName : Name) (minfo : Lean.Meta.MatcherInfo) : Option Name :=
  match constMap[matcherName]? with
  | none => none
  | some ci =>
    let (doms, _) := peelForallParams ci.type
    match doms[minfo.numParams + 1]? with
    | none => none
    | some d =>
      match (unfoldTypeHead constMap (peelMData d)).getAppFn with
      | .const indNm _ => some indNm
      | _              => none

private def topMatchedInductiveOf (constMap : Std.HashMap Name ConstantInfo)
    (matcherMap : Std.HashMap Name Lean.Meta.MatcherInfo) (e : Expr) : MatchedInductiveTag :=
  match hP : peelMData e with
  | .app f0 a0 =>
    have hpeel : exprSize (.app f0 a0) ≤ exprSize e := hP ▸ peelMData_exprSize_le e
    let sp := collectAppSpineGo (.app f0 a0) []
    have hfnLt : exprSize sp.1 < exprSize e :=
      Nat.lt_of_lt_of_le (collectAppSpine_app_fn_lt f0 a0) hpeel
    have hargsLt : ∀ x ∈ sp.2, exprSize x < exprSize e := fun x hx =>
      Nat.lt_of_lt_of_le (collectAppSpine_app_args_lt f0 a0 x hx) hpeel
    match peelMData sp.1 with
    | .const c _ =>
      match matcherMap[c]? with
      | some minfo =>
        match matcherDiscrInductiveHead constMap c minfo with
        | some indNm => .named indNm
        | none       => .absent
      | none =>
        let foundInArgs := sp.2.attach.findSome? fun ⟨a, ha⟩ =>
          have _ : exprSize a < exprSize e := hargsLt a ha
          match topMatchedInductiveOf constMap matcherMap a with
          | .named nm => some nm
          | .absent   => none
        match foundInArgs with
        | some nm => .named nm
        | none    => .absent
    | _ =>
      have _ : exprSize sp.1 < exprSize e := hfnLt
      match topMatchedInductiveOf constMap matcherMap sp.1 with
      | .named nm => .named nm
      | .absent   =>
        match sp.2.attach.findSome? fun ⟨a, ha⟩ =>
          have _ : exprSize a < exprSize e := hargsLt a ha
          match topMatchedInductiveOf constMap matcherMap a with
          | .named nm => some nm
          | .absent   => none
        with
        | some nm => .named nm
        | none    => .absent
  | .lam _ _ b _ =>
    have _ : exprSize b < exprSize e := by
      have hp := peelMData_exprSize_le e; rw [hP] at hp; simp only [exprSize] at hp; omega
    topMatchedInductiveOf constMap matcherMap b
  | .letE _ _ v b _ =>
    have hv : exprSize v < exprSize e := by
      have hp := peelMData_exprSize_le e; rw [hP] at hp; simp only [exprSize] at hp; omega
    have hb : exprSize b < exprSize e := by
      have hp := peelMData_exprSize_le e; rw [hP] at hp; simp only [exprSize] at hp; omega
    match topMatchedInductiveOf constMap matcherMap v with
    | .named nm => .named nm
    | .absent   => topMatchedInductiveOf constMap matcherMap b
  | .forallE _ _ b _ =>
    have _ : exprSize b < exprSize e := by
      have hp := peelMData_exprSize_le e; rw [hP] at hp; simp only [exprSize] at hp; omega
    topMatchedInductiveOf constMap matcherMap b
  | _ => .absent
termination_by exprSize e

private def hasTypeBinderForall : Expr → Bool
  | .mdata _ inner   => hasTypeBinderForall inner
  | .forallE _ d b _ => isSortExpr d || hasTypeBinderForall b
  | _                => false

/-- Extract inline `WellFounded.fix` / `WellFounded.Nat.fix` step lambdas directly embedded inside
    a computational definition's body (beyond the top-level recovered recursive body). -/
private def collectInlineWfLoops (e : Expr) (acc : List Expr) : List Expr :=
  match e with
  | .mdata _ inner   => collectInlineWfLoops inner acc
  | .lam _ d b _     => collectInlineWfLoops b (collectInlineWfLoops d acc)
  | .forallE _ d b _ => collectInlineWfLoops b (collectInlineWfLoops d acc)
  | .letE _ t v b _  => collectInlineWfLoops b (collectInlineWfLoops v (collectInlineWfLoops t acc))
  | .proj _ _ b      => collectInlineWfLoops b acc
  | .app f0 a0       =>
    let sp := collectAppSpineGo (.app f0 a0) []
    have hfnLt : exprSize sp.1 < exprSize (.app f0 a0) := collectAppSpine_app_fn_lt f0 a0
    have hargsLt : ∀ x ∈ sp.2, exprSize x < exprSize (.app f0 a0) := collectAppSpine_app_args_lt f0 a0
    let acc' :=
      match peelMData sp.1, sp.2 with
      | .const nm _, [_, _, _, stepFn] =>
        if nm == ``WellFounded.Nat.fix then stepFn :: acc else acc
      | .const nm _, [_, _, _, _, stepFn, _] =>
        if nm == ``WellFounded.fix then stepFn :: acc else acc
      | _, _ => acc
    let acc'' := sp.2.attach.foldl (init := acc') fun a ⟨arg, harg⟩ =>
      have _ : exprSize arg < exprSize (.app f0 a0) := hargsLt arg harg
      collectInlineWfLoops arg a
    have _ : exprSize sp.1 < exprSize (.app f0 a0) := hfnLt
    collectInlineWfLoops sp.1 acc''
  | _ => acc
termination_by exprSize e
decreasing_by
  all_goals simp_wf
  all_goals first | assumption | (simp only [exprSize]; omega)

/-- Analyze `targetModules` in `env` across Channel A (`exactDefClones`), Channel B
    (`exactTheoremClones`), Engine 2 (`nearMissClusters`), and Channel C1 (`proofBloatHotspots`)
    in O(N) / sub-linear time (`loadExts := false`-safe).
    The optional `subsumedReexportTheorems` set excludes theorems already reported as
    `reexportWrapperTheorem` so direct re-export wrappers never produce duplicate-tag overlap. -/
def analyzeDedupe
    (env : Environment)
    (targetModules : List NonEmptyText)
    (subsumedReexportTheorems : Std.HashSet Name := {})
    (minExactDefNodes : Nat := defaultMinExactDefNodes)
    (minProofBloatNodes : Nat := defaultMinProofBloatNodes)
    (maxProofBloatHotspots : Nat := defaultMaxProofBloatHotspots)
    (maxNearMissClusters : Nat := AntiUnify.defaultMaxClusters)
    (includeAdvisory : Bool := true) : DedupeReport :=
  let constMap := envConstMap env
  let modSet : Std.HashSet String := targetModules.foldl (fun s m => s.insert m.raw) {}
  let matcherMap := collectMatcherInfoMap env modSet
  let instSet := collectInstanceSet env modSet
  let instUserSet := userNameSet instSet
  -- Collect target declarations deterministically from `env.header.moduleData`.
  let modDataMap : Std.HashMap String ModuleData :=
    (env.header.moduleNames.zip env.header.moduleData).foldl (init := {}) fun m (mn, md) =>
      m.insert mn.toString md
  let sortedMods := (targetModules.mergeSort fun a b => a.raw ≤ b.raw).eraseDups
  let (defCount, thmCount, defBuckets, thmBuckets, bloatList, auTargets, _pcache) :=
    sortedMods.foldl
      (init := (
        (0 : Nat),
        (0 : Nat),
        ({} : Std.HashMap UInt64 (List (CloneMember × DedupeIR × List (DedupeIR × DedupeIR)))),
        ({} : Std.HashMap UInt64 (List (CloneMember × DedupeIR))),
        ([] : List ProofBloatHotspot),
        ([] : List AntiUnifyTarget),
        ({} : Std.HashMap Name (List ArgSlotPolicy))))
      fun acc modNE =>
        match modDataMap[modNE.raw]? with
        | none => acc
        | some md =>
          md.constNames.foldl (init := acc) fun (dc, tc, db, tb, bl, aut, pc) nm =>
            if isStructuralAuxDecl env nm || isCompilerParentInternalAux constMap nm then
              (dc, tc, db, tb, bl, aut, pc)
            else
              match constMap[nm]? with
              | some (.defnInfo dv) =>
                let u := userName nm
                if Lean.isRecCore env nm ||
                   u.hasMacroScopes ||
                   hasNamePrefixIn instSet nm ||
                   hasNamePrefixIn instUserSet u ||
                   hasTypeclassReturnHead (returnTypeOf dv.type) ||
                   isPropOrTypeFormer constMap dv.type then
                  (dc, tc, db, tb, bl, aut, pc)
                else
                  let body := recoverDefBody constMap nm dv
                  let (selfRecMap, cliqueOrder) := buildSelfRecClique constMap nm dv
                  let (bodyIR, pc1) :=
                    lowerExpr constMap matcherMap .compDef .exact false selfRecMap pc body
                  let (typeIR, pc2) :=
                    lowerExpr constMap matcherMap .compDef .exact false {} pc1 dv.type
                  let mem : CloneMember := {
                    declName   := NonEmptyText.ofOr "<decl>" u.toString
                    moduleName := modNE
                  }
                  let bodyNodes := (irRootDagNodes bodyIR).val
                  let (db', pc3) :=
                    if minExactDefNodes ≤ bodyNodes then
                      -- For mutual-recursion cliques (`cliqueOrder.length > 1`), include all
                      -- clique siblings lowered under the same `selfRecMap` so two mutual defs
                      -- collide iff their entire mutual cliques are isomorphic.
                      let (cliquePairsRev, pcClique) :=
                        (cliqueOrder.drop 1).foldl
                          (init := ([(typeIR, bodyIR)], pc2))
                          fun (ps, curPc) sib =>
                            match constMap[sib]? with
                            | some (.defnInfo sdv) =>
                              let sBody := recoverDefBody constMap sib sdv
                              let (sbIR, curPc1) :=
                                lowerExpr constMap matcherMap .compDef .exact false selfRecMap curPc sBody
                              let (stIR, curPc2) :=
                                lowerExpr constMap matcherMap .compDef .exact false {} curPc1 sdv.type
                              ((stIR, sbIR) :: ps, curPc2)
                            | _ => (ps, curPc)
                      let cliquePairs := cliquePairsRev.reverse
                      let combinedHash :=
                        cliquePairs.foldl (init := (0x517cc1b727220a95 : UInt64)) fun h (tIR, bIR) =>
                          mix64 (mix64 h (irRootHash tIR)) (irRootHash bIR)
                      let prev := match db[combinedHash]? with | some xs => xs | none => []
                      (db.insert combinedHash ((mem, bodyIR, cliquePairs) :: prev), pcClique)
                    else (db, pc2)
                  -- Lower stripped `parametricIR` body for Engine 2 near-miss anti-unification.
                  let (aut', pcEnd) :=
                    if !includeAdvisory then (aut, pc3)
                    else
                      let strippedBody := stripLams body
                      let (paramIR, pc4) :=
                        lowerExpr constMap matcherMap .compDef .parametric false selfRecMap pc3 strippedBody
                      let mainAu : AntiUnifyTarget := {
                        member     := mem
                        targetKind := .compDef
                        ir         := paramIR
                        selfRec    := irHasSelfRec paramIR
                        topInduct  := topMatchedInductiveOf constMap matcherMap strippedBody
                      }
                      -- Also extract any inline `WellFounded.fix` step lambdas as `.localRecLoop`.
                      let wfLoops := collectInlineWfLoops strippedBody []
                      wfLoops.zipIdx.foldl (init := (mainAu :: aut, pc4)) fun (ts, curPc) (lp, k) =>
                        let lpBody := stripLams lp
                        let (lpIR, curPc') :=
                          lowerExpr constMap matcherMap .compDef .parametric false {} curPc lpBody
                        let lpMem : CloneMember := {
                          declName   := mem.declName.prepend s!"#loop{k}"
                          moduleName := modNE
                        }
                        let lpTarget : AntiUnifyTarget := {
                          member     := lpMem
                          targetKind := .localRecLoop
                          ir         := lpIR
                          selfRec    := .selfRecursive
                          topInduct  := topMatchedInductiveOf constMap matcherMap lpBody
                        }
                        (lpTarget :: ts, curPc')
                  (dc + 1, tc, db', tb, bl, aut', pcEnd)
              | some (.thmInfo tv) =>
                let u := userName nm
                let bl' :=
                  if !includeAdvisory then bl
                  else
                    let valDag := exprDagNodeCount tv.value
                    let tyDag := exprDagNodeCount tv.type
                    if minProofBloatNodes ≤ valDag then
                      let hotspot : ProofBloatHotspot := {
                        declName     := NonEmptyText.ofOr "<thm>" u.toString
                        moduleName   := modNE
                        dagNodes     := PosNat.ofProof valDag (exprDagNodeCount_pos tv.value)
                        typeDagNodes := PosNat.ofProof tyDag (exprDagNodeCount_pos tv.type)
                        topConstants := topConstAttributions tv.value 5
                      }
                      hotspot :: bl
                    else bl
                if subsumedReexportTheorems.contains nm then
                  (dc, tc + 1, db, tb, bl', aut, pc)
                else
                  let (specIR, pc1) := lowerTheoremSpec constMap matcherMap pc tv.type
                  let h := irRootHash specIR
                  let mem : CloneMember := {
                    declName   := NonEmptyText.ofOr "<thm>" u.toString
                    moduleName := modNE
                  }
                  let prev := match tb[h]? with | some xs => xs | none => []
                  let tb' := tb.insert h ((mem, specIR) :: prev)
                  -- Channel B sibling monomorphic theorems fed to Engine 2 anti-unification.
                  let (aut', pcEnd) :=
                    if includeAdvisory && tv.levelParams.isEmpty && !hasTypeBinderForall tv.type then
                      let (paramSpecIR, pc2) :=
                        lowerExpr constMap matcherMap .theoremSpec .parametric true {} pc1 tv.type
                      let thmTarget : AntiUnifyTarget := {
                        member     := mem
                        targetKind := .theoremSpec
                        ir         := paramSpecIR
                        selfRec    := .nonRecursive
                        topInduct  := .absent
                      }
                      (thmTarget :: aut, pc2)
                    else (aut, pc1)
                  (dc, tc + 1, db, tb', bl', aut', pcEnd)
              | _ => (dc, tc, db, tb, bl, aut, pc)
  -- Engine 1a: exact computational definition clone groups (verified structurally).
  let defGroups : List ExactDefCloneGroup :=
    (defBuckets.toList.flatMap fun (_, bucket) =>
      if bucket.length < 2 then []
      else
        let keyed := bucket.map fun (mem, bodyIR, cliquePairs) =>
          let fullKey := ";;".intercalate (cliquePairs.map fun (tIR, bIR) =>
            renderCanonicalIR tIR ++ "||" ++ renderCanonicalIR bIR)
          (mem, bodyIR, fullKey)
        (partitionExactBucket keyed).map fun (h, sz, members) =>
          { merkleHash := FiniteCount.ofUInt64 h, irNodes := sz, members := members }).mergeSort exactDefGroupLe
  -- Engine 1b: exact Di Cosmo theorem statement clone groups (verified structurally).
  let thmGroups : List ExactTheoremCloneGroup :=
    (thmBuckets.toList.flatMap fun (_, bucket) =>
      if bucket.length < 2 then []
      else
        let keyed := bucket.map fun (mem, specIR) =>
          (mem, specIR, renderCanonicalIR specIR)
        (partitionExactBucket keyed).map fun (h, sz, members) =>
          { merkleHash := FiniteCount.ofUInt64 h, irNodes := sz, members := members }).mergeSort exactThmGroupLe
  -- Engine 2 & Engine 3 + Channel C1 (skipped in blocking-only `checkDedupe` mode).
  let (nearMissClusters, stitchAbstractions, hotspots) :=
    if !includeAdvisory then ([], [], [])
    else
      let auReport := AntiUnify.analyzeNearMissClones auTargets maxNearMissClusters
      let stitchItems : List (CloneMember × DedupeIR) :=
        auTargets.filterMap fun t =>
          match t.targetKind with
          | .compDef => some (t.member, t.ir)
          | _        => none
      let stitchReport := Stitch.analyzeStitchAbstractions stitchItems
      let hs := (bloatList.mergeSort proofBloatLe).take maxProofBloatHotspots
      (auReport.clusters, stitchReport.abstractions, hs)
  { scannedCompDefs    := FiniteCount.saturate defCount
    scannedTheorems    := FiniteCount.saturate thmCount
    exactDefClones     := defGroups
    exactTheoremClones := thmGroups
    nearMissClusters   := nearMissClusters
    stitchAbstractions := stitchAbstractions
    proofBloatHotspots      := hotspots
    proofBloatHotspotsTotal := FiniteCount.saturate bloatList.length }

private def renderCloneMembers (ms : List CloneMember) : String :=
  ", ".intercalate (ms.map fun m => s!"{m.moduleName.raw}.{m.declName.raw}")

private def primaryMemberTarget (ms : List CloneMember) : String :=
  match ms with
  | m :: _ => m.declName.raw
  | []     => "<clone>"

/-- Lift one `ExactDefCloneGroup` into a blocking `TypeDoctrine.ViolationKind`. -/
def defCloneGroupToViolation (g : ExactDefCloneGroup) : ViolationKind :=
  mkViol .duplicateDefinition (primaryMemberTarget g.members)
    s!"exact α/μ duplicate computational definition ({g.irNodes.val} IR nodes) shared by {g.members.length} declarations: {renderCloneMembers g.members}"

/-- Lift one `ExactTheoremCloneGroup` into a blocking `TypeDoctrine.ViolationKind`. -/
def thmCloneGroupToViolation (g : ExactTheoremCloneGroup) : ViolationKind :=
  mkViol .duplicateTheoremStatement (primaryMemberTarget g.members)
    s!"duplicate theorem statement (modulo Di Cosmo canonicalization) shared by {g.members.length} theorems: {renderCloneMembers g.members}"

/-- Convert a `DedupeReport` into blocking Engine 1 `ViolationKind`s (`duplicateDefinition` and
    `duplicateTheoremStatement`), strictly excluding Channel C1 `proofBloatHotspots`. -/
def reportToBlockingViolations (rep : DedupeReport) : List ViolationKind :=
  rep.exactDefClones.map defCloneGroupToViolation ++
  rep.exactTheoremClones.map thmCloneGroupToViolation

/-- Collect theorem `Name`s already flagged by `ProofQuality` with `.reexportWrapperTheorem` so
    direct re-export wrappers emit `.reexportWrapperTheorem` cleanly without redundant
    `.duplicateTheoremStatement` tag overlap. -/
def collectReexportSubsumedNames (env : Environment) (targetModules : List NonEmptyText)
    (proofQualityViols : List ViolationKind) : Std.HashSet Name :=
  let reexportTargets : Std.HashSet String :=
    proofQualityViols.foldl (init := {}) fun s v =>
      if v.tag == .reexportWrapperTheorem then s.insert v.target.raw else s
  if reexportTargets.isEmpty then {}
  else
    let modSet : Std.HashSet String := targetModules.foldl (fun s m => s.insert m.raw) {}
    foldConstants env {} fun acc nm ci =>
      match ci with
      | .thmInfo _ =>
        if isInModuleSet env modSet nm && reexportTargets.contains (userName nm).toString then
          acc.insert nm
        else acc
      | _ => acc

/-- Single authoritative Slice-1 blocking deduplication checker wired into `aspergillus check`.
    Enforces: INV-DEDUPE-01 -/
def checkDedupe
    (env : Environment)
    (targetModules : List NonEmptyText)
    (proofQualityViols : List ViolationKind := []) : List ViolationKind :=
  let subsumed := collectReexportSubsumedNames env targetModules proofQualityViols
  reportToBlockingViolations (analyzeDedupe env targetModules subsumed (includeAdvisory := false))

/-! ### Section 10: Kernel Theorems (Standard Axioms Only, Zero `sorry`) -/

@[simp] theorem defCloneGroupToViolation_tag (g : ExactDefCloneGroup) :
    (defCloneGroupToViolation g).tag = .duplicateDefinition := rfl

@[simp] theorem thmCloneGroupToViolation_tag (g : ExactTheoremCloneGroup) :
    (thmCloneGroupToViolation g).tag = .duplicateTheoremStatement := rfl

/-- Channel C1 `proofBloatHotspots` output is strictly bounded by `maxProofBloatHotspots`. -/
theorem analyzeDedupe_proofBloat_bounded
    (env : Environment) (targetModules : List NonEmptyText)
    (subsumed : Std.HashSet Name) (minDef minBloat maxHotspots : Nat) :
    (analyzeDedupe env targetModules subsumed minDef minBloat maxHotspots).proofBloatHotspots.length ≤
      maxHotspots := by
  unfold analyzeDedupe
  exact List.length_take_le _ _

/-- Exact finding-count conservation: `reportToBlockingViolations` emits one blocking violation
    per `exactDefClones` group plus one per `exactTheoremClones` group, and zero from
    `proofBloatHotspots`.
    Enforces: INV-DEDUPE-01 -/
theorem reportToBlockingViolations_length_eq (rep : DedupeReport) :
    (reportToBlockingViolations rep).length =
      rep.exactDefClones.length + rep.exactTheoremClones.length := by
  simp [reportToBlockingViolations]

/-- Every violation emitted by `reportToBlockingViolations` carries strictly one of the two
    Engine 1 blocking tags (`duplicateDefinition` or `duplicateTheoremStatement`). -/
theorem reportToBlockingViolations_tags (rep : DedupeReport) (v : ViolationKind)
    (hv : v ∈ reportToBlockingViolations rep) :
    v.tag = .duplicateDefinition ∨ v.tag = .duplicateTheoremStatement := by
  unfold reportToBlockingViolations at hv
  cases List.mem_append.mp hv with
  | inl hDef =>
    rcases List.mem_map.mp hDef with ⟨g, _, rfl⟩
    exact .inl rfl
  | inr hThm =>
    rcases List.mem_map.mp hThm with ⟨g, _, rfl⟩
    exact .inr rfl

/-- Blocking violations are empty iff both exact-clone channels are empty (independent of
    `proofBloatHotspots`). -/
theorem reportToBlockingViolations_eq_nil_iff (rep : DedupeReport) :
    reportToBlockingViolations rep = [] ↔
      rep.exactDefClones = [] ∧ rep.exactTheoremClones = [] := by
  simp [reportToBlockingViolations]

end AspergillusV2.Dedupe
