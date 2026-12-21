import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport

/-!
  Pure `InfoTree`-sliced deterministic proof shrinking and outer fixpoint termination
  (`AspergillusV2.Temper.ShrinkProof`, `INV-TEMP-07`).

  - Fixed deterministic tactic lattice in strict cost order:
    `rfl`, `decide`, `simp only [<used-lemmas>]`, `simp`, `omega`, `grind`, `aesop`.
  - Strict structural acceptance gate (`ShrinkGateHolds` / `evaluateShrinkGate`):
    1. Standard axioms only (refuses `sorryAx`, `Lean.ofReduceBool`, custom axioms).
    2. Strictly fewer CST syntax nodes (`afterCstNodes < beforeCstNodes`).
    3. Non-increasing `DedupeIR` proof-DAG nodes (`afterDagNodes ≤ beforeDagNodes`).
    4. Deterministic heartbeat ceiling (`afterHeartbeats * 100 ≤ beforeHeartbeats * 110`).
  - Pure outer fixpoint termination (`INV-TEMP-07`) over the well-founded lexicographic rank
    `(openFindingsAndClusters, totalCstNodes, totalSourceBytes)` with zero fuel and zero `partial`.

  Invariants:
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `unsafe`, zero `sorry`, zero fuel.
  - Zero raw primitives in any domain `structure` or `inductive` field.
  - Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AspergillusV2.Temper.ShrinkProof

open AspergillusV2.Types.Values
open AspergillusV2.SyntaxPatch
open AspergillusV2.ShellSupport

/-! ### Section 1: Fixed Deterministic Tactic Lattice (Zero Raw Primitives) -/

/-- Closed deterministic tactic lattice probed in strict cost order over closed single-goal
    `InfoTree` tactic spans. -/
inductive ShrinkTactic where
  | rflTac
  | decideTac
  | simpOnlyTac (usedLemmas : List NonEmptyText)
  | simpTac
  | omegaTac
  | grindTac
  | aesopTac
  deriving Repr, BEq, DecidableEq

namespace ShrinkTactic

/-- Strict deterministic cost rank of each lattice entry. -/
def costRank : ShrinkTactic → Nat
  | .rflTac        => 0
  | .decideTac     => 1
  | .simpOnlyTac _ => 2
  | .simpTac       => 3
  | .omegaTac      => 4
  | .grindTac      => 5
  | .aesopTac      => 6

/-- Render the exact surface tactic syntax for in-process candidate probing. -/
def render : ShrinkTactic → NonEmptyText
  | .rflTac        => NonEmptyText.ofLiteral "rfl"
  | .decideTac     => NonEmptyText.ofLiteral "decide"
  | .simpOnlyTac ls =>
    let body := String.intercalate ", " (ls.map (·.raw))
    NonEmptyText.ofOr "simp only []" s!"simp only [{body}]"
  | .simpTac       => NonEmptyText.ofLiteral "simp"
  | .omegaTac      => NonEmptyText.ofLiteral "omega"
  | .grindTac      => NonEmptyText.ofLiteral "grind"
  | .aesopTac      => NonEmptyText.ofLiteral "aesop"

/-- Full deterministic tactic lattice in strict ascending cost order. -/
def baseLattice (usedLemmas : List NonEmptyText) : List ShrinkTactic :=
  let simpOnly := if usedLemmas.isEmpty then [] else [.simpOnlyTac usedLemmas]
  [.rflTac, .decideTac] ++ simpOnly ++ [.simpTac, .omegaTac, .grindTac, .aesopTac]

theorem baseLattice_cost_sorted (usedLemmas : List NonEmptyText) :
    (baseLattice usedLemmas).Pairwise (fun a b => a.costRank < b.costRank) := by
  unfold baseLattice
  split <;> simp [costRank]

end ShrinkTactic

/-! ### Section 2: Strict Structural Proof-Shrink Acceptance Gate -/

/-- Closed axiom verification outcome for a candidate proof elaboration. -/
inductive ProofAxiomVerdict where
  | standardOnly
  | nonStandard (badAxioms : List BadAxiomUsage)
  deriving Repr, BEq, DecidableEq

/-- Deterministic structural metrics measured for a baseline or candidate proof. -/
structure ProofMetrics where
  cstNodes   : FiniteCount
  dagNodes   : FiniteCount
  heartbeats : FiniteCount
  axioms     : ProofAxiomVerdict
  deriving Repr, BEq, DecidableEq

/-- Closed reason a candidate proof replacement was refused by `evaluateShrinkGate`. -/
inductive ShrinkRejectionReason where
  | nonStandardAxiom
  | cstNotStrictlySmaller
  | dagExploded
  | heartbeatExceeded
  deriving Repr, BEq, DecidableEq

/-- Exact four-part acceptance predicate for `Temper.ShrinkProof`:
    1. Standard axioms only (`after.axioms = .standardOnly`).
    2. Strictly fewer CST syntax nodes (`after.cstNodes < before.cstNodes`).
    3. Non-increasing `DedupeIR` proof-DAG nodes (`after.dagNodes ≤ before.dagNodes`).
    4. Deterministic `1.10x` heartbeat bound (`after.heartbeats * 100 ≤ before.heartbeats * 110`). -/
def ShrinkGateHolds (before after : ProofMetrics) : Prop :=
  after.axioms = .standardOnly ∧
  after.cstNodes.val < before.cstNodes.val ∧
  after.dagNodes.val ≤ before.dagNodes.val ∧
  after.heartbeats.val * 100 ≤ before.heartbeats.val * 110

instance decShrinkGateHolds (before after : ProofMetrics) :
    Decidable (ShrinkGateHolds before after) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Closed outcome of evaluating the four-part structural shrink gate. -/
inductive ShrinkGateVerdict where
  | accepted
  | rejected (reasons : List ShrinkRejectionReason)
  deriving Repr, BEq, DecidableEq

/-- Collect every violated criterion (empty iff `ShrinkGateHolds before after`). -/
def shrinkViolations (before after : ProofMetrics) : List ShrinkRejectionReason :=
  let r1 := match after.axioms with | .standardOnly => [] | .nonStandard _ => [.nonStandardAxiom]
  let r2 := if after.cstNodes.val < before.cstNodes.val then [] else [.cstNotStrictlySmaller]
  let r3 := if after.dagNodes.val ≤ before.dagNodes.val then [] else [.dagExploded]
  let r4 := if after.heartbeats.val * 100 ≤ before.heartbeats.val * 110 then [] else [.heartbeatExceeded]
  r1 ++ r2 ++ r3 ++ r4

/-- Evaluate the strict four-part proof-shrink acceptance gate. -/
def evaluateShrinkGate (before after : ProofMetrics) : ShrinkGateVerdict :=
  let vs := shrinkViolations before after
  if vs.isEmpty then .accepted else .rejected vs

theorem evaluateShrinkGate_accepted_iff (before after : ProofMetrics) :
    evaluateShrinkGate before after = .accepted ↔ ShrinkGateHolds before after := by
  unfold evaluateShrinkGate ShrinkGateHolds shrinkViolations
  cases after.axioms <;>
    by_cases hCst : after.cstNodes.val < before.cstNodes.val <;>
    by_cases hDag : after.dagNodes.val ≤ before.dagNodes.val <;>
    by_cases hHb : after.heartbeats.val * 100 ≤ before.heartbeats.val * 110 <;>
    simp [hCst, hDag, hHb]

private theorem evaluateShrinkGate_of_mem_violations (before after : ProofMetrics)
    (r : ShrinkRejectionReason) (hr : r ∈ shrinkViolations before after) :
    evaluateShrinkGate before after = .rejected (shrinkViolations before after) := by
  unfold evaluateShrinkGate
  have hne : (shrinkViolations before after).isEmpty = false := by
    cases hv : shrinkViolations before after with
    | nil => rw [hv] at hr; cases hr
    | cons _ _ => rfl
  simp [hne]

theorem evaluateShrinkGate_refuses_nonstandard_axiom (before after : ProofMetrics)
    (bad : List BadAxiomUsage) (hAx : after.axioms = .nonStandard bad) :
    ∃ rs, evaluateShrinkGate before after = .rejected rs ∧ .nonStandardAxiom ∈ rs := by
  have hr : .nonStandardAxiom ∈ shrinkViolations before after := by
    unfold shrinkViolations; simp [hAx]
  exact ⟨shrinkViolations before after, evaluateShrinkGate_of_mem_violations before after _ hr, hr⟩

theorem evaluateShrinkGate_refuses_non_shrinking_cst (before after : ProofMetrics)
    (hCst : before.cstNodes.val ≤ after.cstNodes.val) :
    ∃ rs, evaluateShrinkGate before after = .rejected rs ∧ .cstNotStrictlySmaller ∈ rs := by
  have hNotLt : ¬ after.cstNodes.val < before.cstNodes.val := by omega
  have hr : .cstNotStrictlySmaller ∈ shrinkViolations before after := by
    unfold shrinkViolations; cases after.axioms <;> simp [hNotLt]
  exact ⟨shrinkViolations before after, evaluateShrinkGate_of_mem_violations before after _ hr, hr⟩

theorem evaluateShrinkGate_refuses_dag_explosion (before after : ProofMetrics)
    (hDag : before.dagNodes.val < after.dagNodes.val) :
    ∃ rs, evaluateShrinkGate before after = .rejected rs ∧ .dagExploded ∈ rs := by
  have hNotLe : ¬ after.dagNodes.val ≤ before.dagNodes.val := by omega
  have hr : .dagExploded ∈ shrinkViolations before after := by
    unfold shrinkViolations; cases after.axioms <;> simp [hNotLe]
  exact ⟨shrinkViolations before after, evaluateShrinkGate_of_mem_violations before after _ hr, hr⟩

theorem evaluateShrinkGate_refuses_heartbeat_excess (before after : ProofMetrics)
    (hHb : before.heartbeats.val * 110 < after.heartbeats.val * 100) :
    ∃ rs, evaluateShrinkGate before after = .rejected rs ∧ .heartbeatExceeded ∈ rs := by
  have hNotLe : ¬ after.heartbeats.val * 100 ≤ before.heartbeats.val * 110 := by omega
  have hr : .heartbeatExceeded ∈ shrinkViolations before after := by
    unfold shrinkViolations; cases after.axioms <;> simp [hNotLe]
  exact ⟨shrinkViolations before after, evaluateShrinkGate_of_mem_violations before after _ hr, hr⟩

/-- Accepted proof-shrink replacement carrying its proof witness of `ShrinkGateHolds`. -/
structure AcceptedShrink where
  span        : ByteSpan
  tactic      : ShrinkTactic
  replacement : SourceBytes
  before      : ProofMetrics
  after       : ProofMetrics
  gateHolds   : ShrinkGateHolds before after
  deriving Repr

instance : BEq AcceptedShrink :=
  ⟨fun a b =>
    a.span == b.span && a.tactic == b.tactic && a.replacement == b.replacement &&
      a.before == b.before && a.after == b.after⟩

/-- Audit record for a rejected proof-shrink probe. -/
structure RejectedShrink where
  span    : ByteSpan
  tactic  : ShrinkTactic
  before  : ProofMetrics
  after   : ProofMetrics
  reasons : List ShrinkRejectionReason
  deriving Repr, BEq

/-- Summary report returned by `AspergillusV2Shell.TemperBundleShrinkOps.runShrinkProofPass`
    (zero raw primitives). -/
structure ShrinkPassReport where
  accepted         : List AcceptedShrink
  rejected         : List RejectedShrink
  beforeMetrics    : ProofMetrics
  afterMetrics     : ProofMetrics
  beforeSource     : SourceBytes
  afterSource      : SourceBytes
  contractionBytes : ByteOffset
  deriving Repr, BEq

/-! ### Section 3: Bottom-Up Closed `InfoTree` Tactic Span Selection -/

private def dedupTacticSpans : List TacticSnapshot → List TacticSnapshot
  | snaps =>
    (snaps.foldl (init := (([] : List TacticSnapshot), ({} : Std.HashSet (Nat × Nat))))
      fun (acc, seen) s =>
        let key := (s.span.startByte.val, s.span.endByte.val)
        if seen.contains key then (acc, seen)
        else (s :: acc, seen.insert key)).1.reverse

private theorem dedupTacticSpans_all_imp (p : TacticSnapshot → Prop) (snaps : List TacticSnapshot)
    (hAll : ∀ s ∈ snaps, p s) : ∀ s ∈ dedupTacticSpans snaps, p s := by
  unfold dedupTacticSpans
  suffices h : ∀ (xs : List TacticSnapshot) (acc : List TacticSnapshot) (seen : Std.HashSet (Nat × Nat)),
      (∀ s ∈ xs, p s) → (∀ s ∈ acc, p s) →
      ∀ s ∈ (xs.foldl (fun (st : List TacticSnapshot × Std.HashSet (Nat × Nat)) x =>
        if st.2.contains (x.span.startByte.val, x.span.endByte.val) then st
        else (x :: st.1, st.2.insert (x.span.startByte.val, x.span.endByte.val))) (acc, seen)).1, p s by
    intro s hs
    exact h snaps [] {} hAll (fun _ hx => by cases hx) s (List.mem_reverse.mp hs)
  intro xs
  induction xs with
  | nil => intro acc _ _ hAcc s hs; exact hAcc s hs
  | cons x rest ih =>
    intro acc seen hXs hAcc s hs
    dsimp only [List.foldl_cons] at hs
    split at hs
    · exact ih acc seen (fun y hy => hXs y (List.mem_cons_of_mem _ hy)) hAcc s hs
    · refine ih (x :: acc) _ (fun y hy => hXs y (List.mem_cons_of_mem _ hy)) ?_ s hs
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · exact hXs y List.mem_cons_self
      · exact hAcc y hm

/-- Select closed, metavariable-contained single-goal tactic spans ordered strictly bottom-up
    (smallest span length first; ties broken by later `startByte` first so inner/later tactics
    run before outer enclosing spans). -/
def selectClosedTacticSpans (snaps : List TacticSnapshot) : List TacticSnapshot :=
  let closed := snaps.filter TacticSnapshot.isClosedContained
  let deduped := dedupTacticSpans closed
  deduped.mergeSort fun a b =>
    a.span.len < b.span.len ||
      (a.span.len == b.span.len && a.span.startByte.val ≥ b.span.startByte.val)

theorem selectClosedTacticSpans_all_closedContained (snaps : List TacticSnapshot) :
    ∀ s ∈ selectClosedTacticSpans snaps, s.isClosedContained = true := by
  intro s hs
  unfold selectClosedTacticSpans at hs
  have hmem : s ∈ dedupTacticSpans (snaps.filter TacticSnapshot.isClosedContained) := by
    exact (List.mem_mergeSort.mp hs)
  exact dedupTacticSpans_all_imp (fun t => t.isClosedContained = true) _
    (fun t ht => (List.mem_filter.mp ht).2) s hmem

/-- True iff `needle` occurs as a substring of `haystack`. -/
def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- True iff `rhs` (trimmed) is empty or already a single-token terminal tactic. -/
def isTrivialLatticeTactic (rhs : String) : Bool :=
  let t := rhs.trimAscii.toString
  t.isEmpty || t == "rfl" || t == "decide" || t == "simp" ||
    t == "omega" || t == "grind" || t == "aesop" ||
    t == "trivial" || t == "assumption" || t == "contradiction"

/-- True iff a tactic source slice is non-trivial enough to be worth probing in the shrink
    lattice (skips empty slices, already-terminal single-token lattice tactics such as
    `rfl`, `decide`, `simp`, `omega`, `grind`, `aesop`, and tiny single-step rewrites like
    `rw [h]` that cannot meaningfully shrink without slowing compilation). -/
def isShrinkableTacticSlice (slice : String) : Bool :=
  let t := slice.trimAscii.toString
  if isTrivialLatticeTactic t then false
  else
    hasSubstr t "\n" || hasSubstr t ";" || hasSubstr t "·" ||
      hasSubstr t "have" || hasSubstr t "calc" || t.utf8ByteSize ≥ 20

/-- Filter `selectClosedTacticSpans` down to multi-step / non-trivial proof spans that can
    strictly shrink under the tactic lattice. -/
def selectShrinkableTacticSpans (src : SourceBytes) (snaps : List TacticSnapshot) :
    List TacticSnapshot :=
  (selectClosedTacticSpans snaps).filter fun s =>
    let sliceBytes := src.raw.extract s.span.startByte.val s.span.endByte.val
    match String.fromUTF8? sliceBytes with
    | some str => isShrinkableTacticSlice str
    | none     => false

theorem selectShrinkableTacticSpans_all_closedContained (src : SourceBytes)
    (snaps : List TacticSnapshot) :
    ∀ s ∈ selectShrinkableTacticSpans src snaps, s.isClosedContained = true := by
  intro s hs
  exact selectClosedTacticSpans_all_closedContained snaps s (List.mem_filter.mp hs).1

/-! ### Section 4: Outer Fixpoint Termination (`INV-TEMP-07`) -/

/-- Closed enumeration of the five ordered `Temper` passes. -/
inductive TemperPassKind where
  | contraction
  | localCleanup
  | hoist
  | bundle
  | shrinkProof
  deriving Repr, BEq, DecidableEq

namespace TemperPassKind

def all : List TemperPassKind :=
  [.contraction, .localCleanup, .hoist, .bundle, .shrinkProof]

def code : TemperPassKind → NonEmptyText
  | .contraction  => NonEmptyText.ofLiteral "contraction"
  | .localCleanup => NonEmptyText.ofLiteral "localCleanup"
  | .hoist        => NonEmptyText.ofLiteral "hoist"
  | .bundle       => NonEmptyText.ofLiteral "bundle"
  | .shrinkProof  => NonEmptyText.ofLiteral "shrinkProof"

theorem mem_all (p : TemperPassKind) : p ∈ all := by
  cases p <;> simp [all]

theorem all_nodup : all.Nodup := by decide

theorem code_injective (a b : TemperPassKind) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

end TemperPassKind

/-- Closed lexicographic outer fixpoint rank `(openFindingsAndClusters, totalCstNodes, totalSourceBytes)`
    (`INV-TEMP-07`). -/
structure TemperFixpointRank where
  openFindingsAndClusters : FiniteCount
  totalCstNodes           : FiniteCount
  totalSourceBytes        : FiniteCount
  deriving Repr, BEq, DecidableEq

/-- Map `TemperFixpointRank` into its right-nested lexicographic natural-number triple. -/
def rankTriple (r : TemperFixpointRank) : Nat × (Nat × Nat) :=
  (r.openFindingsAndClusters.val, (r.totalCstNodes.val, r.totalSourceBytes.val))

/-- Strict lexicographic ordering on `TemperFixpointRank` (`INV-TEMP-07`). -/
def TemperRankLt (after before : TemperFixpointRank) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (rankTriple after) (rankTriple before)

instance decTemperRankLt (after before : TemperFixpointRank) :
    Decidable (TemperRankLt after before) := by
  unfold TemperRankLt rankTriple
  rw [Prod.lex_def, Prod.lex_def]
  infer_instance

/-- Explicit arithmetic characterization of `TemperRankLt`. -/
theorem temperRankLt_iff (after before : TemperFixpointRank) :
    TemperRankLt after before ↔
      after.openFindingsAndClusters.val < before.openFindingsAndClusters.val ∨
      (after.openFindingsAndClusters.val = before.openFindingsAndClusters.val ∧
        after.totalCstNodes.val < before.totalCstNodes.val) ∨
      (after.openFindingsAndClusters.val = before.openFindingsAndClusters.val ∧
        after.totalCstNodes.val = before.totalCstNodes.val ∧
        after.totalSourceBytes.val < before.totalSourceBytes.val) := by
  unfold TemperRankLt rankTriple
  rw [Prod.lex_def, Prod.lex_def]
  constructor
  · rintro (h1 | ⟨he1, h2 | ⟨he2, h3⟩⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨he1, h2⟩)
    · exact Or.inr (Or.inr ⟨he1, he2, h3⟩)
  · rintro (h1 | ⟨he1, h2⟩ | ⟨he1, he2, h3⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨he1, Or.inl h2⟩
    · exact Or.inr ⟨he1, Or.inr ⟨he2, h3⟩⟩

/-- `TemperRankLt` is strictly well-founded (zero fuel required for outer fixpoint recursion). -/
theorem temperRankLt_wellFounded : WellFounded TemperRankLt := by
  have wfInner : WellFounded (Prod.Lex (· < ·) (· < ·) : Nat × Nat → Nat × Nat → Prop) :=
    ⟨fun ⟨a, b⟩ => Prod.lexAccessible (Nat.lt_wfRel.wf.apply a) (Nat.lt_wfRel.wf.apply) b⟩
  have wfOuter : WellFounded (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) :
      Nat × (Nat × Nat) → Nat × (Nat × Nat) → Prop) :=
    ⟨fun ⟨a, b⟩ => Prod.lexAccessible (Nat.lt_wfRel.wf.apply a) wfInner.apply b⟩
  exact InvImage.wf rankTriple wfOuter

/-- Reflexive-transitive closure of `TemperRankLt` for fixpoint monotonicity proofs. -/
def TemperRankLe (after before : TemperFixpointRank) : Prop :=
  after = before ∨ TemperRankLt after before

theorem temperRankLt_trans {a b c : TemperFixpointRank}
    (hab : TemperRankLt a b) (hbc : TemperRankLt b c) : TemperRankLt a c := by
  rw [temperRankLt_iff] at hab hbc ⊢
  rcases hab with h1 | ⟨he1, h2⟩ | ⟨he1, he2, h3⟩ <;>
    rcases hbc with g1 | ⟨ge1, g2⟩ | ⟨ge1, ge2, g3⟩ <;> omega

theorem temperRankLe_trans {a b c : TemperFixpointRank}
    (hab : TemperRankLe a b) (hbc : TemperRankLe b c) : TemperRankLe a c := by
  rcases hab with rfl | hlt1
  · exact hbc
  · rcases hbc with rfl | hlt2
    · exact Or.inr hlt1
    · exact Or.inr (temperRankLt_trans hlt1 hlt2)

/-- Outcome of one outer fixpoint iteration over
    `Contraction → Local → Hoist → Bundle → ShrinkProof`. -/
inductive TemperFixpointStepOutcome (cur : TemperFixpointRank) where
  | converged
  | progressed (pass : TemperPassKind) (next : TemperFixpointRank)
      (decreases : TemperRankLt next cur)

/-- Recorded trace of a converged outer fixpoint execution. -/
structure TemperFixpointResult where
  finalRank    : TemperFixpointRank
  appliedPasses : List TemperPassKind
  deriving Repr, BEq, DecidableEq

/-- Well-founded outer fixpoint driver over `Contraction → Local → Hoist → Bundle → ShrinkProof`
    with zero fuel and zero `partial` (`INV-TEMP-07`). -/
private def runTemperFixpointGo (step : (cur : TemperFixpointRank) → TemperFixpointStepOutcome cur)
    (cur : TemperFixpointRank) (acc : List TemperPassKind) : TemperFixpointResult :=
  temperRankLt_wellFounded.fix
    (C := fun _ => List TemperPassKind → TemperFixpointResult)
    (fun c ih a =>
      match step c with
      | .converged => { finalRank := c, appliedPasses := a.reverse }
      | .progressed pass next hDec => ih next hDec (pass :: a))
    cur acc

def runTemperFixpoint (step : (cur : TemperFixpointRank) → TemperFixpointStepOutcome cur)
    (init : TemperFixpointRank) : TemperFixpointResult :=
  runTemperFixpointGo step init []

/-- True iff a `TemperFixpointStepOutcome` represents a converged fixpoint. -/
def TemperFixpointStepOutcome.isConverged {cur : TemperFixpointRank} :
    TemperFixpointStepOutcome cur → Prop
  | .converged => True
  | .progressed _ _ _ => False

/-- Outer fixpoint termination & monotonicity theorem (`INV-TEMP-07`):
    Every call to `runTemperFixpoint` terminates in finitely many strictly rank-decreasing steps
    at a converged rank `res.finalRank` satisfying `TemperRankLe res.finalRank init` and
    `(step res.finalRank).isConverged`.
    Enforces: INV-TEMP-07 -/
theorem temperFixpoint_terminates
    (step : (cur : TemperFixpointRank) → TemperFixpointStepOutcome cur)
    (init : TemperFixpointRank) :
    let res := runTemperFixpoint step init
    TemperRankLe res.finalRank init ∧ (step res.finalRank).isConverged := by
  suffices h : ∀ (cur : TemperFixpointRank) (acc : List TemperPassKind),
      TemperRankLe (runTemperFixpointGo step cur acc).finalRank cur ∧
      (step (runTemperFixpointGo step cur acc).finalRank).isConverged from
    h init []
  intro cur
  induction cur using temperRankLt_wellFounded.induction with
  | h cur ih =>
    intro acc
    have hEq : runTemperFixpointGo step cur acc =
        match step cur with
        | .converged => { finalRank := cur, appliedPasses := acc.reverse }
        | .progressed pass next _hDec => runTemperFixpointGo step next (pass :: acc) := by
      unfold runTemperFixpointGo
      rw [WellFounded.fix_eq]
    cases hStep : step cur with
    | converged =>
      have hRes : runTemperFixpointGo step cur acc =
          { finalRank := cur, appliedPasses := acc.reverse } := by
        simpa [hStep] using hEq
      have hFin : (runTemperFixpointGo step cur acc).finalRank = cur :=
        congrArg TemperFixpointResult.finalRank hRes
      refine ⟨Or.inl hFin, ?_⟩
      rw [hFin, hStep]
      trivial
    | progressed pass next hDec =>
      have hRes : runTemperFixpointGo step cur acc =
          runTemperFixpointGo step next (pass :: acc) := by
        simpa [hStep] using hEq
      have hFin : (runTemperFixpointGo step cur acc).finalRank =
          (runTemperFixpointGo step next (pass :: acc)).finalRank :=
        congrArg TemperFixpointResult.finalRank hRes
      obtain ⟨hLe, hConv⟩ := ih next hDec (pass :: acc)
      refine ⟨?_, ?_⟩
      · rw [hFin]; exact temperRankLe_trans hLe (Or.inr hDec)
      · rw [hFin]; exact hConv

end AspergillusV2.Temper.ShrinkProof
