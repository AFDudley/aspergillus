import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.SyntaxPatch
import AspergillusV2.ShellSupport

/-!
  Pure `InfoTree`- and `Expr`-driven deterministic proof shrinking and outer fixpoint termination
  (`AspergillusV2.Temper.ShrinkProof`, `INV-TEMP-07`).

  - Correct-by-construction tactic planner (`planGoalTactics`) derived strictly from each closed
    single-goal `TacticSnapshot.goalClass` (`ReflexiveHeadClass`, `GoalGroundness`,
    `ArithPresence`, `TacticSpanRole`, `UnusedLetState`, `subproofUsedLemmas`) and command CST size:
    `rfl`, `decide`, `simp only [<subproof-used-lemmas>]`, `simp`, `simp_all`, `omega`, `grind`,
    `grind [<subproof-used-lemmas>]`, `aesop`.
  - Witnessed goal/branch selection (`selectWitnessedGoalSpans`) restricting candidates strictly
    to closed, metavariable-contained `goalRoot`/`branchRoot` spans carrying a structural
    `ShrinkTargetWitness` (zero string-scraping heuristics, zero `nestedStep` probing).
  - Strict structural acceptance gate (`ShrinkGateHolds` / `evaluateShrinkGate`):
    1. Standard axioms only (refuses `sorryAx`, `Lean.ofReduceBool`, custom axioms).
    2. Strictly fewer CST syntax nodes (`afterCstNodes < beforeCstNodes`).
    3. Bounded non-explosion `DedupeIR` proof-DAG gate:
       `afterDagNodes ≤ beforeDagNodes ∨ (afterCstNodes * 2 ≤ beforeCstNodes ∧ afterDagNodes * 100 ≤ beforeDagNodes * 125)`.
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
  | simpAllTac
  | omegaTac
  | grindTac
  | grindWithLemmasTac (usedLemmas : List NonEmptyText)
  | aesopTac
  deriving Repr, BEq, DecidableEq

namespace ShrinkTactic

/-- Strict deterministic cost rank of each lattice entry. -/
def costRank : ShrinkTactic → Nat
  | .rflTac               => 0
  | .decideTac            => 1
  | .simpOnlyTac _        => 2
  | .simpTac              => 3
  | .simpAllTac           => 4
  | .omegaTac             => 5
  | .grindTac             => 6
  | .grindWithLemmasTac _ => 7
  | .aesopTac             => 8

/-- Render the exact surface tactic syntax for in-process candidate probing. -/
def render : ShrinkTactic → NonEmptyText
  | .rflTac        => NonEmptyText.ofLiteral "rfl"
  | .decideTac     => NonEmptyText.ofLiteral "decide"
  | .simpOnlyTac ls =>
    let body := String.intercalate ", " (ls.map (·.raw))
    NonEmptyText.ofOr "simp only []" s!"simp only [{body}]"
  | .simpTac       => NonEmptyText.ofLiteral "simp"
  | .simpAllTac    => NonEmptyText.ofLiteral "simp_all"
  | .omegaTac      => NonEmptyText.ofLiteral "omega"
  | .grindTac      => NonEmptyText.ofLiteral "grind"
  | .grindWithLemmasTac ls =>
    let body := String.intercalate ", " (ls.map (·.raw))
    NonEmptyText.ofOr "grind" s!"grind [{body}]"
  | .aesopTac      => NonEmptyText.ofLiteral "aesop"

/-- Correct-by-construction tactic plan derived strictly from `snap.goalClass` and `cmdCstNodes`,
    emitted in strict ascending `costRank` order.
    - `.rflTac` iff `reflexiveHead == .reflexive`.
    - `.decideTac` iff `groundness == .groundClosed`.
    - `.simpOnlyTac subproofUsedLemmas` iff `!subproofUsedLemmas.isEmpty`.
    - `.simpTac` iff `!subproofUsedLemmas.isEmpty || reflexiveHead == .reflexive`.
    - `.simpAllTac` on `goalRoot`/`branchRoot`.
    - `.omegaTac` iff `arithPresence == .hasLinearArith`.
    - `.grindTac` on `goalRoot`/`branchRoot` (no CST size cap; tightly heartbeat-capped by
      `probeHeartbeatCap`), followed by `.grindWithLemmasTac subproofUsedLemmas` iff
      `!subproofUsedLemmas.isEmpty`; `.aesopTac` strictly when `gc.aesop == .aesopImported`. -/
def planGoalTactics (snap : TacticSnapshot) (_cmdCstNodes : Nat) : List ShrinkTactic :=
  let gc := snap.goalClass
  let isRoot := gc.spanRole == .goalRoot || gc.spanRole == .branchRoot
  let rflPart := if gc.reflexiveHead == .reflexive then [ShrinkTactic.rflTac] else []
  let decidePart := if gc.groundness == .groundClosed then [ShrinkTactic.decideTac] else []
  let simpOnlyPart :=
    if !gc.subproofUsedLemmas.isEmpty then [ShrinkTactic.simpOnlyTac gc.subproofUsedLemmas] else []
  let simpPart :=
    if !gc.subproofUsedLemmas.isEmpty || gc.reflexiveHead == .reflexive then [ShrinkTactic.simpTac]
    else []
  let simpAllPart := if isRoot then [ShrinkTactic.simpAllTac] else []
  let omegaPart := if gc.arithPresence == .hasLinearArith then [ShrinkTactic.omegaTac] else []
  let heavyPart :=
    if isRoot then
      ShrinkTactic.grindTac ::
        ((if !gc.subproofUsedLemmas.isEmpty then
            [ShrinkTactic.grindWithLemmasTac gc.subproofUsedLemmas]
          else []) ++
         (if gc.aesop == .aesopImported then [ShrinkTactic.aesopTac] else []))
    else []
  rflPart ++ decidePart ++ simpOnlyPart ++ simpPart ++ simpAllPart ++ omegaPart ++ heavyPart

private theorem pairwise_append_strict {α : Type} (r : α → α → Prop) {xs ys : List α}
    (hx : xs.Pairwise r) (hy : ys.Pairwise r) (hcross : ∀ a ∈ xs, ∀ b ∈ ys, r a b) :
    (xs ++ ys).Pairwise r :=
  List.pairwise_append.mpr ⟨hx, hy, hcross⟩

/-- Every tactic plan emitted by `planGoalTactics` is strictly sorted by ascending `costRank`.
    Enforces: INV-TEMP-07 -/
theorem planGoalTactics_cost_sorted (snap : TacticSnapshot) (cmdCstNodes : Nat) :
    (planGoalTactics snap cmdCstNodes).Pairwise (fun a b => a.costRank < b.costRank) := by
  unfold planGoalTactics
  let gc := snap.goalClass
  let isRoot := gc.spanRole == .goalRoot || gc.spanRole == .branchRoot
  have h0 : (if gc.reflexiveHead == .reflexive then [ShrinkTactic.rflTac] else []).Pairwise
      (fun a b => a.costRank < b.costRank) := by split <;> simp
  have h1 : (if gc.groundness == .groundClosed then [ShrinkTactic.decideTac] else []).Pairwise
      (fun a b => a.costRank < b.costRank) := by split <;> simp
  have h2 : (if !gc.subproofUsedLemmas.isEmpty then [ShrinkTactic.simpOnlyTac gc.subproofUsedLemmas] else []).Pairwise
      (fun a b => a.costRank < b.costRank) := by split <;> simp
  have h3 : (if !gc.subproofUsedLemmas.isEmpty || gc.reflexiveHead == .reflexive then [ShrinkTactic.simpTac] else []).Pairwise
      (fun a b => a.costRank < b.costRank) := by split <;> simp
  have h3a : (if isRoot then [ShrinkTactic.simpAllTac] else []).Pairwise
      (fun a b => a.costRank < b.costRank) := by split <;> simp
  have h4 : (if gc.arithPresence == .hasLinearArith then [ShrinkTactic.omegaTac] else []).Pairwise
      (fun a b => a.costRank < b.costRank) := by split <;> simp
  let heavy :=
    if isRoot then
      ShrinkTactic.grindTac ::
        ((if !gc.subproofUsedLemmas.isEmpty then
            [ShrinkTactic.grindWithLemmasTac gc.subproofUsedLemmas]
          else []) ++
         (if gc.aesop == .aesopImported then [ShrinkTactic.aesopTac] else []))
    else []
  have h5 : heavy.Pairwise (fun a b => a.costRank < b.costRank) := by
    dsimp only [heavy]
    split
    · refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with hb | hb <;>
          (split at hb <;> simp_all [ShrinkTactic.costRank])
      · refine pairwise_append_strict _ (by split <;> simp) (by split <;> simp) ?_
        intro a ha b hb
        split at ha <;> split at hb <;> simp_all [ShrinkTactic.costRank]
    · simp
  have h01 := pairwise_append_strict _ h0 h1 (by intro a ha b hb; split at ha <;> split at hb <;> simp_all [ShrinkTactic.costRank])
  have h23 := pairwise_append_strict _ h2 h3 (by intro a ha b hb; split at ha <;> split at hb <;> simp_all [ShrinkTactic.costRank])
  have h3a4 := pairwise_append_strict _ h3a h4 (by intro a ha b hb; split at ha <;> split at hb <;> simp_all [ShrinkTactic.costRank])
  have hHeavyGe : ∀ b ∈ heavy, 6 ≤ b.costRank := by
    intro b hb
    dsimp only [heavy] at hb
    split at hb <;> simp_all
    rcases hb with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [ShrinkTactic.costRank]
  have h3a45 := pairwise_append_strict _ h3a4 h5 (by
    intro a ha b hb
    have haLt : a.costRank ≤ 5 := by
      rcases List.mem_append.mp ha with ha | ha <;>
        (split at ha <;> simp_all [ShrinkTactic.costRank])
    have hbGe := hHeavyGe b hb
    omega)
  have h0123 := pairwise_append_strict _ h01 h23 (by
    intro a ha b hb
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb <;>
      (split at ha <;> split at hb <;> simp_all [ShrinkTactic.costRank]))
  have hAll := pairwise_append_strict _ h0123 h3a45 (by
    intro a ha b hb
    have haLt : a.costRank ≤ 3 := by
      rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp ha with ha | ha <;>
        (split at ha <;> simp_all [ShrinkTactic.costRank])
    have hbGe : 4 ≤ b.costRank := by
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb <;>
          (split at hb <;> simp_all [ShrinkTactic.costRank])
      · have := hHeavyGe b hb; omega
    omega)
  simpa only [List.append_assoc] using hAll

private theorem not_mem_ite_list {α : Type} {c : Prop} [Decidable c] {x : α} {xs : List α}
    (h : x ∉ xs) : x ∉ (if c then xs else []) := by
  split <;> simp [h]

/-- Non-reflexive goals never receive `.rflTac`.
    Enforces: INV-TEMP-07 -/
theorem planGoalTactics_no_rfl_of_nonReflexive (snap : TacticSnapshot) (cmdCstNodes : Nat)
    (h : snap.goalClass.reflexiveHead = .nonReflexive) :
    ShrinkTactic.rflTac ∉ planGoalTactics snap cmdCstNodes := by
  have hNe : (snap.goalClass.reflexiveHead == .reflexive) = false := by rw [h]; rfl
  simp only [planGoalTactics, hNe, Bool.false_eq_true, ↓reduceIte, List.mem_append,
    List.not_mem_nil, false_or]
  rintro (((((h1 | h2) | h3) | h3a) | h4) | h5)
  · exact not_mem_ite_list (by simp) h1
  · exact not_mem_ite_list (by simp) h2
  · exact not_mem_ite_list (by simp) h3
  · exact not_mem_ite_list (by simp) h3a
  · exact not_mem_ite_list (by simp) h4
  · exact not_mem_ite_list (by simp) h5

/-- Open goals with free variables or metavariables never receive `.decideTac`.
    Enforces: INV-TEMP-07 -/
theorem planGoalTactics_no_decide_of_open (snap : TacticSnapshot) (cmdCstNodes : Nat)
    (h : snap.goalClass.groundness = .hasFreeVars) :
    ShrinkTactic.decideTac ∉ planGoalTactics snap cmdCstNodes := by
  have hNe : (snap.goalClass.groundness == .groundClosed) = false := by rw [h]; rfl
  simp only [planGoalTactics, hNe, Bool.false_eq_true, ↓reduceIte, List.mem_append,
    List.not_mem_nil, or_false]
  rintro (((((h1 | h2) | h3) | h3a) | h4) | h5)
  · exact not_mem_ite_list (by simp) h1
  · exact not_mem_ite_list (by simp) h2
  · exact not_mem_ite_list (by simp) h3
  · exact not_mem_ite_list (by simp) h3a
  · exact not_mem_ite_list (by simp) h4
  · exact not_mem_ite_list (by simp) h5

/-- Non-arithmetic goals (with no arithmetic local hypotheses) never receive `.omegaTac`.
    Enforces: INV-TEMP-07 -/
theorem planGoalTactics_no_omega_of_nonArith (snap : TacticSnapshot) (cmdCstNodes : Nat)
    (h : snap.goalClass.arithPresence = .noLinearArith) :
    ShrinkTactic.omegaTac ∉ planGoalTactics snap cmdCstNodes := by
  have hNe : (snap.goalClass.arithPresence == .hasLinearArith) = false := by rw [h]; rfl
  simp only [planGoalTactics, hNe, Bool.false_eq_true, ↓reduceIte, List.mem_append,
    List.not_mem_nil, or_false]
  rintro (((((h1 | h2) | h3) | h3a) | h4) | h5)
  · exact not_mem_ite_list (by simp) h1
  · exact not_mem_ite_list (by simp) h2
  · exact not_mem_ite_list (by simp) h3
  · exact not_mem_ite_list (by simp) h3a
  · exact not_mem_ite_list (by simp) h4
  · exact not_mem_ite_list (by simp) h5

/-- Heavy search tactics (`.grindTac`, `.grindWithLemmasTac _`, `.aesopTac`) are never planned
    for `nestedStep` spans.
    Enforces: INV-TEMP-07 -/
theorem planGoalTactics_no_heavy_on_nested (snap : TacticSnapshot) (cmdCstNodes : Nat)
    (h : snap.goalClass.spanRole = .nestedStep) :
    ShrinkTactic.grindTac ∉ planGoalTactics snap cmdCstNodes ∧
    (∀ ls, ShrinkTactic.grindWithLemmasTac ls ∉ planGoalTactics snap cmdCstNodes) ∧
    ShrinkTactic.aesopTac ∉ planGoalTactics snap cmdCstNodes := by
  have hG : (snap.goalClass.spanRole == .goalRoot) = false := by rw [h]; rfl
  have hB : (snap.goalClass.spanRole == .branchRoot) = false := by rw [h]; rfl
  refine ⟨?_, fun ls => ?_, ?_⟩ <;>
  · simp only [planGoalTactics, hG, hB, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, List.append_nil, List.mem_append]
    rintro ((((h1 | h2) | h3) | h4) | h5)
    · exact not_mem_ite_list (by simp) h1
    · exact not_mem_ite_list (by simp) h2
    · exact not_mem_ite_list (by simp) h3
    · exact not_mem_ite_list (by simp) h4
    · exact not_mem_ite_list (by simp) h5

/-- `.grindWithLemmasTac` is never planned when `subproofUsedLemmas` is empty.
    Enforces: INV-TEMP-07 -/
theorem planGoalTactics_no_grindWithLemmas_of_empty (snap : TacticSnapshot) (cmdCstNodes : Nat)
    (ls : List NonEmptyText) (h : snap.goalClass.subproofUsedLemmas = []) :
    ShrinkTactic.grindWithLemmasTac ls ∉ planGoalTactics snap cmdCstNodes := by
  simp only [planGoalTactics, h, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, List.nil_append, List.mem_append]
  rintro ((((((hm | hm) | hm) | hm) | hm) | hm) | hm)
  all_goals first | exact List.not_mem_nil hm | exact not_mem_ite_list (by simp) hm

/-- Root/branch spans with non-empty `subproofUsedLemmas` receive `.grindWithLemmasTac`.
    Enforces: INV-TEMP-07 -/
theorem planGoalTactics_has_grindWithLemmas_of_root_nonEmpty (snap : TacticSnapshot)
    (cmdCstNodes : Nat)
    (hRoot : snap.goalClass.spanRole = .goalRoot ∨ snap.goalClass.spanRole = .branchRoot)
    (hNonEmpty : snap.goalClass.subproofUsedLemmas ≠ []) :
    ShrinkTactic.grindWithLemmasTac snap.goalClass.subproofUsedLemmas ∈
      planGoalTactics snap cmdCstNodes := by
  have hIsRoot :
      (snap.goalClass.spanRole == .goalRoot || snap.goalClass.spanRole == .branchRoot) = true := by
    rcases hRoot with h | h <;> rw [h] <;> rfl
  have hNe : (!snap.goalClass.subproofUsedLemmas.isEmpty) = true := by
    cases hLs : snap.goalClass.subproofUsedLemmas with
    | nil => exact absurd hLs hNonEmpty
    | cons _ _ => rfl
  simp [planGoalTactics, hIsRoot, hNe]

/-- Environments that do not import `Aesop` never receive `.aesopTac`.
    Enforces: INV-TEMP-07 -/
theorem planGoalTactics_no_aesop_of_unimported (snap : TacticSnapshot) (cmdCstNodes : Nat)
    (h : snap.goalClass.aesop = .noAesop) :
    ShrinkTactic.aesopTac ∉ planGoalTactics snap cmdCstNodes := by
  have hNo : (snap.goalClass.aesop == .aesopImported) = false := by rw [h]; rfl
  simp only [planGoalTactics, hNo, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_append]
  rintro ((((((h1 | h2) | h3) | h3a) | h4) | h5) | h6)
  · exact not_mem_ite_list (by simp) h1
  · exact not_mem_ite_list (by simp) h2
  · exact not_mem_ite_list (by simp) h3
  · exact not_mem_ite_list (by simp) h3a
  · exact not_mem_ite_list (by simp) h4
  · exact not_mem_ite_list (by simp) h5
  · exact not_mem_ite_list (by simp) h6

/-- Strict deterministic per-tactic heartbeat cap for candidate probing:
    cheap tactics get up to `max 25000 (origHb * 2)`, while heavy search tactics
    (`grind`, `grind [...]`, `aesop`) are tightly capped at
    `min 35000 (max 10000 (origHb * 11 / 10 + 2000))`. -/
def probeHeartbeatCap (tac : ShrinkTactic) (origHb maxHeartbeatsPerProbe : Nat) : Nat :=
  match tac with
  | .grindTac | .grindWithLemmasTac _ | .aesopTac =>
    Nat.min 35000 (Nat.max 10000 ((origHb * 11) / 10 + 2000))
  | .rflTac | .decideTac | .simpOnlyTac _ | .simpTac | .simpAllTac | .omegaTac =>
    Nat.min maxHeartbeatsPerProbe (Nat.max 25000 (origHb * 2))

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

/-- Bounded non-explosion proof-DAG gate: accepts non-increasing DAG node counts, OR ≥50% CST
    collapse with ≤25% DAG overhead. -/
def dagGateHolds (before after : ProofMetrics) : Prop :=
  after.dagNodes.val ≤ before.dagNodes.val ∨
    (after.cstNodes.val * 2 ≤ before.cstNodes.val ∧
     after.dagNodes.val * 100 ≤ before.dagNodes.val * 125)

instance decDagGateHolds (before after : ProofMetrics) :
    Decidable (dagGateHolds before after) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

/-- Exact four-part acceptance predicate for `Temper.ShrinkProof`:
    1. Standard axioms only (`after.axioms = .standardOnly`).
    2. Strictly fewer CST syntax nodes (`after.cstNodes < before.cstNodes`).
    3. Bounded non-explosion `DedupeIR` proof-DAG gate (`dagGateHolds before after`).
    4. Deterministic `1.10x` heartbeat bound (`after.heartbeats * 100 ≤ before.heartbeats * 110`). -/
def ShrinkGateHolds (before after : ProofMetrics) : Prop :=
  after.axioms = .standardOnly ∧
  after.cstNodes.val < before.cstNodes.val ∧
  dagGateHolds before after ∧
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
  let r3 := if dagGateHolds before after then [] else [.dagExploded]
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
    by_cases hDag : dagGateHolds before after <;>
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
    (hDag : ¬ dagGateHolds before after) :
    ∃ rs, evaluateShrinkGate before after = .rejected rs ∧ .dagExploded ∈ rs := by
  have hr : .dagExploded ∈ shrinkViolations before after := by
    unfold shrinkViolations; cases after.axioms <;> simp [hDag]
  exact ⟨shrinkViolations before after, evaluateShrinkGate_of_mem_violations before after _ hr, hr⟩

theorem evaluateShrinkGate_refuses_dag_over_25pct (before after : ProofMetrics)
    (hDag : before.dagNodes.val * 125 < after.dagNodes.val * 100) :
    ∃ rs, evaluateShrinkGate before after = .rejected rs ∧ .dagExploded ∈ rs :=
  evaluateShrinkGate_refuses_dag_explosion before after (by unfold dagGateHolds; omega)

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

/-- Structural witness justifying probing a closed `goalRoot` or `branchRoot` tactic span. -/
inductive ShrinkTargetWitness where
  | rewrittenByEarlierPass
  | proofBloatHotspot
  | unusedProofLet
  | multiStepBlock
  deriving Repr, BEq, DecidableEq

/-- Classify whether a closed `goalRoot`/`branchRoot` tactic snapshot carries a structural
    `ShrinkTargetWitness` worth probing:
    - Always rejects `nestedStep` and 1-step proofs (`stepCount < 2`).
    - Accepts `stepCount ≥ 2` when the subproof has an unused `letE`/beta-redex or the enclosing
      declaration was rewritten by an earlier pass / flagged as a `proofBloatHotspot`.
    - Accepts `stepCount ≥ 3` otherwise. -/
def classifyShrinkWitness (snap : TacticSnapshot) (declRewrittenOrBloated : Bool)
    (isBloatHotspot : Bool := false) : Option ShrinkTargetWitness :=
  let gc := snap.goalClass
  if gc.spanRole == .nestedStep then none
  else if gc.hasUnusedProofLet == .hasUnusedLet && gc.stepCount.val ≥ 2 then
    some .unusedProofLet
  else if declRewrittenOrBloated && gc.stepCount.val ≥ 2 then
    some (if isBloatHotspot then .proofBloatHotspot else .rewrittenByEarlierPass)
  else if gc.stepCount.val ≥ 3 then
    some .multiStepBlock
  else
    none

/-- Filter `selectClosedTacticSpans` strictly down to closed, metavariable-contained
    `goalRoot` and `branchRoot` spans carrying a structural `ShrinkTargetWitness`.
    Never selects `nestedStep` spans or 1-step proofs. -/
def selectWitnessedGoalSpans (snaps : List TacticSnapshot) (declRewrittenOrBloated : Bool) :
    List TacticSnapshot :=
  (selectClosedTacticSpans snaps).filter fun s =>
    (classifyShrinkWitness s declRewrittenOrBloated).isSome

/-- Every span selected by `selectWitnessedGoalSpans` is closed, metavariable-contained, and
    strictly a `goalRoot` or `branchRoot` (never `nestedStep`).
    Enforces: INV-TEMP-07 -/
theorem selectWitnessedGoalSpans_all_closed_roots (snaps : List TacticSnapshot)
    (declRewrittenOrBloated : Bool) :
    ∀ s ∈ selectWitnessedGoalSpans snaps declRewrittenOrBloated,
      s.isClosedContained = true ∧ s.goalClass.spanRole ≠ .nestedStep := by
  intro s hs
  obtain ⟨hClosedMem, hWit⟩ := List.mem_filter.mp hs
  refine ⟨selectClosedTacticSpans_all_closedContained snaps s hClosedMem, ?_⟩
  intro hNested
  unfold classifyShrinkWitness at hWit
  dsimp only at hWit
  rw [hNested] at hWit
  have hSelf : (TacticSpanRole.nestedStep == TacticSpanRole.nestedStep) = true := rfl
  simp [hSelf] at hWit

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

/-! ### Section 5: InfoTree Source-Level Redundancy Detection (`INV-TEMP-05`, `INV-TEMP-07`) -/

/-- Closed `InfoTree`-witnessed redundant tactic step carrying its strictly shrinking
    `SpanEdit` (`INV-TEMP-05`). -/
inductive RedundantTacticStep where
  | stateInvariantNoop (edit : AspergillusV2.Contraction.SpanEdit)
  | defEqCheckNoop (edit : AspergillusV2.Contraction.SpanEdit) (ti : Lean.Elab.TacticInfo)
  | deadLocalBinding (edit : AspergillusV2.Contraction.SpanEdit)

/-- Instantiate before/after goal & local-context expression pairs when `(gB, gA)` share
    identical non-implementation-detail `FVarId` shape (`none` on shape mismatch). -/
def goalPairObligations? (mctxB mctxA : Lean.MetavarContext)
    (gB gA : Lean.MVarId) : Option (List (Lean.Expr × Lean.Expr)) :=
  match mctxB.findDecl? gB, mctxA.findDecl? gA with
  | some db, some da =>
    let nonImpl (lc : Lean.LocalContext) : List Lean.LocalDecl :=
      lc.foldl (init := []) fun acc ld => if ld.isImplementationDetail then acc else ld :: acc
    let lB := nonImpl db.lctx
    let lA := nonImpl da.lctx
    if lB.length != lA.length then none
    else
      let pair eB eA :=
        ((Lean.instantiateMVarsCore mctxB eB).1, (Lean.instantiateMVarsCore mctxA eA).1)
      (lB.zip lA).foldlM (init := [pair db.type da.type]) fun acc (lb, la) =>
        if lb.fvarId != la.fvarId then none
        else
          let acc' := pair lb.type la.type :: acc
          match lb.value?, la.value? with
          | some vb, some va => some (pair vb va :: acc')
          | none, none => some acc'
          | _, _ => none
  | _, _ => none

/-- Classify a surface tactic step from baseline `TacticInfo` and its `ContextInfo` final
    `MetavarContext`:
    1. Dead local `have`/`let` whose introduced `FVarId`s are absent from the elaborated
       continuation proof term.
    2. State-invariant no-op whose before/after goals are structurally identical (or share
       `FVarId` shape for `Meta.isDefEq` confirmation). -/
def classifyTacticStepRedundancy (finalMctx : Lean.MetavarContext)
    (ti : Lean.Elab.TacticInfo) (edit : AspergillusV2.Contraction.SpanEdit) :
    Option RedundantTacticStep :=
  if ti.goalsBefore.isEmpty || ti.goalsBefore.length != ti.goalsAfter.length then none
  else if isRemovableHaveOrLetKind ti.stx.getKind then
    match ti.goalsBefore, ti.goalsAfter with
    | gB :: restB, gA :: restA =>
      if restB != restA then none
      else
        match ti.mctxBefore.findDecl? gB, ti.mctxAfter.findDecl? gA with
        | some db, some da =>
          let introduced := da.lctx.foldl (init := []) fun xs ld =>
            if !ld.isImplementationDetail && (db.lctx.find? ld.fvarId).isNone then
              ld.fvarId :: xs
            else xs
          let proof := (Lean.instantiateMVarsCore finalMctx (.mvar gA)).1
          if !introduced.isEmpty && !proof.hasExprMVar &&
              !proof.hasAnyFVar introduced.contains then
            some (.deadLocalBinding edit)
          else none
        | _, _ => none
    | _, _ => none
  else
    Option.map
      (fun obLists =>
        if obLists.all (·.all fun (a, b) => a.eqv b) then .stateInvariantNoop edit
        else .defEqCheckNoop edit ti)
      ((ti.goalsBefore.zip ti.goalsAfter).mapM fun (gb, ga) =>
        goalPairObligations? ti.mctxBefore ti.mctxAfter gb ga)

/-- Any tactic step with empty `goalsBefore` or that changes goal count (including closing a
    goal or branching) is never classified as redundant.
    Enforces: INV-TEMP-05 -/
theorem classifyTacticStepRedundancy_none_of_goalCount_ne
    (finalMctx : Lean.MetavarContext) (ti : Lean.Elab.TacticInfo)
    (edit : AspergillusV2.Contraction.SpanEdit)
    (h : ti.goalsBefore.isEmpty ∨ ti.goalsBefore.length ≠ ti.goalsAfter.length) :
    classifyTacticStepRedundancy finalMctx ti edit = none := by
  rcases h with hE | hNe
  · simp [classifyTacticStepRedundancy, hE]
  · simp [classifyTacticStepRedundancy, bne, hNe]

/-- Extract all `InfoTree`-witnessed redundant tactic steps (state-invariant no-ops and dead
    `have`/`let` bindings) inside a single command in one pre-order `InfoTree.foldInfo` pass,
    independent of kernel DAG size (`proofBloatHotspots`).
    Only registers direct surface items of multi-step (`≥ 2`) tactic sequences whose span is
    strictly smaller than the enclosing sequence (filtering macro-expanded synthetic steps). -/
def collectInfoTreeRedundantSteps (cmdSrc : SourceBytes)
    (trees : List Lean.Elab.InfoTree) : List RedundantTacticStep :=
  let init : List RedundantTacticStep ×
      Std.HashMap (Nat × Nat) AspergillusV2.Contraction.SpanEdit := ([], {})
  (trees.foldl (init := init) fun st tree =>
    tree.foldInfo (init := st) fun ctx info (out, steps) =>
      match info with
      | .ofTacticInfo ti =>
        match ti.stx.getPos?, ti.stx.getTailPos? with
        | some p, some q =>
          let k := ti.stx.getKind
          let seq :=
            if k == ``Lean.Parser.Tactic.tacticSeq1Indented then ti.stx.getArg 0
            else if k == ``Lean.Parser.Tactic.tacticSeqBracketed then ti.stx.getArg 1
            else .missing
          if seq.getArgs.size ≥ 3 then
            (out, seq.getArgs.foldl (init := steps) fun m it =>
              match it.getPos?, it.getTailPos?, mkAnchor? cmdSrc it.getKind it with
              | some ip, some iq, some anc =>
                if hPos : iq.byteIdx - ip.byteIdx < q.byteIdx - p.byteIdx ∧ 0 < anc.span.len then
                  m.insert (ip.byteIdx, iq.byteIdx) (.delete anc hPos.2)
                else m
              | _, _, _ => m)
          else
            match steps[(p.byteIdx, q.byteIdx)]? with
            | some edit =>
              if k.toString == edit.anchor.nodeKind.raw then
                ((classifyTacticStepRedundancy ctx.mctx ti edit).toList ++ out,
                 steps.erase (p.byteIdx, q.byteIdx))
              else (out, steps)
            | none => (out, steps)
        | _, _ => (out, steps)
      | _ => (out, steps)).1.reverse

end AspergillusV2.Temper.ShrinkProof
