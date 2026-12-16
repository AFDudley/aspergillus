import AspergillusV2.Cli
import AspergillusV2.TypeDoctrine
import AspergillusV2.Types.NonEmpty
import AspergillusV2.Types.Values
import AspergillusV2.Types.Values.Count
import AspergillusV2.Types.Domain

/-!
  Topology-2 pure explicit Slice-0 `Machine` (`AspergillusV2.Machine.Slice0`,
  `INV-CORE-01..02`, `INV-TEMP-01..04`, `docs/process.md` §7).
  - Zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`; zero raw primitive in any
    `structure`/`inductive` field (`Event.argsReceived` carries `CliArg`, not `String`).
  - `step` is total with zero catch-all arms on `State` or `Event` (Stratum 5): an event
    inadmissible in the current state terminates in a closed protocol-fault refusal.
  - Stratum-3 kernel proofs: strict rank decrease (termination), `done` absorbing, refusals
    terminate, violations never become clean, every `State` constructor reachable, and a
    computed tour traversing every `EffectTag` and every `OutcomeTag`.
-/

namespace AspergillusV2.Machine.Slice0

open AspergillusV2.Cli
open AspergillusV2.TypeDoctrine
open AspergillusV2.Types
open AspergillusV2.Types.Values
open AspergillusV2.Types.Domain

/-- Closed process exit classification. -/
inductive ExitCode where
  | ok
  | refusal
  | parseError
  deriving Repr, DecidableEq

namespace ExitCode

def toUInt32 : ExitCode → UInt32
  | .ok         => 0
  | .refusal    => 1
  | .parseError => 2

end ExitCode

inductive EffectTag where
  | resolveRepoPath
  | runDoctrineCheck
  deriving Repr, DecidableEq

namespace EffectTag

def all : List EffectTag := [.resolveRepoPath, .runDoctrineCheck]

@[simp] theorem mem_all (t : EffectTag) : t ∈ all := by
  cases t <;> simp [all]

theorem all_nodup : all.Nodup := by decide

end EffectTag

/-- Closed shell effect requested by the machine. -/
inductive Effect where
  | resolveRepoPath (selection : RepoSelection)
  | runDoctrineCheck (repo : TargetRepo)
  deriving Repr, BEq, DecidableEq

namespace Effect

def tag : Effect → EffectTag
  | .resolveRepoPath _  => .resolveRepoPath
  | .runDoctrineCheck _ => .runDoctrineCheck

end Effect

/-- Clean doctrine summary (counts are validated `FiniteCount`s). -/
structure CleanReport where
  packageName     : PackageName
  checkedDecls    : FiniteCount
  checkedTheorems : FiniteCount
  deriving Repr, BEq

/-- Closed terminal outcome; `checkViolations` is non-empty by construction. -/
inductive TerminalOutcome where
  | help
  | parseError      (err : CliParseError)
  | checkClean      (report : CleanReport)
  | checkViolations (items : NonEmpty ViolationKind)
  | refused         (refusal : Refusal)
  deriving Repr, BEq

inductive OutcomeTag where
  | help
  | parseError
  | checkClean
  | checkViolations
  | refused
  deriving Repr, DecidableEq

namespace OutcomeTag

def all : List OutcomeTag := [.help, .parseError, .checkClean, .checkViolations, .refused]

@[simp] theorem mem_all (t : OutcomeTag) : t ∈ all := by
  cases t <;> simp [all]

theorem all_nodup : all.Nodup := by decide

end OutcomeTag

namespace TerminalOutcome

def tag : TerminalOutcome → OutcomeTag
  | .help              => .help
  | .parseError _      => .parseError
  | .checkClean _      => .checkClean
  | .checkViolations _ => .checkViolations
  | .refused _         => .refused

def exitCode : TerminalOutcome → ExitCode
  | .help              => .ok
  | .parseError _      => .parseError
  | .checkClean _      => .ok
  | .checkViolations _ => .refusal
  | .refused _         => .refusal

end TerminalOutcome

inductive State where
  | awaitingArgs
  | awaitingRepoPath (mode : OutputMode)
  | awaitingDoctrine (mode : OutputMode) (repo : TargetRepo)
  | done             (mode : OutputMode) (outcome : TerminalOutcome)
  deriving Repr, BEq

/-- Closed shell observation delivered to the pure `Machine`.
    Enforces: INV-CORE-02 -/
inductive Event where
  | argsReceived       (args : List CliArg)
  | repoPathResolved   (repo : TargetRepo)
  | repoPathRefused    (refusal : Refusal)
  | doctrineClean      (report : CleanReport)
  | doctrineViolations (items : NonEmpty ViolationKind)
  | doctrineRefused    (refusal : Refusal)
  deriving Repr, BEq

/-- Result of one transition: request one effect, or halt with a terminal outcome.
    Enforces: INV-CONTRACT-02 -/
inductive StepResult where
  | emit (next : State) (effect : Effect)
  | halt (mode : OutputMode) (outcome : TerminalOutcome)
  deriving Repr, BEq

namespace StepResult

def nextState : StepResult → State
  | .emit next _   => next
  | .halt mode out => .done mode out

def effectTags : StepResult → List EffectTag
  | .emit _ e => [e.tag]
  | .halt _ _ => []

def outcomeTags : StepResult → List OutcomeTag
  | .emit _ _   => []
  | .halt _ out => [out.tag]

end StepResult

namespace State

/-- Well-founded rank: strictly decreases on every transition out of a non-terminal state. -/
def rank : State → Nat
  | .awaitingArgs         => 3
  | .awaitingRepoPath _   => 2
  | .awaitingDoctrine _ _ => 1
  | .done _ _             => 0

end State

/-- Refusal for an event that is inadmissible in the current state (machine bug, fail closed). -/
def protocolFault : Refusal where
  reason := NonEmptyText.ofLiteral "machine received an event that is inadmissible in its current state"
  remedy := NonEmptyText.ofLiteral "report this as an aspergillus bug"

/-- Route the parse result: refuse, show help, or request repository resolution. -/
def startFrom : Except CliParseError CliInvocation → StepResult
  | .error e                 => .halt .text (.parseError e)
  | .ok ⟨mode, .help⟩        => .halt mode .help
  | .ok ⟨mode, .check sel⟩   => .emit (.awaitingRepoPath mode) (.resolveRepoPath sel)

/-- Total transition function (zero catch-all arms).
    Enforces: INV-CORE-01 -/
def step : State → Event → StepResult
  | .awaitingArgs, .argsReceived args =>
    startFrom (parseArgs (args.map CliArg.raw))
  | .awaitingArgs, .repoPathResolved _
  | .awaitingArgs, .repoPathRefused _
  | .awaitingArgs, .doctrineClean _
  | .awaitingArgs, .doctrineViolations _
  | .awaitingArgs, .doctrineRefused _ =>
    .halt .text (.refused protocolFault)
  | .awaitingRepoPath mode, .repoPathResolved repo =>
    .emit (.awaitingDoctrine mode repo) (.runDoctrineCheck repo)
  | .awaitingRepoPath mode, .repoPathRefused r =>
    .halt mode (.refused r)
  | .awaitingRepoPath mode, .argsReceived _
  | .awaitingRepoPath mode, .doctrineClean _
  | .awaitingRepoPath mode, .doctrineViolations _
  | .awaitingRepoPath mode, .doctrineRefused _ =>
    .halt mode (.refused protocolFault)
  | .awaitingDoctrine mode _, .doctrineClean report =>
    .halt mode (.checkClean report)
  | .awaitingDoctrine mode _, .doctrineViolations items =>
    .halt mode (.checkViolations items)
  | .awaitingDoctrine mode _, .doctrineRefused r =>
    .halt mode (.refused r)
  | .awaitingDoctrine mode _, .argsReceived _
  | .awaitingDoctrine mode _, .repoPathResolved _
  | .awaitingDoctrine mode _, .repoPathRefused _ =>
    .halt mode (.refused protocolFault)
  | .done mode out, .argsReceived _
  | .done mode out, .repoPathResolved _
  | .done mode out, .repoPathRefused _
  | .done mode out, .doctrineClean _
  | .done mode out, .doctrineViolations _
  | .done mode out, .doctrineRefused _ =>
    .halt mode out

def runEvents (s : State) : List Event → State
  | []        => s
  | ev :: evs => runEvents (step s ev).nextState evs

@[simp] theorem runEvents_nil (s : State) : runEvents s [] = s := rfl

@[simp] theorem runEvents_cons (s : State) (ev : Event) (evs : List Event) :
    runEvents s (ev :: evs) = runEvents (step s ev).nextState evs := rfl

theorem startFrom_rank_lt (r : Except CliParseError CliInvocation) :
    (startFrom r).nextState.rank < State.awaitingArgs.rank := by
  match r with
  | .error _              => simp [startFrom, StepResult.nextState, State.rank]
  | .ok ⟨_, .help⟩        => simp [startFrom, StepResult.nextState, State.rank]
  | .ok ⟨_, .check _⟩     => simp [startFrom, StepResult.nextState, State.rank]

/-- Strict termination (`INV-TEMP-02`): every transition out of a
    non-terminal state strictly decreases `rank`.
    Enforces: INV-TEMP-02 -/
theorem step_rank_lt (s : State) (ev : Event) (h : 0 < s.rank) :
    (step s ev).nextState.rank < s.rank := by
  cases s <;> cases ev <;>
    first
    | exact startFrom_rank_lt _
    | simp_all [step, State.rank, StepResult.nextState]

/-- An `emit` transition always strictly decreases `rank` (drives the shell loop's termination). -/
theorem step_emit_rank_lt {s : State} {ev : Event} {next : State} {eff : Effect}
    (h : step s ev = .emit next eff) : next.rank < s.rank := by
  cases s with
  | done mode out => cases ev <;> simp [step] at h
  | awaitingArgs =>
    simpa [h, StepResult.nextState] using step_rank_lt .awaitingArgs ev (by simp [State.rank])
  | awaitingRepoPath mode =>
    simpa [h, StepResult.nextState] using step_rank_lt (.awaitingRepoPath mode) ev (by simp [State.rank])
  | awaitingDoctrine mode repo =>
    simpa [h, StepResult.nextState] using step_rank_lt (.awaitingDoctrine mode repo) ev (by simp [State.rank])

/-- Once `done`, no event sequence changes the outcome, so admissibility is preserved (`INV-TEMP-01`). -/
theorem step_done_absorbing (mode : OutputMode) (out : TerminalOutcome) (evs : List Event) :
    runEvents (.done mode out) evs = .done mode out := by
  induction evs with
  | nil => rfl
  | cons ev evs ih =>
    cases ev <;> simpa [step, StepResult.nextState] using ih

/-- Controllability (`INV-TEMP-04`): a refusal event on an active state ends the run in
    `.refused`, whatever events follow.
    Enforces: INV-TEMP-04 -/
theorem step_refusal_terminates (mode : OutputMode) (r : Refusal) (evs : List Event) :
    runEvents (.awaitingRepoPath mode) (.repoPathRefused r :: evs) = .done mode (.refused r) ∧
    ∀ repo, runEvents (.awaitingDoctrine mode repo) (.doctrineRefused r :: evs) =
      .done mode (.refused r) :=
  ⟨by simpa [step, StepResult.nextState] using step_done_absorbing mode (.refused r) evs,
   fun _ => by simpa [step, StepResult.nextState] using step_done_absorbing mode (.refused r) evs⟩

/-- Safety (`INV-TEMP-01`): reported violations end as `.checkViolations`, never `.checkClean`.
    Enforces: INV-TEMP-01 -/
theorem step_violations_never_clean (mode : OutputMode) (repo : TargetRepo)
    (items : NonEmpty ViolationKind) (evs : List Event) :
    runEvents (.awaitingDoctrine mode repo) (.doctrineViolations items :: evs) =
      .done mode (.checkViolations items) ∧
    ∀ report, runEvents (.awaitingDoctrine mode repo) (.doctrineViolations items :: evs) ≠
      .done mode (.checkClean report) := by
  have h : runEvents (.awaitingDoctrine mode repo) (.doctrineViolations items :: evs) =
      .done mode (.checkViolations items) := by
    simpa [step, StepResult.nextState] using step_done_absorbing mode (.checkViolations items) evs
  exact ⟨h, fun report => by simp [h]⟩

private def sampleRepo : TargetRepo := ⟨NonEmptyText.ofLiteral "/repo"⟩

private def sampleRefusal : Refusal :=
  ⟨NonEmptyText.ofLiteral "sample reason", NonEmptyText.ofLiteral "sample remedy"⟩

private def sampleReport : CleanReport :=
  ⟨.unnamed, FiniteCount.ofLiteral 1, FiniteCount.ofLiteral 1⟩

private def sampleViolations : NonEmpty ViolationKind :=
  .singleton ⟨.sorryInDeclaration, NonEmptyText.ofLiteral "t", NonEmptyText.ofLiteral "d"⟩

private def argsOf (xs : List String) : Event := .argsReceived (xs.map CliArg.ofString)

/-- Liveness (`INV-TEMP-03`): every `State` constructor is reachable from `.awaitingArgs`.
    Enforces: INV-TEMP-03 -/
theorem all_states_reachable :
    (∃ evs, runEvents .awaitingArgs evs = .awaitingArgs) ∧
    (∃ mode evs, runEvents .awaitingArgs evs = .awaitingRepoPath mode) ∧
    (∃ mode repo evs, runEvents .awaitingArgs evs = .awaitingDoctrine mode repo) ∧
    (∃ mode out evs, runEvents .awaitingArgs evs = .done mode out) :=
  ⟨⟨[], rfl⟩,
   ⟨.text, [argsOf ["check"]], rfl⟩,
   ⟨.text, sampleRepo, [argsOf ["check"], .repoPathResolved sampleRepo], rfl⟩,
   ⟨.text, .help, [argsOf ["--help"]], rfl⟩⟩

/-- Event sequences of the computed transition tour. -/
def tourPaths : List (List Event) :=
  [ [argsOf ["--help"]]
  , [argsOf ["--bogus"]]
  , [argsOf ["check"], .repoPathRefused sampleRefusal]
  , [argsOf ["check"], .repoPathResolved sampleRepo, .doctrineClean sampleReport]
  , [argsOf ["--json", "check"], .repoPathResolved sampleRepo, .doctrineViolations sampleViolations]
  , [argsOf ["check"], .repoPathResolved sampleRepo, .doctrineRefused sampleRefusal] ]

/-- Step results observed along an event sequence. -/
def trace : State → List Event → List StepResult
  | _, []        => []
  | s, ev :: evs => step s ev :: trace (step s ev).nextState evs

def tourEffectTags : List EffectTag :=
  tourPaths.flatMap fun p => (trace .awaitingArgs p).flatMap StepResult.effectTags

def tourOutcomeTags : List OutcomeTag :=
  tourPaths.flatMap fun p => (trace .awaitingArgs p).flatMap StepResult.outcomeTags

/-- Tour coverage (`docs/process.md` §7): every `EffectTag` is traversed. -/
theorem tour_covers_effect_tags (t : EffectTag) : t ∈ tourEffectTags := by
  cases t <;> decide

/-- Tour coverage (`docs/process.md` §7): every terminal outcome class is traversed. -/
theorem tour_covers_outcome_tags (t : OutcomeTag) : t ∈ tourOutcomeTags := by
  cases t <;> decide

/-- Deduplicated violation tag codes in first-occurrence order (JSON `violationTags`). -/
def dedupViolationTagCodes (items : NonEmpty ViolationKind) : List String :=
  (items.toList.map fun v => v.tag.code).eraseDups

@[simp] theorem mem_dedupViolationTagCodes (items : NonEmpty ViolationKind) (c : String) :
    c ∈ dedupViolationTagCodes items ↔ ∃ v ∈ items.toList, v.tag.code = c := by
  simp [dedupViolationTagCodes, List.mem_eraseDups]

private theorem eraseDupsBy_loop_nodup {α : Type} [BEq α] [LawfulBEq α] (as acc : List α)
    (h : acc.Nodup) : (List.eraseDupsBy.loop (· == ·) as acc).Nodup := by
  induction as generalizing acc with
  | nil => exact List.pairwise_reverse.mpr (List.Pairwise.imp (fun hne e => hne e.symm) h)
  | cons a as ih =>
    simp only [List.eraseDupsBy.loop]
    cases hf : acc.any (fun x => a == x) with
    | true => simpa [hf] using ih acc h
    | false =>
      dsimp only
      refine ih (a :: acc) ?_
      rw [List.nodup_cons]
      refine ⟨?_, h⟩
      intro hmem
      have := List.any_eq_false.mp hf a hmem
      simp at this

/-- Conservation (`INV-CONTRACT-03`): the JSON `violationTags` list never repeats a tag code.
    Enforces: INV-CONTRACT-03 -/
theorem dedupViolationTagCodes_nodup (items : NonEmpty ViolationKind) :
    (dedupViolationTagCodes items).Nodup := by
  unfold dedupViolationTagCodes List.eraseDups List.eraseDupsBy
  exact eraseDupsBy_loop_nodup _ [] List.nodup_nil

end AspergillusV2.Machine.Slice0
