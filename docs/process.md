# The process

> *"Exophial is a logic system for generating proven code from human utterances."*

How to structure work on a verified machine, in one place: the practice, the
canonical ordering, and the procedure. `glossary.md` is the vocabulary
authority; `docs/invariants.md` and `docs/writing-lean.md` specify the Stratum-1
invariants and concrete Lean 4 FCIS architecture.

Harel gives a formalism and no procedure. The procedure is in Samek, Abrial,
Dijkstra, Wirth, Lamport, Jackson, Hughes, Bernhardt, Seemann, and Percival.
Every step below cites one of them.

## The one rule every source shares

**MINIMAL SCOPE, FULL TYPES: LOCK CLOSED DOMAIN TYPES AND WIRE ONE REAL VERTICAL SLICE END TO END BEFORE ADDING A SECOND.**

Five independent literatures give this same first move: start with the
smallest possible *scope*, never with weakened *types*. Lamport writes a real
`TypeInvariant` over a minimal state machine and runs the checker on day one
[Lamport 2002]. Jackson writes exact domain signatures and confirms an
instance before adding the next relation [Jackson, *Software Abstractions*].
Hughes checks the model before trusting results about the code [Hughes 2016].
Percival drives every slice from an outer failing end-to-end test against the
real system [Percival 2017]. Abrial writes the abstract machine and its
invariant before adding transitions [Abrial 2010].

Never read "start small" as "ship weak types or stubs." Replacing closed domain
types with raw primitives (`String`, `Nat`, `Bool`, `Option`) — or writing
stubs, mocks, fakes, or test doubles anywhere — does not make implementation
easier; it leaves the domain unimplemented and tests only the mock. A budget
spent on declarations that never reach running code moves the goal by zero
[Bowen and Hinchey 1995].

## The top-down / bottom-up dynamic

Work moves in two opposite directions that meet at Stratum 2:

- **Top-down for intent (Strata 0 → 1):** Fix the vocabulary first, then state
  every invariant formally over that vocabulary *before* choosing any data
  representation or control structure. Intent moves from the whole domain
  downward so no premature type choice can warp what the system is supposed to
  guarantee.
- **Bottom-up for construction and proof (Strata 2 → 3 → 4 → 6):** Build rich
  closed domain types from the ground up specifically to absorb Stratum-1
  invariants by construction, define the explicit `Machine` type directly over
  those rich types, and only *then* discharge residual proofs strictly over
  those rich types and `Machine.step`. Construction moves from minimal closed
  primitives upward so proofs never fight accidental representations.

This top-down/bottom-up split keeps a verified system small: intent forces the
right representations before a line of code exists, and bottom-up construction
ensures every proof quantifies over rich domain types and the real `Machine`
rather than proving properties of raw containers.

## The formal double loop

Adapted from Percival's double-loop TDD [Percival 2017] to a proof-carrying
system, work cycles through a strict **outer loop** and **inner loop**:

- **Outer loop (utterance → real system):** A human utterance enters the
  specification pipeline, fixes any missing vocabulary (Stratum 0), derives the
  formal invariants and decomposition (Stratum 1), and mints a failing
  **real-artifact E2E acceptance oracle** (`RedAtBase`) against the compiled
  system and real external tools. The outer loop closes *only* when the shipped
  artifact passes that E2E oracle (plus the Section 7 tour and existing E2E
  oracles) after contraction and a clean proof build.
- **Inner loop (strictly formal + unmocked external boundary — zero unit
  tests):** Dynamically typed TDD needed an inner loop of unit tests only
  because the language lacked closed domain types and a proof kernel. Here,
  **example-based unit tests and mocked test doubles are forbidden in the inner
  loop**. Only four mechanisms are permitted inside the inner loop:
  1. **Type and `Machine` elaboration (Strata 2 & 5):** Closed domain types,
     explicit `Machine`, and total exhaustive matches.
  2. **Kernel proof discharge (Stratum 3):** Universal theorems over rich types
     and `Machine.step` — the four logical pillars, the four
     temporal/operational properties, and pure algebraic laws (including pure
     parser/printer round-trips `parse (render x) = .ok x` wherever provable),
     with zero admitted holes and standard axioms only.
  3. **Structural doctrine and contraction:** Automated verification of type
     doctrine, pure-core isolation, build-graph ownership, and monotonic
     meaning-preserving code contraction.
  4. **Unmocked external-boundary checks (strictly for what lives outside the
     proof kernel):** Property-based checks (with a verified generator)
     *solely* for edge parsers consuming external tool grammars where a kernel
     round-trip proof cannot reach the external tool, plus real adapter
     integration oracles invoking actual external tools in isolated temporary
     environments.

## The practice, in the order it applies

The thirteen principles the strata serve:

1. Acquire the context before you touch anything. Read the code and the design
   record. You cannot change a system you cannot describe.
2. Settle the design in conversation, so the reasoning is visible before the
   diff exists.
3. Fix the vocabulary and state the invariants formally before choosing any
   representation [Abrial; Lamport; Wirth].
4. Derive rich closed domain types to absorb invariants by construction, and
   define the explicit `Machine` type over them before writing proofs
   [Minsky; Samek; Dijkstra].
5. Discharge residual invariants by formal proof strictly over those rich types
   and `Machine` transitions — never over raw lists or flat status records
   [Abrial; Lamport].
6. Parse once, at the edge. The boundary converts untrusted data to a precise
   type, and every consumer downstream re-checks nothing [King].
7. Discharge totality by machine. An exhaustive match is the compiler's job,
   not a reviewer's eye [Brady].
8. Classify last. A partition over an open type is not checkable.
9. Keep the pure computation apart from the effects [Seemann; Bernhardt].
10. Let a failure propagate. Add no fallback, no retry, no blanket error
    swallowing.
11. Verify by running the artifact you ship. Execution is evidence; reading is
    opinion.
12. Own every consequence of a change. Find every caller, and delete the
    orphan.
13. Keep the code and the record as one graph. A change to one makes the other
    suspect.

## Strata, the tour, and the next machine

Each numbered section below is a **stratum**: one layer of the language a
change is written in, whose parts are the primitives of the next [Abelson and
Sussman 1996, §2.2.4, "stratified design"]. There are eight, numbered 0 to 6
and 8.

Two sections are not strata. **The tour** is computed from the machine, never
authored [Chow 1978; Utting and Legeard 2007]: it orders the work across the
strata, and no change is disposed at it. **The next machine** is the machine at
its following version, a more detailed refinement bound to the current one by a
gluing invariant [Abrial 2010]; the strata are walked again inside it.

## Enforcement follows the rung hierarchy

Do not reach for a post-hoc check when construction or proof can make the
defect impossible. Every stratum states its enforcement rung in strict order of
strength:

1. **Construction.** Illegal states are unrepresentable in the type system,
   build graph, or derived artifacts (closed sum types, zero raw primitives in
   domain records, uniqueness-absorbing collections, parse-don't-validate at
   the edge, pure library targets unable to import the shell).
2. **Proof.** A kernel-checked theorem strictly over the rich domain types and
   explicit `Machine` transitions discharges the property at compile time, with
   zero admitted holes and standard axioms only.
3. **Check.** An executable real-surface oracle — used only for properties
   outside the type system and proof kernel, never as a substitute for
   construction or proof. A stratum is done when its enforcement rung holds,
   never because a reader agrees.

Executable checks come in three kinds:

- **Static checks** read the elaborated environment or build graph as data and
  return typed findings naming which declaration failed — never a bare `Bool`.
- **Mutation checks** compile a negative snippet against the real compiler and
  assert the compiler *refuses* with the expected diagnostic (never only a
  non-zero exit code).
- **Execution checks** drive the real compiled artifact on a real vertical
  slice.

A red check is the deliverable. Ratchets, baseline exemption ceilings, `xfail`,
and `skip` are prohibited because each turns debt into a green report.

## Stratum 0. Fix the vocabulary

One word per concept, before any design work. A partition over an open
vocabulary is not checkable. Every domain term lives in `glossary.md` with its
part of speech and a citation, because a cited term keeps its meaning while an
uncited one drifts.

- **Concepts are formal.** Every public declaration states its concept in one
  controlled-English sentence parsed against the committed lexicon, so two
  words for one concept become machine-detectable.
- **Rationale is prose.** Every other comment or explanation states *why* in
  plain, controlled prose.

**ENFORCEMENT (check).** Zero retired terms appear; every concept sentence
parses against the committed lexicon; derived lexicon and glossary artifacts
are paired and match `glossary.md`; the language toolchain is fail-closed.

## Stratum 1. State the invariants before choosing any representation

State what must hold before choosing how anything is stored. Choosing a
representation first forecloses options you cannot yet judge [Wirth 1971] and
manufactures proof bloat over accidental containers.

**1.1 State every domain invariant formally over the Stratum-0 vocabulary
before committing to any data structure** [Abrial 2010; Wirth 1971]. Check the
invariant set for consistency and non-contradiction before writing code.

**1.2 State the one invariant the machine must never violate** [Abrial 2010]
— the core rule that governs every reachable state of the system.

**1.3 State the precondition and postcondition of the whole machine as one
predicate pair before choosing any control structure** [Dijkstra 1976]. Exclude
properties that closed types already make vacuous at runtime.

**1.4 Hold representation choices open until the invariant set is complete**
[Wirth 1971]. Each representation choice is an explicit `Judgment`.

**1.5 Separate domain assumptions from machine clauses, and evolve specs by
belief revision.** Classify external world facts (`domain assumption`) apart
from invariants the machine itself enforces (`machine clause`) [Zave & Jackson
1997], so proofs target machine clauses while boundary checks verify domain
assumptions. When a requirement is retracted or superseded, revise the
specification cleanly by entrenchment so obsolete clauses leave the spec and
their unjustified code and oracles are deleted atomically [Alchourrón et al.
1985].

**ENFORCEMENT (check + proof).** Every domain invariant parses over the
Stratum-0 vocabulary and passes automated consistency verification before any
data type or transition is authored.

## Stratum 2. Derive rich closed types and define the explicit `Machine` type

This stratum begins bottom-up construction from the Stratum-1 invariants.
First derive rich closed domain types specifically to absorb as many Stratum-1
invariants as possible by construction (zero lines of proof). Then define the
explicit `Machine` type (`State`, `Event`, `Effect`, `Refusal`, `Transition`,
`step`) consuming those rich types, so Stratum-3 proofs quantify directly over
rich domain types and `Machine.step`.

**2.1 Write every state as its own constructor or dedicated type.** Never one
flat record with a `status` tag [Turk 2020].

**2.2 Write one constructor per legal configuration, and choose collections
that absorb uniqueness** [Minsky 2011]. Each constructor carries only the
fields legal in that state; use keyed maps instead of raw lists when uniqueness
is an invariant.

**2.3 Rely on pure value semantics.** Every state and value is immutable by
construction, with structural equality and no shared mutable aliasing.

**2.4 Name every absence.** An empty collection means one thing; a missing
value is a named constructor, never an untyped sentinel or ambiguous `Option`.

**2.5 Close the state space and ban raw primitives in domain records.**
Exhaustiveness requires closed sum types; raw primitives are confined to edge
parsing boundaries.

**2.6 Encode value-decidable invariants inside the type itself.** Use subtypes,
constructor proof fields, or smart constructors returning a closed refusal sum
so invalid values cannot leave construction.

**2.7 When an invariant requires IO, mint a proof-carrying witness at the shell
edge and require it as a field** [King 2019]. The pure core performs zero IO;
the shell observes the external fact once and constructs a typed witness that
actually attests to the evidence.

**2.8 Define `Machine` flat first, then composite only where siblings share
structure** [Samek 2008; Mogensen]. Make a state composite only when two or
more siblings share an outgoing transition, entry/exit action, or sub-region.
Keep guards pure as the refusal arm of each transition's return type, emit pure
`Effect` values instead of running IO, and write every transition's type
signature before its body [Brady 2017; Dijkstra 1976].

**ENFORCEMENT (construction + check).** Strict compilation passes with warnings
as errors; static doctrine checks confirm zero raw-primitive domain fields and
zero IO reachability in pure core targets.

## Stratum 3. Prove the residual invariants over rich types and `Machine`

Every Stratum-1 invariant is accounted for in one of two buckets:

- **Absorbed by construction** in Stratum 2's closed types — **zero lines of
  proof**.
- **Discharged by a residual theorem** strictly over those rich types and
  `Machine.step` — zero admitted holes, standard axioms only.

Never prove what a closed type can absorb. If a proof starts accumulating
helper lemmas about list deduplication or impossible flag combinations, stop
and fix the Stratum-2 type instead.

**3.1 Discharge the four logical system pillars:**

- **Soundness:** Accepted proofs and refinements genuinely discharge their
  specification (zero admitted holes, standard axioms only, compiler and
  composed oracles hold).
- **Completeness:** Every legal state, clause, and leaf is covered exhaustively
  with no silent drops and no partial matches.
- **Conservation:** Nothing is fabricated, duplicated, or lost across
  transitions (decompositions entail their parent without smuggling claims;
  derived state conserves authoritative stores; single ownership holds).
- **Substance (Non-Vacuity):** Every invariant, theorem, and oracle carries a
  real witness (conditional premises are satisfiable; acceptance oracles fail
  on base before realization; mocked checks never discharge coverage).

**3.2 Discharge the four temporal and operational properties over
`Machine.step`** [Abrial 2010; Lamport 2002; Ramadge & Wonham 1987]:

- **Safety:** The machine invariant holds initially and is preserved by every
  transition, establishing the machine postcondition from its precondition.
- **Termination / Well-Founded Progress (Abrial):** Every iterative region or
  loop strictly decreases a well-founded measure — no infinite spin.
- **Liveness / Deadlock-Freedom:** Every declared state is reachable from the
  initial state, and every non-terminal reachable state enables at least one
  transition toward completion or an explicit recorded pause — no silent traps.
- **Controllability & Crash-Resumability (Ramadge & Wonham):** Uncontrollable
  external events (crashes, timeouts, moved base refs) never drive an
  admissible state into an illegal state, and restarting from durable stores
  recovers the exact state idempotently.

| what the Stratum-1 invariant governs | enforcement mechanism | source |
|---|---|---|
| mutually exclusive shapes, state-dependent fields, absences, or key uniqueness | one constructor per shape, named absences, keyed maps — absorbed by construction in Stratum 2 (0 lines of proof) | Minsky 2011; Turk 2020 |
| a property established only by IO | a proof-carrying witness minted once at the shell edge and required downstream in Stratum 2 | King 2019 |
| reachability, preservation across `Machine.step`, or cross-field relations | a residual theorem in Stratum 3 strictly over the rich types and `Machine`, zero admitted holes, standard axioms only | Abrial 2010; Lamport 2002 |

**ENFORCEMENT (proof).** Every Stratum-3 theorem compiles with zero admitted
holes and standard axioms only.

## Stratum 4. Parse once, at the edge

**4.1 At every boundary where raw input enters, return the precise domain
type.** Never a `Bool`, never an untyped exception [King 2019].

**4.2 Apply the test separating parsing from validation.** Is the result type
stronger than the input type? If they are equal, the code validates rather than
parses [King 2019].

**4.3 Parse all input before acting on any of it** — never shotgun-parse
[King 2019, citing Bratus et al. 2016].

**4.4 Never re-check downstream.** A pure-core consumer inherits the closed
type and asks nothing again; redundant downstream checks are dead code to be
contracted away.

**ENFORCEMENT (construction + check).** Raw input representations are confined
to shell boundary modules by the build graph and static doctrine checks.

## Stratum 5. Let the compiler prove totality

**5.1 Match exhaustively over every closed sum type, with zero catch-all
wildcards on domain state or refusal sums.**

**5.2 Require strict compiler totality and forbid partial/unproved escapes in
pure core transitions.**

**5.3 Add a new state constructor first, then compile.** Exhaustive matches
force every consumer to handle it explicitly so no state becomes a silent skip.

**5.4 Know the holes.** Catch-all wildcards and boolean `if`/`else` chains hide
sum structure from the elaborator and defeat exhaustiveness.

**ENFORCEMENT (construction + mutation check).** Compilation enforces totality
by construction; a fast negative mutation check confirms the compiler refuses a
missing match arm with the expected missing-cases diagnostic.

## Stratum 6. Run one real vertical slice end to end

This stratum decides whether the design becomes a program.

**6.1 Wire one real adapter for the first vertical slice; never write stubs,
mocks, or test doubles anywhere.** A pure core takes values and returns values
or `Effect`s, so it never needs injected ports or test doubles [Bernhardt
2012].

**6.2 Compose each transition as read, then calculate, then write.** One impure
read, one pure core step, one impure write; never read again after a write
starts [Seemann 2020].

**6.3 Fetch speculative data up front rather than injecting mid-computation
IO** [Seemann 2022].

**6.4 When interaction spans multiple unpredictable exchanges, model decisions
as pure `Effect` values executed by a thin impure trampoline** [Seemann 2017].

**6.4a Keep cores paired with cores and shells paired with shells.** Never
inject a shell into a core, and never duplicate a collaborator's core. Compose
pure cores directly (Topology 1) or via lifted effect trampolines (Topology 2).

**6.5 Drive one real vertical slice through every state in its scope, with full
closed types, and inspect the real output.**

**6.6 Contract synthesized code before emission.** Realize the full pipeline
(build graph, types, implementation, kernel proofs, and monotonic
meaning-preserving contraction verified against compiler, proofs, and composed
oracles) so additive bloat never merges, and keep all four transformation
arrows (`prose ↔ spec ↔ code`) closed without drift.

**ENFORCEMENT (execution check).** One real vertical slice runs end to end in
the compiled executable against real stores and external tools with zero stubs.

## The tour. Let a computed tour order the remaining work

**7.1 Take all-transitions coverage as the baseline for "tested"** [Chow 1978].

**7.2 Compute the minimal transition tour — the shortest walk touching every
declared transition once — and let it order the work** [Utting and Legeard
2007].

**7.3 Add N-switch depth only where history matters.**

**7.4 Do not target all-paths coverage.** Every source calls it prohibitive.

**ENFORCEMENT (check).** Every declared transition of `Machine` appears at
least once in the computed minimal tour.

## Stratum 8. Check only what construction and proof cannot — inner-loop and E2E invariants

**Correctness by construction and formal proofs collapse the testing burden.**
Invariants absorbed into Stratum-2 types require zero tests; invariants
discharged by Stratum-3 theorems require zero mirror unit tests. Executable
checks are confined strictly to what lives outside the type system and proof
kernel: external-format edge parsers, real external adapters, contraction
behavior, and real end-to-end execution of the shipped binary.

**8.0 Enforce three invariants on the inner loop:**

1. **Zero example-based unit tests:** Hand-written `f x == expected` tests over
   pure core code are forbidden. Any pure-core property that matters belongs in
   a Stratum-2 closed type or a Stratum-3 universal theorem (including pure
   internal round-trips `parse (render x) = .ok x`).
2. **Zero mocks, stubs, fakes, or test doubles anywhere:** Neither production
   targets nor test suites may introduce mocked adapters or in-process shell
   substitutes.
3. **Strict kernel-boundary confinement:** Executable inner-loop checks are
   permitted *only* for external-format edge-parser property checks (with a
   verified generator) and unmocked real adapter integration oracles in
   isolated temporary environments.

**8.1 Check external-format edge parsers with properties, not examples.** Use
Hughes's five categories in order: datatype-invariant validity, postconditions,
metamorphic relations, inductive properties, and model-based properties [Hughes
2020].

**8.2 Write a property for the generator itself.** A broken generator invalidates
every property that consumes it.

**8.3 Check each external boundary with real adapter integration oracles**
[Bernhardt 2012], always unmocked and isolated.

**8.4 Enforce four invariants on every end-to-end (E2E) test (the outer loop):**

1. **Real shipped binary, zero mocks:** Invoke the compiled executable at its
   real CLI boundary against real repositories and real external tools — never
   constructing core objects in-process or mocking shell adapters.
2. **Real coverage only:** Mocked tests never discharge coverage; shell-edge
   coverage is verified structurally by asserting every declared effect arm and
   every tour transition is traversed during real-binary E2E runs.
3. **Hermetic, isolated, and fail-closed:** Every E2E test runs in an isolated
   temporary environment with zero dependence on host state and fails closed
   (zero `skip`) if any required external tool is absent.
4. **Tour-scoped, zero combinatorial mirror bloat:** E2E tests walk the
   computed minimal transition tour (Section 7), vertical slices, and bootstrap
   round-trips — never re-testing pure core logic already established by types
   and proofs.

**8.5 When a check fails, suspect the model first** [Hughes 2016].

**8.6 Check two defects graph coverage misses:** a dead state no path leaves,
and an entry the design must make impossible from a given state [Horrocks
1999].

**8.7 Lift legacy tests into types and proofs rigorously — never by unsound
induction or fake cross-language proofs.** When ingesting an existing codebase:
- Project tests from any source language into one language-neutral observation
  representation.
- Partition observations epistemically: quantified properties lift directly to
  invariants; illegal-state guard tests refine types by construction; concrete
  ground examples require abductive generalization *plus* deductive subsumption
  (`Spec ⊢ examples`), human disambiguation via distinguishing counterexamples
  when ambiguous, and a real kernel proof; real IO/CLI tests remain unmocked
  boundary/E2E oracles (with mocked unit tests split into pure-core proofs plus
  unmocked boundary oracles).
- Never mint a kernel-proof certificate for unported foreign code, and delete a
  lifted test *only* atomically alongside a formal subsumption certificate.

**8.8 Treat adversarial red-teaming (safety and code size) as the adaptive stage
of the outer-loop E2E suite, never a separate audit subsystem.** Deterministic
E2E fixtures (exhaustive `ViolationTag` counterexamples + mechanical sabotage)
and deterministic CST `Contraction` (`INV-TEMP-03`, `INV-TEMP-04`) prove
liveness of known checks and delete dead code, but cannot discover novel evasion
classes or structural/representational bloat. Every slice therefore closes its
outer-loop E2E pass with two adversarial duals driving the real compiled binary
(`packages.worker-image` + immutable `packages.exophial5` with host-side replay):
a **Safety Red Team** synthesizing executable invariant-violating exploits that
exit `0`, and a **Size Red Team (Adversarial Contraction)** synthesizing
strictly smaller, statement-preserving rewrites gated by Stage-A E2E and the
Safety Red Team (zero LOC ratchets). Prose opinions without a host-replayed
witness do not count; every confirmed exploit or recurring bloat pattern is
fixed for the general class at the highest rung (`Construction → Proof → Check`)
and crystallized permanently into `TypeDoctrine` / `Tests/`
(`docs/the-mutation-check.md`).

**ENFORCEMENT (check).** The test driver executes strictly the allowed non-unit
checks (external-format edge-parser properties with generator validity,
unmocked real adapter integration oracles, and hermetic real-binary E2E tests)
with zero unit tests, zero mocks, and zero `skip`.

## The next machine. Refine one level at a time

**9.1 To add detail, write a machine that refines the previous one.** Write the
gluing invariant relating new state to old *before* any new transition [Abrial
2010], making migration of in-flight state well-defined.

**9.2 Strengthen each new guard so the refined machine does no more than the
abstract one allowed** [Abrial 2010].

**9.3 Finish a level when nothing is left to prove, never when it runs.**

**9.4 Expect to back up.** A later step sometimes revokes an earlier decision,
"even back up to the top" [Wirth 1971].

**ENFORCEMENT (proof).** Zero open proof obligations, zero admitted holes, and
standard axioms only.

## The three decision rules to keep getting right

- **Composite or flat?** Flat, until two siblings share a transition or action
  [Samek 2008] — never "this feels hierarchical."
- **Core or shell?** Seemann's test: identical input yields identical output
  with zero side effects [Seemann 2020]. Bernhardt's test: pass a value and
  read the return with no test double [Bernhardt 2012]. An import ban alone is
  not enough; structural purity must rule out hidden IO and unsafe backdoors.
- **Unbuildable or merely detected?** Ask whether the result type is stronger
  than the input type [King 2019]. A runtime check repairing an invariant is
  evidence that construction failed one level up.

## Anti-patterns

- **Choosing raw containers and flat status records before stating invariants**
  — manufactures proof bloat over deduplication and impossible field states
  that closed types eliminate in zero lines of proof.
- **Adding a refusal instead of a capability** — declarations that never reach
  running code [Bowen and Hinchey 1995].
- **Code-first work wearing a plan's clothes** — skipping vocabulary,
  invariants, and design settlement.
- **Treating a checker failure as an implementation bug first** — suspect the
  model first [Hughes 2016].
- **A specification that stops tracking the code** — written once and never
  re-verified [Parnas and Clements 1986].
- **History stored as ordinary state** — derive history from durable records
  rather than mutating parallel state [Mogensen; von Hanxleden et al. 2014].
- **Coupling code to a state's name rather than its type** [Mogensen].
- **Escape hatches where the caller already holds a proof** — `get!`, `panic!`,
  admitted proofs, or catch-all wildcards [Noonan 2018].
- **Weakening types to get something running** — raw primitives, stubs, mocks,
  or test doubles leave the domain unimplemented.
- **Example-based unit tests and mocked test doubles in the inner loop** — pure
  core guarantees belong in Stratum-2 types or Stratum-3 proofs.
- **Mistaking a negative check for construction or proof** — enforce in strict
  rung order (`Construction → Proof → Check`).

---

## References

### Cited Inline

- **Abelson, Harold & Gerald Jay Sussman (1996).** *Structure and Interpretation of Computer Programs* (2nd ed.). MIT Press. (§2.2.4, "Stratified Design"; Ch. 4, "Metalinguistic Abstraction".)
- **Abrial, Jean-Raymond (2010).** *Modeling in Event-B: System and Software Engineering*. Cambridge University Press. (See also Abrial, *The B-Book*, Cambridge University Press, 1996.)
- **Alchourrón, Carlos E., Peter Gärdenfors & David Makinson (1985).** "On the Logic of Theory Change: Partial Meet Contraction and Revision Functions." *Journal of Symbolic Logic* 50(2):510–530. (AGM belief revision and atomic contraction.)
- **Bernhardt, Gary (2012).** "Boundaries." Talk at SCNA / RubyConf 2012. (Popularized the phrase "functional core, imperative shell" and value-only testability without mocks.)
- **Bowen, Jonathan P. & Michael G. Hinchey (1995).** "Ten Commandments of Formal Methods." *IEEE Computer* 28(4):56–63. (See also "Seven More Myths of Formal Methods," *IEEE Software* 12(4):34–41, 1995.)
- **Brady, Edwin (2017).** *Type-Driven Development with Idris*. Manning Publications.
- **Bratus, Sergey et al. (2016).** See Momot, Falcon Darkstar, Sergey Bratus, Sven M. Hallberg & Meredith L. Patterson (2016), "The Seven Turrets of Babel: A Taxonomy of LangSec Errors and How to Expunge Them," *IEEE Cybersecurity Development (SecDev)*, pp. 45–52. (LangSec taxonomy and the "shotgun parser" anti-pattern; see also Bratus et al., "Curing the Vulnerable Parser," USENIX *;login:*, 2017.)
- **Chow, Tsun S. (1978).** "Testing Software Design Modeled by Finite-State Machines." *IEEE Transactions on Software Engineering* SE-4(3):178–187. (The W-method for FSM conformance testing.)
- **Dijkstra, Edsger W. (1976).** *A Discipline of Programming*. Prentice-Hall. (Weakest preconditions and deriving programs alongside invariants.)
- **Horrocks, Ian (1999).** *Constructing the User Interface with Statecharts*. Addison-Wesley. (Dead-state and forbidden-entry defects in statecharts.)
- **Hughes, John (2016).** "Experiences with QuickCheck: Testing the Hard Stuff and Staying Sane." In *A List of Successes That Can Change the World*, LNCS 9600, Springer, pp. 169–186.
- **Hughes, John (2020).** "How to Specify It! A Guide to Writing Properties of Pure Functions." In *Trends in Functional Programming (TFP 2019)*, LNCS 12053, Springer, pp. 58–83.
- **Jackson, Daniel (2012).** *Software Abstractions: Logic, Language, and Analysis* (rev. ed.; 1st ed. 2006). MIT Press.
- **King, Alexis (2019).** "Parse, Don't Validate." Technical essay, November 2019 (`lexi-lambda.github.io/blog/2019/11/05/parse-don-t-validate/`).
- **Lamport, Leslie (2002).** *Specifying Systems: The TLA+ Language and Tools for Hardware and Software Engineers*. Addison-Wesley.
- **Minsky, Yaron (2011).** "Effective ML." Talk at Jane Street / *ACM Queue* 9(9) ("OCaml for the Masses," 2011). ("Make illegal states unrepresentable.")
- **Mogensen, Erik.** *Welcome to the world of Statecharts* (`statecharts.dev`). (Practical statechart pitfalls: history-as-state and coupling to state names.)
- **Noonan, Matt (2018).** "Ghosts of Departed Proofs (Functional Pearl)." *Proceedings of the 11th ACM SIGPLAN International Symposium on Haskell (Haskell '18)*, pp. 119–131.
- **Parnas, David Lorge & Paul C. Clements (1986).** "A Rational Design Process: How and Why to Fake It." *IEEE Transactions on Software Engineering* SE-12(2):251–257.
- **Percival, Harry J. W. (2017).** *Test-Driven Development with Python* (2nd ed.). O'Reilly Media. (Double-loop TDD: outer E2E loop + inner unit loop, adapted here to proof-carrying inner loop + unmocked outer E2E loop.)
- **Ramadge, Peter J. & W. Murray Wonham (1987).** "Supervisory Control of a Class of Discrete Event Processes." *SIAM Journal on Control and Optimization* 25(1):206–230.
- **Samek, Miro (2008).** *Practical UML Statecharts in C/C++: Event-Driven Programming for Embedded Systems* (2nd ed.). Newnes / Elsevier.
- **Seemann, Mark (2017, 2020, 2022).** "Functional Architecture — The Pits of Success" (2017); "Impureim Sandwich" (2020); speculative up-front fetching / purity boundary articles (2022) (`blog.ploeh.dk`).
- **Turk, Derrick W. (2020).** "Fun With Simulated Typestate in Python 3.8." Technical essay, July 2020 (`usethe.computer`). (Distinct state types vs. flat records with status tags.)
- **Utting, Mark & Bruno Legeard (2007).** *Practical Model-Based Testing: A Tools Approach*. Morgan Kaufmann.
- **von Hanxleden, Reinhard et al. (2014).** "SCCharts: Sequentially Constructive Statecharts for Safety-Critical Applications." *Proceedings of PLDI '14*, pp. 372–383.
- **Wirth, Niklaus (1971).** "Program Development by Stepwise Refinement." *Communications of the ACM* 14(4):221–227.
- **Zave, Pamela & Michael Jackson (1997).** "Four Dark Corners of Requirements Engineering." *ACM Transactions on Software Engineering and Methodology (TOSEM)* 6(1):1–30. (`D, S ⊢ R`: separating domain assumptions from machine specifications.)

### Foundational & Supporting Literature

- **Asanović, Krste et al. (2006).** "The Landscape of Parallel Computing Research: A View from Berkeley." UC Berkeley EECS Technical Report UCB/EECS-2006-183. (The 13 computational motifs, with finite state machines as motif #13; building on Phil Colella, "Defining Software Requirements for Scientific Computing," 2004, and extended in Keutzer, Massingill, Mattson & Sanders, "A Design Pattern Language for Engineering (Parallel) Software," *Intel Technology Journal* 13(4), 2010.)
- **Backus, John (1978).** "Can Programming Be Liberated from the von Neumann Style? A Functional Style and Its Algebra of Programs." *Communications of the ACM* 21(8):613–641.
- **Claessen, Koen & John Hughes (2000).** "QuickCheck: A Lightweight Tool for Random Testing of Haskell Programs." *Proceedings of ICFP '00*, pp. 268–279.
- **Dijkstra, Edsger W. (1970).** "Notes on Structured Programming." EWD249, Technological University Eindhoven. ("Program testing can be used to show the presence of bugs, but never to show their absence.")
- **Dunfield, Jana & Neel Krishnaswami (2021).** "Bidirectional Typing." *ACM Computing Surveys* 54(5), Article 98. (See also Pierce & Turner, "Local Type Inference," *ACM TOPLAS* 22(1):1–44, 2000.)
- **Erbsen, Andres, Jade Philipoom, Jason Gross, Robert Sloan & Adam Chlipala (2019).** "Simple High-Level Code for Cryptographic Arithmetic — With Proofs, Without Compromises." *IEEE Symposium on Security and Privacy (S&P '19)*, pp. 1202–1219. (*Fiat-Cryptography*.)
- **Graham, Paul (1993).** *On Lisp: Advanced Techniques for Common Lisp*. Prentice Hall. (Bottom-up programming.)
- **Harel, David & Amir Pnueli (1985).** "On the Development of Reactive Systems." In *Logics and Models of Concurrent Systems*, NATO ASI Series F13, Springer, pp. 477–498. (The reactive vs. transformational split.)
- **Harel, David (1987).** "Statecharts: A Visual Formalism for Complex Systems." *Science of Computer Programming* 8(3):231–274.
- **Hawblitzel, Chris et al. (2015).** "IronFleet: Proving Practical Distributed Systems Correct." *Proceedings of SOSP '15*, pp. 1–17.
- **Hoare, C. A. R. (1969).** "An Axiomatic Basis for Computer Programming." *Communications of the ACM* 12(10):576–580. (See also Hoare, "Null References: The Billion Dollar Mistake," QCon London, 2009.)
- **Holzmann, Gerard J. (2006).** "The Power of 10: Rules for Developing Safety-Critical Code." *IEEE Computer* 39(6):95–97.
- **Howard, William A. (1980).** "The Formulae-as-Types Notion of Construction." In *To H. B. Curry: Essays on Combinatory Logic, Lambda Calculus and Formalism*, Academic Press, pp. 479–490.
- **Hudak, Paul (1996).** "Building Domain-Specific Embedded Languages." *ACM Computing Surveys* 28(4es), Article 196. (See also Ward, "Language-Oriented Programming," *Software—Concepts and Tools* 15(4):147–161, 1994; Steele, "Growing a Language," OOPSLA '98.)
- **Hughes, John (1989).** "Why Functional Programming Matters." *The Computer Journal* 32(2):98–107.
- **Klein, Gerwin et al. (2009).** "seL4: Formal Verification of an OS Kernel." *Proceedings of SOSP '09*, pp. 207–220.
- **Leroy, Xavier (2009).** "Formal Verification of a Realistic Compiler." *Communications of the ACM* 52(7):107–115. (*CompCert*.)
- **Misherghi, Ghassan & Zhendong Su (2006).** "HDD: Hierarchical Delta Debugging." *Proceedings of ICSE '06*, pp. 142–151. (See also Zeller & Hildebrandt, "Simplifying and Isolating Failure-Inducing Input," *IEEE TSE* 28(2):183–200, 2002; Sun, Li, Su & Su, "Perses: Syntax-Guided Program Reduction," *ICSE '18*, pp. 361–371.)
- **Moggi, Eugenio (1991).** "Notions of Computation and Monads." *Information and Computation* 93(1):55–92.
- **Parnas, David L. (1972).** "On the Criteria to Be Used in Decomposing Systems into Modules." *Communications of the ACM* 15(12):1053–1058.
- **Peyton Jones, Simon L. & Philip Wadler (1993).** "Imperative Functional Programming." *Proceedings of POPL '93*, pp. 71–84. (See also Wadler, "The Essence of Functional Programming," *POPL '92*, pp. 1–14.)
- **Strachey, Christopher (1967).** "Fundamental Concepts in Programming Languages." Lecture notes, International Summer School in Computer Programming, Copenhagen (reprinted *Higher-Order and Symbolic Computation* 13(1–2):11–49, 2000).
- **Wadler, Philip (2015).** "Propositions as Types." *Communications of the ACM* 58(12):75–84.
- **Wilcox, James R. et al. (2015).** "Verdi: A Framework for Implementing and Formally Verifying Distributed Systems." *Proceedings of PLDI '15*, pp. 357–368.
- **Yang, Xuejun, Yang Chen, Eric Eide & John Regehr (2011).** "Finding and Understanding Bugs in C Compilers." *Proceedings of PLDI '11*, pp. 283–294. (*Csmith* empirical evaluation showing 0 miscompilation bugs in CompCert's proved middle-end.)
- **Zinzindohoué, Jean-Karim, Karthikeyan Bhargavan, Jonathan Protzenko & Benjamin Beurdouche (2017).** "HACL\*: A Verified Modern Cryptographic Library." *Proceedings of CCS '17*, pp. 1789–1806.
