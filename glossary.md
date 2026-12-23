# Glossary (`aspergillus` v2)

The single vocabulary authority of `aspergillus` v2 (Stratum 0 of `docs/process.md`).
One word per concept, fixed before any invariant, type, or transition is authored.

## How to read this file

- **Every term carries a citation.** A published reference or canonical design document.
- **Every term row declares its part of speech**: `(n)`, `(v)`, `(adj)`, or `(pn)` immediately after the term.
- **Every noun and proper-name row carries a formal genus-differentia sentence** in the `ace-owl` column; `Brought` standing-library terms preserve their immutable `Brought` sentences verbatim.
- **One name per concept.** `machine` is used throughout (retiring `FSM`, `driver`, `pipeline`); `violation-tag` is the single closed diagnostic enum across all static doctrine and proof-quality checks (retiring split tag enums).

---

## 1. The Machine & Architecture

Lineage: Harel (1987); Harel & Naamad (1996); UML 2.5.1 Clause 14; Samek (2008); Seemann (2017); Bernhardt (2012); Minsky (2011); King (2019).

| term | ace-owl | definition | source |
|---|---|---|---|
| **machine** (n) | `Every machine is a declaration that contains a state and that contains a transition and that contains a guard.` | the complete state-transition declaration governing CLI and verification execution — every state, every transition, and every guard. | Harel 1987; `docs/process.md` |
| **state** (n) | `Every state is a closed value that carries a valid field.` | a condition the machine is in; a closed algebraic constructor carrying only the fields legal in that configuration. | Harel 1987; Minsky 2011 |
| **state rank** (n) | `Every state-rank is a value that measures a state.` | the well-founded `State.rank : State → Nat` measure decreasing on every transition toward terminal completion. | Harel 1987; `docs/invariants.md` INV-TEMP-02 |
| **terminal outcome** (n) | `Every terminal-outcome is a closed value.` | a closed terminal result of `Machine.step` (`.help`, `.checkClean`, `.checkViolations`, `.parseError`, `.refused`). | `docs/invariants.md` INV-CONTRACT-02 |
| **transition** (n) | `Every transition is a pure declaration that maps a state and that processes an event.` | a total pure move from a source state on an event to a target state or terminal outcome, optionally emitting pure effects. | Harel 1987; `docs/process.md` |
| **event** (n) | `Every event is a closed value that triggers a transition.` | a typed trigger returned by the shell trampoline or CLI parser to which a transition responds. | Harel 1987; UML 14 |
| **refusal event** (n) | `Every refusal-event is an event.` | a closed shell refusal event that drives any nonterminal machine state cleanly to a refusal. | `docs/invariants.md` INV-TEMP-04 |
| **guard** (n) | `Every guard is a pure predicate that protects a transition.` | a pure predicate that must hold for a transition to succeed; its failure yields a refusal. | UML 14 |
| **effect** (n) | `Every effect is a pure value that a trampoline executes.` | a pure data value emitted by a core transition describing one atomic I/O operation for the imperative shell trampoline. | Seemann 2017; `docs/process.md` §6.4 |
| **trampoline** (n) | `Every trampoline is a shell that executes an effect and that produces an event.` | the thin Topology-2 imperative loop that executes each pure effect and feeds the parsed event back into `Machine.step`. | Seemann 2017; `docs/process.md` §6.4 |
| **refusal** (n) | `Every refusal is a closed value.` | the closed failure payload (`reason`, `remedy`) returned when a guard or boundary check fails. | King 2019; `docs/process.md` |
| **refusal output** (n) | `Every refusal-output is an artifact that a trampoline emits.` | canonical JSON refusal output emitted by `aspergillus --json check <repo>` carrying `"ok": false` and exact deduplicated `"violationTags"`. | `docs/invariants.md` INV-CONTRACT-03 |
| **command** (n) | `Every command is a closed value that invokes a machine.` | a CLI subcommand invocation parsed into a closed `CliInvocation`. | `docs/invariants.md` INV-CORE-01 |
| **check invocation** (n) | `Every check-invocation is a command.` | a CLI `check` invocation parsed once into a closed `CliInvocation` before executing any effect. | `docs/invariants.md` INV-CONTRACT-01 |
| **cli argument** (n) | `Every cli-argument is a token.` | a command-line argument token passed to the compiled `aspergillus` binary. | `docs/invariants.md` INV-CONTRACT-01 |
| **unknown flag** (n) | `Every unknown-flag is a cli-argument.` | an unrecognized CLI flag or malformed option rejected fail-closed with exit code `2`. | `docs/invariants.md` INV-CONTRACT-01 |
| **help text** (n) | `Every help-text is an artifact that an executable derives.` | deterministic `--help` output derived from the shared closed CLI token table. | `docs/invariants.md` INV-ARCH-07 |
| **token table** (n) | `Every token-table is a closed value.` | the single closed CLI subcommand and flag table (`allSubcommands`, `allGlobalFlags`) shared by parsing and `--help`. | `docs/invariants.md` INV-ARCH-07 |
| **library** (n) | `Every library is an artifact that contains a declaration.` | a Lake Lean library target in the build graph. | Lean 4.35.0; `docs/writing-lean.md` |
| **pure core** (n) | `Every pure-core is a library that executes no side-effect and that imports no shell.` | the `AspergillusV2` Lean library target — zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`, standard axioms only. | Bernhardt 2012; `docs/writing-lean.md` |
| **shell** (n) | `Every shell is a library that executes an effect and that invokes an external-tool.` | the thin `AspergillusV2Shell` imperative boundary executing filesystem, Lake, Git, and Lean environment loading effects. | Bernhardt 2012; `docs/process.md` §6 |
| **side effect** (n) | `Every side-effect is an external process.` | any observable `IO`, `EIO`, `BaseIO`, `EST`, `unsafe`, or FFI side effect confined strictly outside the pure core. | Seemann 2017; `docs/invariants.md` INV-ARCH-02 |
| **external tool** (n) | `Every external-tool is a closed tool.` | a member of the closed `ExternalTool` sum (`git`, `lake`, `pantograph`) exclusively invoked inside `AspergillusV2Shell.ExternalTool`. | `docs/writing-lean.md` §6; `docs/process.md` |
| **tool boundary** (n) | `Every tool-boundary is a boundary.` | the sole authorized shell module (`AspergillusV2Shell.ExternalTool`) permitted to spawn external tools. | `docs/invariants.md` INV-ARCH-04 |
| **external invocation** (n) | `Every external-invocation is a process.` | an invocation of a host external tool (`IO.Process.*`, `Lean.findSysroot`) confined to the tool boundary with an explicit exit policy. | `docs/invariants.md` INV-ARCH-04 |
| **exit policy** (n) | `Every exit-policy is a closed value.` | an explicit closed policy governing acceptable exit codes from an external tool invocation. | `docs/invariants.md` INV-ARCH-04 |
| **raw primitive** (n) | `Every raw-primitive is a value that carries no invariant.` | an unvalidated primitive type (`String`, `Nat`, `Bool`, `Option`, fixed-width integers) forbidden in pure-core domain records outside `*.Types.Values`. | King 2019; `docs/writing-lean.md` |
| **value wrapper** (n) | `Every value-wrapper is a declaration that carries a kernel-proof.` | a single-constructor `structure` in `*.Types.Values.*` with `private mk ::` and a non-trivial `Prop` invariant referencing its carrier. | King 2019; `docs/writing-lean.md` |
| **domain declaration** (n) | `Every domain-declaration is a declaration.` | a pure-core `structure` or `inductive` declaration outside `*.Types.Values.*`. | `docs/invariants.md` INV-ARCH-03 |
| **production declaration** (n) | `Every production-declaration is a declaration.` | a declaration in a production library or executable target. | `docs/invariants.md` INV-ARCH-05 |
| **pure declaration** (n) | `Every pure-declaration is a declaration.` | a non-auxiliary theorem or definition in a pure module. | `docs/invariants.md` INV-PROOF-ALIAS-01 |
| **duplicate declaration** (n) | `Every duplicate-declaration is a declaration.` | a structurally duplicate definition or Di Cosmo duplicate theorem statement flagged by `AspergillusV2.Dedupe`. | `docs/invariants.md` INV-DEDUPE-01 |
| **escape hatch** (n) | `Every escape-hatch is a declaration.` | a prohibited `partial`, `sorry`, unauthorized `unsafe`, `panic*`, `getD`, `!`, or local `@[csimp]` escape hatch in production code. | `docs/invariants.md` INV-ARCH-05 |
| **pure checker** (n) | `Every pure-checker is a declaration.` | a pure-core static analyzer or recursive traversal that terminates structurally or by well-founded measure with zero arbitrary fuel. | `docs/invariants.md` INV-ARCH-06 |
| **fuel constant** (n) | `Every fuel-constant is a value.` | an arbitrary hardcoded recursion fuel constant forbidden in pure checkers. | `docs/invariants.md` INV-ARCH-06 |
| **closed match** (n) | `Every closed-match is a declaration.` | a pattern match over a closed sum type (`Machine.step`, CLI parser, `ViolationTag.code`, `counterexample`) enforced total and exhaustive without wildcard catch-alls. | `docs/invariants.md` INV-LOGIC-02 |
| **alias binder** (n) | `Every alias-binder is a declaration.` | a redundant signature alias binder `(v : T) (hv : v = rhs)` or proof-body rebinding adapter forbidden by `INV-PROOF-ALIAS-01`. | `docs/invariants.md` INV-PROOF-ALIAS-01 |
| **admitted axiom** (n) | `Every admitted-axiom is a declaration.` | a non-standard or unsound axiom (`sorryAx`, `Lean.ofReduceBool`, custom axiom) forbidden in kernel proofs. | `docs/invariants.md` INV-LOGIC-01 |
| **build graph** (n) | `Every build-graph is an acyclic artifact that defines a library and that defines an executable.` | the Lake `lakefile.toml` target and module dependency DAG decoded through Lake's own config decoders. | Lean 4.35.0; `docs/writing-lean.md` |
| **weak option** (n) | `Every weak-option is a token.` | a weakened Lean compiler flag or `-Dweak.*` override disabling `autoImplicit = false`, `relaxedAutoImplicit = false`, or `warningAsError = true`. | `docs/invariants.md` INV-ARCH-08 |
| **stale artifact** (n) | `Every stale-artifact is an artifact.` | a stale `.olean` or mismatched `.setup.json` artifact rejected fail-closed during build-graph verification. | `docs/invariants.md` INV-ARCH-08 |
| **olean** (n) | `Every olean is an artifact.` | a compiled Lean `.olean` binary module artifact checked by kernel replay and freshness verification. | Lean 4.35.0; `docs/invariants.md` INV-ARCH-09 |
| **tracked file** (n) | `Every tracked-file is an artifact.` | a tracked, non-ignored `.lean` source file enumerated by `git ls-files`. | `docs/invariants.md` DA-GIT-01 |
| **kernel replay** (n) | `Every kernel-replay is a pass that verifies an olean.` | re-checking every declaration stored in the `.olean` of a checked module with `Lean.Kernel.Environment.replay` against a base environment of its external imports, independent of whether the build checked them. | Lean 4.35.0 `Lean.Replay`; `docs/invariants.md` INV-ARCH-09 |
| **build directory** (n) | `Every build-directory is an artifact that Lake decodes.` | the package `buildDir` decoded by `Lake.PackageConfig.decodeToml` (default `.lake/build`), resolved against the repository root; `ir/` holds `.setup.json` and `lib/lean/` holds `.olean` files. | Lean 4.35.0 Lake; `docs/invariants.md` INV-ARCH-09 |

---

## 2. Method, Strata, Verification, and Testing

Lineage: Abelson & Sussman (1996); Abrial (2010); Lamport (2002); Dijkstra (1976); Wirth (1971); Zave & Jackson (1997); Chow (1978); Utting & Legeard (2007); Percival (2017); Hughes (2020).

| term | ace-owl | definition | source |
|---|---|---|---|
| **stratum** (n, pl. strata) | `Every stratum is a layer that defines a primitive and that guides a machine.` | one numbered layer of `docs/process.md`: vocabulary (0), invariants (1), closed types and `Machine` (2), residual proofs (3), edge parsing (4), compiler totality (5), vertical slice (6), and boundary/E2E checks (8). | Abelson & Sussman 1996 §2.2.4; `docs/process.md` |
| **layer** (n) | `Every layer is an artifact.` | one architectural stratum in the bottom-up language hierarchy. | Abelson & Sussman 1996 §2.2.4 |
| **primitive** (n) | `Every primitive is a declaration.` | a foundational closed type or combinator defined at a stratum. | Abelson & Sussman 1996 §2.2.4 |
| **rung** (n) | `Every rung is a level that classifies an enforcer.` | one ordered enforcement strength: `Construction` (unrepresentable in types/build graph), `Proof` (kernel-checked theorem), or `Check` (real-surface executable oracle). | `docs/process.md` |
| **level** (n) | `Every level is a value.` | an ordered classification rank in the enforcement hierarchy. | `docs/process.md` |
| **enforcer** (n) | `Every enforcer is a declaration that enforces an invariant.` | the concrete type, kernel proof, or real-binary oracle that guarantees a `machine-clause`. | `docs/process.md` |
| **invariant** (n) | `Every invariant is a clause that protects a reachable state.` | a formal rule (`machine-clause` or `domain-assumption`) that holds across every reachable state or external boundary. | Abrial 2010; Lamport 2002 |
| **machine clause** (n) | `Every machine-clause is a clause that a machine enforces.` | a formal specification clause enforced by `aspergillus` v2 at its highest rung (`Construction → Proof → Check`). | Zave & Jackson 1997 |
| **domain assumption** (n) | `Every domain-assumption is a clause that states an external fact and that names a boundary.` | an external-world fact trusted at a host boundary (`Git`, `Lake`, `Lean`) and verified at runtime rather than proved in the kernel. | Zave & Jackson 1997 |
| **fact** (n) | `Every fact is a clause.` | an external-world premise assumed at a host boundary. | Zave & Jackson 1997 |
| **kernel proof** (n) | `Every kernel-proof is a declaration that Lean verifies.` | a zero-`sorry` theorem checked by Lean's kernel depending strictly on `propext`, `Classical.choice`, and `Quot.sound`. | de Moura & Ullrich 2021; `docs/writing-proofs.md` |
| **tour** (n) | `Every tour is a run that traverses a transition.` | a minimal event walk computed over `Machine` traversing every declared transition at least once. | Chow 1978; Utting & Legeard 2007; `docs/process.md` §7 |
| **e2e test** (n) | `Every e2e-test is an oracle that invokes a compiled executable.` | a hermetic, isolated, unmocked test executing the real compiled `aspergillus` binary at its CLI boundary. | Percival 2017; `docs/process.md` §8.4 |
| **unit test** (n) | `Every unit-test is an artifact.` | an example-based white-box unit test script over pure core functions, forbidden by `INV-TEST-01`. | Percival 2017; `docs/invariants.md` INV-TEST-01 |
| **test suite** (n) | `Every test-suite is an artifact.` | the test directory and production codebase audited for zero mocks, stubs, or fakes (`INV-TEST-02`). | `docs/invariants.md` INV-TEST-02 |
| **mock** (n) | `Every mock is an artifact.` | a fake, stub, or test double forbidden anywhere in production code or `Tests/`. | `docs/invariants.md` INV-TEST-02 |
| **mutation patch** (n) | `Every mutation-patch is an artifact that triggers a violation-tag.` | a compiling minimal mutation applied to a clean isolated repository that must force the real `aspergillus` binary to emit the exact expected `violation-tag`. | `docs/the-mutation-check.md` |
| **sabotage check** (n) | `Every sabotage-check is a pass that disables an enforcer and that observes a failure.` | a mechanical verification on a throwaway copy confirming that disabling the checker flips every `violation-tag` counterexample red. | `docs/the-mutation-check.md` |
| **failure** (n) | `Every failure is a verdict.` | a failing verification outcome observed when an enforcer is sabotaged or a counterexample triggers. | `docs/the-mutation-check.md` |

---

## 3. AspergillusV2 Pass Domains

Lineage: `docs/roadmap.md`; `docs/writing-proofs.md`; `docs/the-mutation-check.md`.

| term | ace-owl | definition | source |
|---|---|---|---|
| **doctrine** (n) | `Every doctrine is a pure pass that inspects an environment and that emits a violation.` | static architectural, purity, type-discipline, and software-proof quality inspection over elaborated `Lean.Environment` and parsed source commands. | `docs/roadmap.md` §2 |
| **doctrine filter** (n) | `Every doctrine-filter is a pure declaration.` | a pure finding-aggregation or subsumption filter (`checkTestDoctrine`, `filterSubsumedRoleFindings`, `filterSubsumedReachabilityFindings`) that conserves refusals. | `docs/invariants.md` INV-LOGIC-03 |
| **environment** (n) | `Every environment is an artifact.` | an elaborated Lean `Environment` loaded from compiled `.olean` artifacts. | Lean 4.35.0 |
| **violation tag** (n) | `Every violation-tag is a closed value that classifies a violation.` | the single authoritative finite enum `ViolationTag` (with injective `code`, `all`, `mem_all`, `all_nodup`) spanning all `Doctrine` and proof-quality refusal classes. | `docs/the-mutation-check.md`; `docs/roadmap.md` §3 |
| **violation** (n) | `Every violation is a closed value that carries a violation-tag and that names a target.` | one structured refusal finding (`tag`, `target`, `detail`) emitted by `Doctrine`. | `docs/roadmap.md` §2 |
| **target** (n) | `Every target is a token.` | the named declaration, module, or file cited by a violation. | `docs/roadmap.md` §2 |
| **field** (n) | `Every field is a value.` | a typed field carried by a closed state or value record. | Minsky 2011 |
| **predicate** (n) | `Every predicate is a declaration.` | a pure decidable or propositional condition guarding a transition. | UML 14 |
| **byte span** (n) | `Every byte-span is a value-wrapper that bounds a source-interval.` | a validated half-open UTF-8 byte interval `[start, stop)` with `start ≤ stop` by construction. | `docs/roadmap.md` §4 Phase 1 |
| **source interval** (n) | `Every source-interval is a value.` | a half-open UTF-8 byte range `[start, stop)` inside a source file. | `docs/roadmap.md` §4 Phase 1 |
| **disjoint spans** (n) | `Every disjoint-spans is a value that carries an edit-list.` | a sorted, strictly non-overlapping sequence of `SpanEdit`s applied atomically against original source byte offsets. | `docs/roadmap.md` §4 Phase 1 |
| **edit list** (n) | `Every edit-list is a value.` | a sorted sequence of non-overlapping byte-span replacements. | `docs/roadmap.md` §4 Phase 1 |
| **cst node** (n) | `Every cst-node is an artifact that carries a byte-span.` | a closed concrete syntax tree lowered from `Lean.Syntax` (or `libtree-sitter` in Phase 3) with strictly positive `nodeCount`. | `docs/roadmap.md` §2, §4 |
| **contraction** (n) | `Every contraction is a terminating pass that shrinks a cst-node.` | well-founded fixpoint CST minimization (`termination_by nodeCount`) preserving an acceptance predicate. | `docs/roadmap.md` §2; `docs/process.md` §6.6 |
| **spec gap** (n) | `Every spec-gap is a closed value that classifies a deletion.` | classification of a candidate deletion as `.removableBloat` vs. `.missingSpecClause`. | `docs/roadmap.md` §2 |
| **deletion** (n) | `Every deletion is a value.` | a candidate syntactic removal that survives compiler and oracle checks during contraction. | `docs/roadmap.md` §2 |
| **statement certificate** (n) | `Every statement-certificate is an artifact that records a declaration and that records an axiom-set.` | a pure snapshot of declaration statements, body hashes, and axiom sets proving `NoHarm` across `Temper` or `Mend` rewrites. | `docs/roadmap.md` §3 |
| **axiom set** (n) | `Every axiom-set is a value.` | the set of Lean axioms depended on by a protected theorem or declaration. | `docs/roadmap.md` §3 |
| **dependency closure** (n) | `Every dependency-closure is an artifact.` | the transitive constant-dependency closure of a protected theorem's elaborated type verified by `AspergillusV2.Certificate`. | `docs/invariants.md` INV-CERT-01 |
| **bridge witness** (n) | `Every bridge-witness is a kernel-proof.` | a `Lean.Kernel.Environment.replay`-verified bridge theorem certifying an intentional protected-theorem reshape. | `docs/invariants.md` INV-CERT-01 |
| **temper** (n) | `Every temper is a pass that rewrites a cst-node and that preserves a statement-certificate.` | equivalence-preserving Lean refactoring passes over `DisjointSpans` verified by `Pantograph` + `lake build`. | `docs/roadmap.md` §2 |
| **local temper** (n) | `Every local-temper is a temper.` | the combined `Temper.Local` and `Temper.Hoist` mechanical cleanup and hoisting passes. | `docs/invariants.md` INV-TEMP-06 |
| **temper loop** (n) | `Every temper-loop is a pass.` | the combined `Contraction → Local → Hoist → Bundle → ShrinkProof` well-founded fixpoint loop. | `docs/invariants.md` INV-TEMP-07 |
| **shrink gate** (n) | `Every shrink-gate is a predicate.` | `Temper.ShrinkProof.evaluateShrinkGate`, accepting candidate proof replacements strictly on standard axioms, CST shrink, non-increasing DAG nodes, and bounded heartbeats. | `docs/invariants.md` INV-TEMP-07 |
| **mend** (n) | `Every mend is a pass that repairs a diagnostic and that preserves a statement-certificate.` | rule-driven Lean toolchain-upgrade repair over body-only edits preserving theorem statements and axiom sets. | `docs/roadmap.md` §2 |
| **diagnostic** (n) | `Every diagnostic is a value.` | a compiler or linter message produced by Lean during elaboration. | `docs/roadmap.md` §2 |
| **dedupe pass** (n) | `Every dedupe-pass is a pass.` | `AspergillusV2.Dedupe`, lowering declarations into `DedupeIR` and enforcing exact duplicate definition and Di Cosmo theorem checks. | `docs/invariants.md` INV-DEDUPE-01 |
| **dedupe channel** (n) | `Every dedupe-channel is a closed value.` | a closed disjoint channel partitioning declarations during deduplication. | `docs/invariants.md` INV-DEDUPE-01 |
| **anti unifier** (n) | `Every anti-unifier is a pass.` | `AspergillusV2.Dedupe.AntiUnify`, running linear-time higher-order pattern anti-unification over bucketed `DedupeIR` targets. | `docs/invariants.md` INV-DEDUPE-02 |
| **mdl cluster** (n) | `Every mdl-cluster is a closed value.` | a proof-carrying anti-unification cluster with at least two instances, bounded hole arity, and positive Stitch MDL savings. | `docs/invariants.md` INV-DEDUPE-02 |
| **net savings** (n) | `Every net-savings is a value.` | strictly positive Stitch MDL compression gain required to retain a cluster. | `docs/invariants.md` INV-DEDUPE-02 |
| **fca pass** (n) | `Every fca-pass is a pass.` | `AspergillusV2.Fca`, computing formal concepts over proof-carrying `PackedBitSet` contexts via fuel-free Ganter `NextClosure`. | `docs/invariants.md` INV-DEDUPE-03 |
| **formal concept** (n) | `Every formal-concept is a closed value.` | an extent-intent pair computed over a formal context by `AspergillusV2.Fca`. | `docs/invariants.md` INV-DEDUPE-03 |
| **galois adjunction** (n) | `Every galois-adjunction is a clause.` | the kernel-proved Galois connection property `A ⊆ B′ ↔ B ⊆ A′` enforced by `AspergillusV2.Fca`. | `docs/invariants.md` INV-DEDUPE-03 |
| **stitch pass** (n) | `Every stitch-pass is a pass.` | `AspergillusV2.Dedupe.Stitch`, running bounded top-down branch-and-bound MDL abstraction search with virtual corpus masking. | `docs/invariants.md` INV-DEDUPE-04 |
| **corpus site** (n) | `Every corpus-site is a value.` | an occurrence site masked via proof-carrying `PackedBitSet` between Stitch extraction rounds. | `docs/invariants.md` INV-DEDUPE-04 |
| **stitch abstraction** (n) | `Every stitch-abstraction is a closed value.` | a shared abstraction extracted by `AspergillusV2.Dedupe.Stitch` across at least two disjoint corpus sites. | `docs/invariants.md` INV-DEDUPE-04 |
| **clone pass** (n) | `Every clone-pass is a pass.` | `AspergillusV2.Dedupe.CstClones`, computing trivia-stripped rolling Merkle-subtree Type-2 clone hashes over parsed `Lean.Syntax`. | `docs/invariants.md` INV-DEDUPE-05 |
| **cst clone** (n) | `Every cst-clone is a closed value.` | a verified Type-2 syntactic clone group across at least two tactic-block or fixture-builder sites. | `docs/invariants.md` INV-DEDUPE-05 |

---

## 4. Proper Names (Toolchain)

| term | ace-owl | definition | source |
|---|---|---|---|
| **Git** (pn) | `Git is a durable store that stores a commit and that stores a block.` | the version-control system enumerating tracked files and storing commits. | `docs/invariants.md` DA-GIT-01 |
| **Lake** (pn) | `Lake is a tool that decodes a build-graph.` | Lean 4's build system decoding `lakefile.toml` and checking `.olean` freshness. | `docs/invariants.md` DA-LAKE-01 |
| **Lean** (pn) | `Lean is a compiler that verifies a kernel-proof.` | Lean 4.35.0, the implementation language, elaborator, and proof kernel. | `docs/invariants.md` DA-LEAN-01 |

---

## 5. Verbs

| term | ace-owl | definition | source |
|---|---|---|---|
| **bound** (v) | — | to delimit a source byte interval `[start, stop)` with `start ≤ stop`. | `docs/roadmap.md` §4 |
| **check** (v) | — | to verify a property or detect a violation over an environment or declaration. | `docs/invariants.md` INV-DEDUPE-01 |
| **classify** (v) | — | to assign a value or violation to a closed enum variant. | `docs/roadmap.md` §3 |
| **compute** (v) | — | to derive a deterministic pure value from inputs. | `docs/invariants.md` INV-DEDUPE-03 |
| **conserve** (v) | — | to retain every refusal or finding without loss across filtering or recursion. | `docs/invariants.md` INV-LOGIC-03 |
| **decode** (v) | — | to parse a build manifest or binary artifact into closed domain values. | `docs/invariants.md` DA-LAKE-01 |
| **decrease** (v) | — | to strictly reduce a well-founded rank measure on every transition. | `docs/invariants.md` INV-TEMP-02 |
| **define** (v) | — | to declare a target, primitive, or lemma in a formal artifact. | `docs/process.md` |
| **derive** (v) | — | to compute deterministically from a single authoritative source. | `docs/invariants.md` INV-ARCH-07 |
| **detect** (v) | — | to identify a clone or defect deterministically. | `docs/invariants.md` INV-DEDUPE-05 |
| **disable** (v) | — | to neutralize an enforcer during a sabotage check. | `docs/the-mutation-check.md` |
| **drive** (v) | — | to step a pure machine through its shell trampoline loop. | `docs/invariants.md` INV-CORE-01 |
| **emit** (v) | — | to output a structured finding, patch, or JSON payload. | `docs/roadmap.md` §2 |
| **enforce** (v) | — | to guarantee a machine clause at a declared enforcement rung. | `docs/process.md` |
| **enumerate** (v) | — | to list tracked files accurately at the Git boundary. | `docs/invariants.md` DA-GIT-01 |
| **evaluate** (v) | — | to decide an acceptance gate deterministically. | `docs/invariants.md` INV-TEMP-07 |
| **execute** (v) | — | to perform a machine step, effect, or side effect. | `docs/process.md` |
| **extract** (v) | — | to hoist a shared abstraction from corpus occurrences. | `docs/invariants.md` INV-DEDUPE-04 |
| **guide** (v) | — | to structure the design and verification order of a machine. | `docs/process.md` |
| **hash** (v) | — | to compute a rolling Merkle digest over a syntax subtree. | `docs/invariants.md` INV-DEDUPE-05 |
| **import** (v) | — | to depend on another Lean library module. | `docs/invariants.md` INV-ARCH-01 |
| **inspect** (v) | — | to analyze an elaborated environment or parsed command list. | `docs/roadmap.md` §2 |
| **load** (v) | — | to import elaborated constants from compiled `.olean` artifacts. | `docs/invariants.md` DA-LEAN-01 |
| **map** (v) | — | to transition a source state to a target state. | Harel 1987 |
| **mask** (v) | — | to mark already-covered occurrence sites in a virtual corpus bitset. | `docs/invariants.md` INV-DEDUPE-04 |
| **measure** (v) | — | to assign a well-founded natural-number rank to a machine state. | `docs/invariants.md` INV-TEMP-02 |
| **name** (v) | — | to identify a target or boundary explicitly. | `docs/process.md` |
| **observe** (v) | — | to witness an expected failure during sabotage checking. | `docs/the-mutation-check.md` |
| **partition** (v) | — | to divide declarations into closed disjoint channels. | `docs/invariants.md` INV-DEDUPE-01 |
| **preserve** (v) | — | to keep an invariant, certificate, or relation unchanged across a rewrite or step. | `docs/roadmap.md` §3 |
| **protect** (v) | — | to guard a transition or reachable state against illegal moves. | UML 14 |
| **reject** (v) | — | to refuse an invalid flag, option, or artifact fail-closed. | `docs/invariants.md` INV-CONTRACT-01 |
| **repair** (v) | — | to fix a compiler diagnostic via body-only rewrite rules. | `docs/roadmap.md` §2 |
| **retain** (v) | — | to keep only clusters satisfying all proof-carrying thresholds. | `docs/invariants.md` INV-DEDUPE-02 |
| **rewrite** (v) | — | to transform a concrete syntax tree over disjoint byte spans. | `docs/roadmap.md` §2 |
| **shrink** (v) | — | to strictly reduce syntactic size while preserving acceptance. | `docs/invariants.md` INV-TEMP-05 |
| **traverse** (v) | — | to walk every transition along a computed machine tour. | Chow 1978 |
| **trigger** (v) | — | to activate a transition or force a refusal violation tag. | `docs/the-mutation-check.md` |
| **use** (v) | — | to depend on an axiom, escape hatch, fuel constant, or boundary. | `docs/invariants.md` INV-ARCH-05 |

---

## 6. Adjectives

| term | ace-owl | definition | source |
|---|---|---|---|
| **acyclic** (adj) | — | containing no directed dependency cycle. | `docs/writing-lean.md` |
| **admissible** (adj) | — | satisfying the machine's state invariants. | `docs/invariants.md` INV-CONTRACT-02 |
| **exhaustive** (adj) | — | covering every constructor of a closed sum without wildcards. | `docs/invariants.md` INV-LOGIC-02 |
| **external** (adj) | — | crossing the boundary outside the pure Lean core. | `docs/process.md` |
| **nonterminal** (adj) | — | designating a machine state that has not yet reached `.done`. | `docs/invariants.md` INV-TEMP-04 |
| **pure** (adj) | — | free of `IO`, `unsafe`, and side effects. | Bernhardt 2012 |
| **reachable** (adj) | — | attainable from the initial state via `runEvents`. | `docs/invariants.md` INV-TEMP-03 |
| **terminating** (adj) | — | guaranteed to finish in finitely many steps by a well-founded measure. | `docs/invariants.md` INV-TEMP-05 |
| **total** (adj) | — | defined on every input with zero partiality or panics. | `docs/invariants.md` INV-LOGIC-02 |
| **valid** (adj) | — | satisfying its closed domain invariant by construction. | Minsky 2011 |
