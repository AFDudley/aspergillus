# Glossary (`aspergillus` v2)

The single vocabulary authority of `aspergillus` v2 (Stratum 0 of `docs/process.md`).
One word per concept, fixed before any invariant, type, or transition is authored.

## How to read this file

- **Every term carries a citation.** A published reference or canonical design document.
- **Every term row declares its part of speech**: `(n)`, `(v)`, `(adj)`, or `(pn)` immediately after the term.
- **Every noun and proper-name row carries a formal genus-differentia sentence** in the `ace-owl` column.
- **One name per concept.** `machine` is used throughout (retiring `FSM`, `driver`, `pipeline`); `violation-tag` is the single closed diagnostic enum across all static doctrine and proof-quality checks (retiring split tag enums).

---

## 1. The Machine & Architecture

Lineage: Harel (1987); Harel & Naamad (1996); UML 2.5.1 Clause 14; Samek (2008); Seemann (2017); Bernhardt (2012); Minsky (2011); King (2019).

| term | ace-owl | definition | source |
|---|---|---|---|
| **machine** (n) | `Every machine is a declaration that contains a state and that contains a transition and that contains a guard.` | the complete state-transition declaration governing CLI and verification execution — every state, every transition, and every guard. | Harel 1987; `docs/process.md` |
| **state** (n) | `Every state is a closed value that carries a valid field.` | a condition the machine is in; a closed algebraic constructor carrying only the fields legal in that configuration. | Harel 1987; Minsky 2011 |
| **transition** (n) | `Every transition is a pure declaration that maps a state and that processes an event.` | a total pure move from a source state on an event to a target state or terminal outcome, optionally emitting pure effects. | Harel 1987; `docs/process.md` |
| **event** (n) | `Every event is a closed value that triggers a transition.` | a typed trigger returned by the shell trampoline or CLI parser to which a transition responds. | Harel 1987; UML 14 |
| **guard** (n) | `Every guard is a pure predicate that protects a transition.` | a pure predicate that must hold for a transition to succeed; its failure yields a refusal. | UML 14 |
| **effect** (n) | `Every effect is a pure value that a trampoline executes.` | a pure data value emitted by a core transition describing one atomic I/O operation for the imperative shell trampoline. | Seemann 2017; `docs/process.md` §6.4 |
| **trampoline** (n) | `Every trampoline is a shell that executes an effect and that produces an event.` | the thin Topology-2 imperative loop that executes each pure effect and feeds the parsed event back into `Machine.step`. | Seemann 2017; `docs/process.md` §6.4 |
| **refusal** (n) | `Every refusal is a closed value.` | the closed failure payload (`reason`, `remedy`) returned when a guard or boundary check fails. | King 2019; `docs/process.md` |
| **pure core** (n) | `Every pure-core is a library that executes no side-effect and that imports no shell.` | the `AspergillusV2` Lean library target — zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`, standard axioms only. | Bernhardt 2012; `docs/writing-lean.md` |
| **shell** (n) | `Every shell is a library that executes an effect and that invokes an external-tool.` | the thin `AspergillusV2Shell` imperative boundary executing filesystem, Lake, Git, and Lean environment loading effects. | Bernhardt 2012; `docs/process.md` §6 |
| **external tool** (n) | `Every external-tool is a closed value that names a host binary.` | a member of the closed `ExternalTool` sum (`git`, `lake`, `pantograph`) exclusively invoked inside `AspergillusV2Shell.ExternalTool`. | `docs/writing-lean.md` §6; `docs/process.md` |
| **raw primitive** (n) | `Every raw-primitive is a primitive that carries no invariant.` | an unvalidated primitive type (`String`, `Nat`, `Bool`, `Option`, fixed-width integers) forbidden in pure-core domain records outside `*.Types.Values`. | King 2019; `docs/writing-lean.md` |
| **value wrapper** (n) | `Every value-wrapper is a structure that carries a proof and that restricts a constructor.` | a single-constructor `structure` in `*.Types.Values.*` with `private mk ::` and a non-trivial `Prop` invariant referencing its carrier. | King 2019; `docs/writing-lean.md` |
| **build graph** (n) | `Every build-graph is an acyclic artifact that defines a library and that defines an executable.` | the Lake `lakefile.toml` target and module dependency DAG decoded through Lake's own config decoders. | Lean 4.35.0; `docs/writing-lean.md` |
| **kernel replay** (n) | `Every kernel-replay is a check that submits a declaration to a kernel and that reads a olean.` | re-checking every declaration stored in the `.olean` of a checked module with `Lean.Kernel.Environment.replay` against a base environment of its external imports, independent of whether the build checked them. | Lean 4.35.0 `Lean.Replay`; `docs/invariants.md` INV-ARCH-09 |
| **build directory** (n) | `Every build-directory is a directory that holds a olean and that Lake decodes.` | the package `buildDir` decoded by `Lake.PackageConfig.decodeToml` (default `.lake/build`), resolved against the repository root; `ir/` holds `.setup.json` and `lib/lean/` holds `.olean` files. | Lean 4.35.0 Lake; `docs/invariants.md` INV-ARCH-09 |

---

## 2. Method, Strata, Verification, and Testing

Lineage: Abelson & Sussman (1996); Abrial (2010); Lamport (2002); Dijkstra (1976); Wirth (1971); Zave & Jackson (1997); Chow (1978); Utting & Legeard (2007); Percival (2017); Hughes (2020).

| term | ace-owl | definition | source |
|---|---|---|---|
| **stratum** (n, pl. strata) | `Every stratum is a layer that defines a primitive and that guides a machine.` | one numbered layer of `docs/process.md`: vocabulary (0), invariants (1), closed types and `Machine` (2), residual proofs (3), edge parsing (4), compiler totality (5), vertical slice (6), and boundary/E2E checks (8). | Abelson & Sussman 1996 §2.2.4; `docs/process.md` |
| **rung** (n) | `Every rung is a level that classifies an enforcer.` | one ordered enforcement strength: `Construction` (unrepresentable in types/build graph), `Proof` (kernel-checked theorem), or `Check` (real-surface executable oracle). | `docs/process.md` |
| **enforcer** (n) | `Every enforcer is a declaration that enforces an invariant.` | the concrete type, kernel proof, or real-binary oracle that guarantees a `machine-clause`. | `docs/process.md` |
| **invariant** (n) | `Every invariant is a clause that protects a reachable state.` | a formal rule (`machine-clause` or `domain-assumption`) that holds across every reachable state or external boundary. | Abrial 2010; Lamport 2002 |
| **machine clause** (n) | `Every machine-clause is a clause that a machine enforces.` | a formal specification clause enforced by `aspergillus` v2 at its highest rung (`Construction → Proof → Check`). | Zave & Jackson 1997 |
| **domain assumption** (n) | `Every domain-assumption is a clause that states an external fact and that names a boundary.` | an external-world fact trusted at a host boundary (`Git`, `Lake`, `Lean`) and verified at runtime rather than proved in the kernel. | Zave & Jackson 1997 |
| **kernel proof** (n) | `Every kernel-proof is a proof that Lean verifies.` | a zero-`sorry` theorem checked by Lean's kernel depending strictly on `propext`, `Classical.choice`, and `Quot.sound`. | de Moura & Ullrich 2021; `docs/writing-proofs.md` |
| **tour** (n) | `Every tour is a run that traverses a transition.` | a minimal event walk computed over `Machine` traversing every declared transition at least once. | Chow 1978; Utting & Legeard 2007; `docs/process.md` §7 |
| **e2e test** (n) | `Every e2e-test is an unmocked oracle that invokes an executable.` | a hermetic, isolated, unmocked test executing the real compiled `aspergillus` binary at its CLI boundary. | Percival 2017; `docs/process.md` §8.4 |
| **mutation patch** (n) | `Every mutation-patch is a test fixture that triggers a violation-tag.` | a compiling minimal mutation applied to a clean isolated repository that must force the real `aspergillus` binary to emit the exact expected `violation-tag`. | `docs/the-mutation-check.md` |
| **sabotage check** (n) | `Every sabotage-check is a check that disables an enforcer and that observes a failure.` | a mechanical verification on a throwaway copy confirming that disabling the checker flips every `violation-tag` counterexample red. | `docs/the-mutation-check.md` |

---

## 3. AspergillusV2 Pass Domains

Lineage: `docs/roadmap.md`; `docs/writing-proofs.md`; `docs/the-mutation-check.md`.

| term | ace-owl | definition | source |
|---|---|---|---|
| **doctrine** (n) | `Every doctrine is a pure pass that inspects an environment and that emits a violation.` | static architectural, purity, type-discipline, and software-proof quality inspection over elaborated `Lean.Environment` and parsed source commands. | `docs/roadmap.md` §2 |
| **violation tag** (n) | `Every violation-tag is a closed value that classifies a violation.` | the single authoritative finite enum `ViolationTag` (with injective `code`, `all`, `mem_all`, `all_nodup`) spanning all `Doctrine` and proof-quality refusal classes. | `docs/the-mutation-check.md`; `docs/roadmap.md` §3 |
| **violation** (n) | `Every violation is a closed value that carries a violation-tag and that names a target.` | one structured refusal finding (`tag`, `target`, `detail`) emitted by `Doctrine`. | `docs/roadmap.md` §2 |
| **byte span** (n) | `Every byte-span is a value-wrapper that bounds a source interval.` | a validated half-open UTF-8 byte interval `[start, stop)` with `start ≤ stop` by construction. | `docs/roadmap.md` §4 Phase 1 |
| **disjoint spans** (n) | `Every disjoint-spans is a value that carries a sorted edit list.` | a sorted, strictly non-overlapping sequence of `SpanEdit`s applied atomically against original source byte offsets. | `docs/roadmap.md` §4 Phase 1 |
| **cst node** (n) | `Every cst-node is a positioned syntax tree that carries a byte-span.` | a closed concrete syntax tree lowered from `Lean.Syntax` (or `libtree-sitter` in Phase 3) with strictly positive `nodeCount`. | `docs/roadmap.md` §2, §4 |
| **contraction** (n) | `Every contraction is a terminating pass that shrinks a cst-node.` | well-founded fixpoint CST minimization (`termination_by nodeCount`) preserving an acceptance predicate. | `docs/roadmap.md` §2; `docs/process.md` §6.6 |
| **spec gap** (n) | `Every spec-gap is a closed value that classifies a surviving deletion.` | classification of a candidate deletion as `.removableBloat` vs. `.missingSpecClause`. | `docs/roadmap.md` §2 |
| **statement certificate** (n) | `Every statement-certificate is a closed snapshot that records a declaration and that records an axiom set.` | a pure snapshot of declaration statements, body hashes, and axiom sets proving `NoHarm` across `Temper` or `Mend` rewrites. | `docs/roadmap.md` §3 |
| **temper** (n) | `Every temper is a pass that rewrites a syntax tree and that preserves a statement-certificate.` | equivalence-preserving Lean refactoring passes over `DisjointSpans` verified by `Pantograph` + `lake build`. | `docs/roadmap.md` §2 |
| **mend** (n) | `Every mend is a pass that repairs a diagnostic and that preserves a statement-certificate.` | rule-driven Lean toolchain-upgrade repair over body-only edits preserving theorem statements and axiom sets. | `docs/roadmap.md` §2 |
