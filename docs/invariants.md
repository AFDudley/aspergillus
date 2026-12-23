# Stratum-1 Invariants (`aspergillus` v2)

Every domain invariant of `aspergillus` v2, stated formally in **ACE-OWL** over
`glossary.md` before choosing or finalizing data structures and transitions
(Stratum 1 of `docs/process.md`).

Each invariant is classified as a **`machine-clause`** (enforced at its highest
applicable rung: `Construction → Proof → Check`) or a **`domain-assumption`**
(an external boundary fact verified at runtime).

**Slice-0 scope:** Slice 0 enforces all Core, Contract, Architecture/Purity,
Logical-Pillar, Temporal, Double-Loop Testing, Doctrine/Proof-Quality,
Module-Role Allowlist, `Main.main` Reachability, Invariant-Ledger Coverage,
Contraction, and `ExprCompression` invariants end-to-end through the compiled
`aspergillus` binary and `AspergillusV2Shell.DoctrineOps` (`LoadedRepoEnv`).

---

## 1. Core Machine Invariant (`process.md` §1.2)

- **INV-CORE-01** (`machine-clause`, rung: `Construction + Proof`):
  `Every command executes a machine that a trampoline drives.`
  *(Every CLI command executes through one pure explicit `Machine` (`State`, `Event`, `Effect`, `TerminalOutcome`, `step`) driven by one thin Topology-2 shell trampoline.)*
- **INV-CORE-02** (`machine-clause`, rung: `Construction`):
  `No transition executes a side-effect.`
  *(No pure `Machine` transition performs I/O; every external observation enters as a closed `Event` produced by executing a closed `Effect`.)*
- **INV-CORE-03** (`machine-clause`, rung: `Construction + Proof`):
  `Every doctrine uses a violation-tag that classifies a violation.`
  *(One authoritative `ViolationTag` enum owns every `Doctrine` and proof-quality refusal class with zero split tag enums and kernel-proved `mem_all`, `all_nodup`, and `code_injective`.)*

## 2. Whole-Machine Precondition & Postcondition (`process.md` §1.3)

- **INV-CONTRACT-01** (`machine-clause`, rung: `Check + Proof`, precondition):
  `Every check-invocation parses a cli-argument and rejects an unknown-flag.`
  *(Every `check` invocation parses its CLI arguments once into a closed `CliInvocation` before executing any effect, refusing unknown flags or malformed invocations with exit code `2`.)*
- **INV-CONTRACT-02** (`machine-clause`, rung: `Construction + Proof`, postcondition):
  `Every transition produces an admissible state or produces a terminal-outcome.`
  *(Every `Machine.step` transitions any admissible state to either a strictly closer-to-terminal state with a closed `Effect`, or a closed `TerminalOutcome`: `.help`, `.checkClean`, `.checkViolations`, `.parseError`, `.refused`.)*
- **INV-CONTRACT-03** (`machine-clause`, rung: `Check`, postcondition):
  `Every refusal-output emits a violation-tag.`
  *(Every `aspergillus --json check <repo>` refusal emits valid JSON with `"ok": false` and exact deduplicated `"violationTags"` drawn strictly from `ViolationTag.code`.)*

## 3. Architecture, FCIS Purity, External Boundary, and Zero Fuel

- **INV-ARCH-01** (`machine-clause`, rung: `Construction`):
  `No pure-core imports a shell.`
  *(No pure core (`AspergillusV2`) imports a shell (`AspergillusV2Shell`) or `Lean.Json`.)*
- **INV-ARCH-02** (`machine-clause`, rung: `Construction`):
  `No pure-core executes a side-effect.`
  *(No pure core executes `IO`, `EIO`, `BaseIO`, `EST`, `Init.Util.*`, `Init.System.*`, `unsafe`, or local `@[extern]`/`@[implemented_by]`/`@[csimp]`; a `@[csimp]` theorem swaps the executed definition for another, so it is refused in every pure module and on any definition a pure declaration reaches.)*
- **INV-ARCH-03** (`machine-clause`, rung: `Construction`):
  `No domain-declaration carries a raw-primitive.`
  *(No domain `structure` or `inductive` field, value parameter or index outside `*.Types.Values.*` carries a raw primitive (`String`, `Nat`, `Bool`, `Option`, `ByteArray`, `FloatArray`, `String.Pos.Raw`, fixed-width integers); every value wrapper in `*.Types.Values.*` uses `private mk ::` and gives every carrier field a non-trivial `Prop` invariant mentioning it.)*
- **INV-ARCH-04** (`machine-clause`, rung: `Construction`):
  `Every external-invocation uses a tool-boundary and carries an exit-policy.`
  *(Every external tool invocation (`IO.Process.*`, `Lean.findSysroot`) is confined strictly to `AspergillusV2Shell.ExternalTool` over the closed `ExternalTool` sum with an explicit `ExitPolicy`, transitively across `Lake.*`/`Lean.*`, and shell/exe modules declare no local `@[extern]`/`@[implemented_by]`.)*
- **INV-ARCH-05** (`machine-clause`, rung: `Construction`):
  `No production-declaration uses an escape-hatch.`
  *(Zero `partial`, zero `sorry`, zero `unsafe` outside 0-argument `Lean.enableInitializersExecution` wrappers in `*.ExternalTool`, zero `!`, `getD`/`headD`/`getLastD`/`getDM`, `panic*`/`outOfBounds`, `pathExists`, and zero local `@[csimp]` in production shell/exe modules.)*
- **INV-ARCH-06** (`machine-clause`, rung: `Construction + Proof`):
  `No pure-checker uses a fuel-constant.`
  *(Zero arbitrary hardcoded fuel constants such as `exprFuel := 256` in pure checkers or traversals; every recursion terminates structurally on AST/`Expr`/`List` structure or by well-founded measure `termination_by`.)*
- **INV-ARCH-07** (`machine-clause`, rung: `Construction + Proof`):
  `Every help-text derives a token-table.`
  *(`aspergillus --help` text and CLI parsing share one derived closed token table `allSubcommands`/`allGlobalFlags` with kernel completeness proofs; unknown leading tokens are proved rejected.)*
- **INV-ARCH-08** (`machine-clause`, rung: `Check`):
  `Every build-graph rejects a weak-option and rejects a stale-artifact.`
  *(Build-graph verification rejects `lakefile.lean`, weak compiler options including `-Dweak.*` overrides of `autoImplicit`/`relaxedAutoImplicit`/`warningAsError`, missing `lean-toolchain`, stale `.olean` artifacts via `lake --no-build --rehash build`, and `.setup.json` option mismatches fail-closed.)*
- **INV-ARCH-09** (`machine-clause`, rung: `Proof + Check`):
  `Every kernel-replay verifies an olean and derives a build-directory.`
  *(Every declaration stored in the `.olean` of a checked module is replayed through `Lean.Kernel.Environment.replay` against a clean base environment of its external imports, refusing `debug.skipKernelTC` artifacts fail-closed; `buildDir` is derived from Lake's decoded config and ambient `LEAN_PATH` is scrubbed.)*

## 4. Four Logical System Pillars (`process.md` §3.1)

- **INV-LOGIC-01** (`machine-clause`, rung: `Proof`, Soundness):
  `No kernel-proof uses an admitted-axiom.`
  *(Every kernel proof depends solely on `propext`, `Classical.choice`, and `Quot.sound`: zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms.)*
- **INV-LOGIC-02** (`machine-clause`, rung: `Construction`, Completeness):
  `Every closed-match is total and is exhaustive.`
  *(Every `Machine.step`, CLI parser, `ViolationTag.code`, and `counterexample` match is total and exhaustive under `warningAsError = true` with zero `_ =>` catch-alls over closed sums.)*
- **INV-LOGIC-03** (`machine-clause`, rung: `Proof`, Conservation):
  `Every doctrine-filter conserves a violation.`
  *(`TestDoctrine.checkTestDoctrine` conserves all per-module findings across module lists, and `ModuleRoleAllowlist.filterSubsumedRoleFindings` / `ReachabilityAndLedger.filterSubsumedReachabilityFindings` never drop a refusal.)*
- **INV-LOGIC-04** (`machine-clause`, rung: `Construction + Check`, Substance):
  `Every violation-tag has a mutation-patch that triggers a refusal.`
  *(Every `ViolationTag` has a real compiling counterexample verified against the real compiled `aspergillus` binary with exact-tag refusal, confirmed live by mechanical sabotage.)*
- **INV-DEDUPE-01** (`machine-clause`, rung: `Construction + Proof + Check`, Exact Deduplication & Channel Partition):
  `Every dedupe-pass partitions a dedupe-channel and checks a duplicate-declaration.`
  *(`AspergillusV2.Dedupe` partitions declarations into closed disjoint `DedupeChannel`s, lowers declarations into DAG-memoized `DedupeIR`, isolates elaborated proof bloat under `proofBloatHotspots`, and enforces blocking `duplicateDefinition` and all-scope Di Cosmo `duplicateTheoremStatement` checks deterministically with exact finding-count conservation.)*
- **INV-DEDUPE-02** (`machine-clause`, rung: `Construction + Proof + Check`, Near-Miss Higher-Order Pattern Anti-Unification):
  `Every anti-unifier retains an mdl-cluster that has a net-savings.`
  *(`AspergillusV2.Dedupe.AntiUnify` buckets `parametric` `DedupeIR` targets in O(N) time with exact multiset Jaccard >= 1/3 retrieval, runs linear-time higher-order pattern anti-unification terminating well-foundedly on `lIdx + rIdx`, and retains only proof-carrying `MdlCluster`s with >= 2 instances, hole arity <= 5, positive `sharedNodes`, `2 * sharedNodes >= maxMemberNodes`, and strictly positive Stitch MDL `netSavings`.)*
- **INV-DEDUPE-03** (`machine-clause`, rung: `Construction + Proof`, Formal Concept Analysis):
  `Every fca-pass computes a formal-concept that preserves a galois-adjunction.`
  *(`AspergillusV2.Fca` computes formal concepts over proof-carrying 64-bit `PackedBitSet` contexts via fuel-free Ganter `NextClosure` and sparse meet-closure, proving the Galois connection adjunction, closure idempotence, permutation-invariant `cover` determinism, and antichain intent coverage.)*
- **INV-DEDUPE-04** (`machine-clause`, rung: `Construction + Proof + Check`, Bounded Stitch MDL Search with Virtual Corpus Masking):
  `Every stitch-pass masks a corpus-site and extracts a stitch-abstraction.`
  *(`AspergillusV2.Dedupe.Stitch` runs bounded top-down branch-and-bound MDL abstraction search over Channel A `parametric` `DedupeIR` DAGs with proof-carrying `PackedBitSet` virtual corpus masking between extraction rounds, enforcing >= 2 disjoint occurrence sites, positive `sharedNodes`, positive `netSavings`, bounded hole arity <= 5, monotone mask growth, and zero overlapping double-counting.)*
- **INV-DEDUPE-05** (`machine-clause`, rung: `Construction + Proof + Check`, Type-2 CST Clone Hashing):
  `Every clone-pass hashes a cst-node and detects a cst-clone.`
  *(`AspergillusV2.Dedupe.CstClones` computes trivia-stripped rolling Merkle-subtree Type-2 clone hashes over parsed `Lean.Syntax` `by ...` tactic blocks and fixture-builder commands with first-occurrence local binder canonicalization and exact canonical verification.)*
- **INV-CERT-01** (`machine-clause`, rung: `Construction + Proof + Check`, Transitive Certificate Preservation):
  `Every statement-certificate verifies a dependency-closure and verifies a bridge-witness.`
  *(`AspergillusV2.Certificate` computes the transitive constant-dependency closure of every protected theorem's elaborated `type`, verifies alpha-identical closure constants and non-weakened standard axioms, and accepts reshaped protected theorems strictly with a `Lean.Kernel.Environment.replay`-verified `BridgeWitness`.)*

## 5. Four Temporal & Operational Properties (`process.md` §3.2)

- **INV-TEMP-01** (`machine-clause`, rung: `Proof`, Safety):
  `Every transition preserves an invariant.`
  *(`Machine.step` preserves admissibility on every transition and never emits `.checkClean` when any violation exists.)*
- **INV-TEMP-02** (`machine-clause`, rung: `Proof`, Termination):
  `Every transition decreases a state-rank.`
  *(Every `Machine.step` strictly decreases a well-founded `State.rank : State → Nat` measure toward `.done`, guaranteeing finite termination with zero spin.)*
- **INV-TEMP-03** (`machine-clause`, rung: `Proof`, Liveness):
  `Every state that a machine contains is reachable.`
  *(Every `Machine.State` is reachable from the initial state via `runEvents`, and every non-terminal state transitions cleanly on every `Event`.)*
- **INV-TEMP-04** (`machine-clause`, rung: `Proof`, Controllability):
  `Every refusal-event produces a refusal.`
  *(Every shell refusal event drives any non-terminal state cleanly to `.done (.refused r)` without panicking or leaking partial state.)*
- **INV-TEMP-05** (`machine-clause`, rung: `Proof`, Contraction & ChangeSet Monotonicity):
  `Every contraction is terminating and shrinks a cst-node.`
  *(`Contraction.runContraction` terminates by well-founded rank with zero fuel, never increases `sourceBytes`, and preserves the oracle predicate; `SyntaxPatch.DisjointPatches` preserves exact byte-length accounting and `SyntaxPatch.ChangeSet` enforces strict lexicographic monotonicity.)*
- **INV-TEMP-06** (`machine-clause`, rung: `Construction + Proof + Check`, Local Mechanical Cleanups & Combinator Hoisting):
  `Every local-temper emits a disjoint-spans and preserves a statement-certificate.`
  *(`AspergillusV2.Temper.Local` preserves `Certificate` protected roots across reexport deletion, emits strictly disjoint `DisjointPatches`, never emits `Eq.ndrec`/`Eq.rec`/beta-redex rebinding adapters during `aliasHypothesis` elimination, and lowers `rawScalarIfChain` ladders to `match`; `AspergillusV2.Temper.Hoist` selects pairwise non-overlapping Channel A clusters, derives collision-free longest-shared-stem identifiers, and accepts hoists strictly when both DAG and CST nodes decrease.)*
- **INV-TEMP-07** (`machine-clause`, rung: `Proof`, Temper Fixpoint Termination & Proof-Shrink Soundness):
  `Every temper-loop is terminating and evaluates a shrink-gate.`
  *(The combined `Contraction → Local → Hoist → Bundle → ShrinkProof` outer loop carries a kernel well-founded lexicographic termination proof `temperFixpoint_terminates` over `(openFindingsAndClusters, totalCstNodes, totalSourceBytes)`, and `Temper.ShrinkProof.evaluateShrinkGate` accepts candidate proof replacements strictly on standard axioms, CST shrink, non-increasing proof-DAG nodes, and heartbeats within `1.10x` of baseline.)*

## 6. Formal Double Loop: Inner-Loop & Outer-Loop E2E Invariants (`process.md` §8.0, §8.4, §8.8)

- **INV-TEST-01** (`machine-clause`, rung: `Construction + Check`, Inner Loop 1):
  `No pure-core has a unit-test.`
  *(Zero example-based unit test scripts over pure core functions; pure-core guarantees live in Stratum-2 types and Stratum-3 kernel proofs.)*
- **INV-TEST-02** (`machine-clause`, rung: `Construction + Check`, Inner Loop 2):
  `No test-suite contains a mock.`
  *(Zero mocks, stubs, fakes, or test doubles anywhere in production code or `Tests/`.)*
- **INV-TEST-03** (`machine-clause`, rung: `Check`, Outer Loop E2E):
  `Every e2e-test invokes a compiled executable and traverses a tour.`
  *(Every E2E test in `Tests/Main.lean` invokes the real compiled `.lake/build/bin/aspergillus` binary in isolated temporary repositories, walks the computed `Machine` transition tour, verifies every `ViolationTag` counterexample with exact deduplicated `"violationTags"`, and verifies every shell-edge refusal.)*
- **INV-TEST-04** (`machine-clause`, rung: `Check`, Adversarial Duals):
  `Every sabotage-check disables an enforcer and observes a failure.`
  *(Slice 0 closes with mechanical sabotage verification plus fresh independent adversarial red-teaming producing zero executable bypasses against the real compiled binary.)*

## 7. Proof Quality (`docs/phase-1-plan.md`)

- **INV-PROOF-ALIAS-01** (`machine-clause`, rung: `Check`):
  `No pure-declaration carries an alias-binder.`
  *(No non-auxiliary theorem or definition in pure modules carries a signature alias binder `(v : T)` paired with `(hv : v = rhs)` or `(hv : rhs = v)` where `v` does not occur free in `rhs`, nor a proof-body rebinding adapter.)*

## 8. Domain Assumptions (`D` — External Boundaries)

- **DA-GIT-01** (`domain-assumption`, boundary: `Git`):
  `Git enumerates a tracked-file.`
  *(`git ls-files` accurately enumerates tracked and non-ignored `.lean` files in a repository when `GIT_*` redirection vars are scrubbed.)*
- **DA-LAKE-01** (`domain-assumption`, boundary: `Lake`):
  `Lake decodes a build-graph and verifies an olean.`
  *(`Lake.Toml.loadToml` and `Lake.*Config.decodeToml` faithfully decode `lakefile.toml`, and `lake --no-build --rehash build` faithfully verifies `.olean` content-hash freshness.)*
- **DA-LEAN-01** (`domain-assumption`, boundary: `Lean`):
  `Lean verifies a kernel-proof and loads an olean.`
  *(`Lean.importModules` loads elaborated `Lean.Environment` constants matching compiled `.olean` artifacts, and Lean's kernel soundly verifies all Stratum-3 proofs.)*
