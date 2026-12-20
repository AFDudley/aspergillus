# Stratum-1 Invariants (`aspergillus` v2)

Every domain invariant of `aspergillus` v2, stated formally over `glossary.md`
before choosing or finalizing data structures and transitions (Stratum 1 of
`docs/process.md`).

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
  Every CLI command executes through one pure explicit `Machine` (`State`, `Event`, `Effect`, `TerminalOutcome`, `step`) driven by one thin Topology-2 shell trampoline.
- **INV-CORE-02** (`machine-clause`, rung: `Construction`):
  No pure `Machine` transition performs I/O; every external observation enters as a closed `Event` produced by executing a closed `Effect`.
- **INV-CORE-03** (`machine-clause`, rung: `Construction + Proof`):
  One authoritative `ViolationTag` enum owns every `Doctrine` and proof-quality refusal class (zero split tag enums), with kernel-proved `mem_all`, `all_nodup`, and `code_injective`.

## 2. Whole-Machine Precondition & Postcondition (`process.md` §1.3)

- **INV-CONTRACT-01** (`machine-clause`, rung: `Check + Proof`, precondition):
  Every `check` invocation parses its CLI arguments once into a closed `CliInvocation` before executing any effect, refusing unknown flags or malformed invocations with exit code `2`.
- **INV-CONTRACT-02** (`machine-clause`, rung: `Construction + Proof`, postcondition):
  Every `Machine.step` transitions any admissible state to either a strictly closer-to-terminal state with a closed `Effect`, or a closed `TerminalOutcome` (`.help`, `.checkClean`, `.checkViolations`, `.parseError`, `.refused`).
- **INV-CONTRACT-03** (`machine-clause`, rung: `Check`, postcondition):
  Every `aspergillus --json check <repo>` refusal emits valid JSON with `"ok": false` and exact deduplicated `"violationTags"` drawn strictly from `ViolationTag.code`.

## 3. Architecture, FCIS Purity, External Boundary, and Zero Fuel

- **INV-ARCH-01** (`machine-clause`, rung: `Construction`):
  No pure core (`AspergillusV2`) imports a shell (`AspergillusV2Shell`) or `Lean.Json`.
- **INV-ARCH-02** (`machine-clause`, rung: `Construction`):
  No pure core executes a side-effect (`IO`, `EIO`, `BaseIO`, `EST`, `Init.Util.*`, `Init.System.*`, `unsafe`, local `@[extern]`/`@[implemented_by]`/`@[csimp]`); a `@[csimp]` theorem swaps the executed definition for another, so it is refused in every pure module and on any definition a pure declaration reaches.
- **INV-ARCH-03** (`machine-clause`, rung: `Construction`):
  No domain `structure` or `inductive` field, value parameter or index outside `*.Types.Values.*` carries a raw primitive (`String`, `Nat`, `Bool`, `Option`, `ByteArray`, `FloatArray`, `String.Pos.Raw`, fixed-width integers); every value wrapper in `*.Types.Values.*` uses `private mk ::` and gives every carrier field a non-trivial `Prop` invariant that mentions it (`True`, `a = a`, `a ≤ a`, `a < a + 1`, `P ∧ True`, `P ∨ ¬P`, and helper defs unfolding to them, are trivial).
- **INV-ARCH-04** (`machine-clause`, rung: `Construction`):
  Every external tool invocation (`IO.Process.*`, `Lean.findSysroot`) is confined strictly to `AspergillusV2Shell.ExternalTool` over the closed `ExternalTool` sum with an explicit `ExitPolicy`; the confinement is transitive (a shell/exe declaration reaching a spawn primitive through `Lake.*`/`Lean.*` is refused) and shell/exe modules declare no local `@[extern]`/`@[implemented_by]`.
- **INV-ARCH-05** (`machine-clause`, rung: `Construction`):
  Zero `partial`, zero `sorry`, zero `unsafe` (except 0-argument `Lean.enableInitializersExecution` wrappers confined to `authorizedToolModules` `*.ExternalTool` with zero other unsafe, `partial_fixpoint`, or local `@[extern]`/`@[implemented_by]` constants), zero escape hatches in any production library or executable: any constant whose last name component contains `!`, `getD`/`headD`/`getLastD`/`getDM`, `panic*`/`outOfBounds`, `pathExists`; production shell/exe modules declare no local `@[csimp]` (like `@[extern]`/`@[implemented_by]`, it lets executed code diverge from verified code).
- **INV-ARCH-06** (`machine-clause`, rung: `Construction + Proof`):
  Zero arbitrary hardcoded fuel constants (e.g., `exprFuel := 256`) in pure checkers or traversals; every recursion terminates structurally on AST/`Expr`/`List` structure or by well-founded measure (`termination_by`).
- **INV-ARCH-07** (`machine-clause`, rung: `Construction + Proof`):
  `aspergillus --help` text and CLI parsing share one derived closed token table (`allSubcommands`, `allGlobalFlags` with kernel completeness proofs); unknown leading tokens are proved rejected.
- **INV-ARCH-08** (`machine-clause`, rung: `Check`):
  Build-graph verification rejects `lakefile.lean`, weak compiler options (including `-Dweak.…` overrides of `autoImplicit`, `relaxedAutoImplicit`, `warningAsError`), missing `lean-toolchain`, stale `.olean` artifacts (via `lake --no-build --rehash build`), and `.setup.json` option mismatches fail-closed.
- **INV-ARCH-09** (`machine-clause`, rung: `Proof + Check`):
  Every declaration stored in the `.olean` of a checked module is replayed through `Lean.Kernel.Environment.replay` against a clean base environment holding only that module set's external imports, so an artifact built with `debug.skipKernelTC` (an ill-typed declaration admitted by `addDecl` without kernel checking) is refused fail-closed (`kernel-replay:`); the build directory is derived from Lake's decoded `buildDir` (never a hardcoded `.lake/build`), and the ambient `LEAN_PATH` is scrubbed from every `lake` invocation and never consulted when the `.olean` search path is set.

## 4. Four Logical System Pillars (`process.md` §3.1)

- **INV-LOGIC-01** (`machine-clause`, rung: `Proof`, Soundness):
  Every kernel proof depends solely on `propext`, `Classical.choice`, and `Quot.sound` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
- **INV-LOGIC-02** (`machine-clause`, rung: `Construction`, Completeness):
  Every `Machine.step`, CLI parser, `ViolationTag.code`, and `counterexample : ViolationTag → NonEmpty MutationPatch` match is total and exhaustive under `warningAsError = true` (zero `_ =>` catch-alls over closed sums).
- **INV-LOGIC-03** (`machine-clause`, rung: `Proof`, Conservation):
  `TestDoctrine.checkTestDoctrine` conserves all per-module findings without loss across module lists (`length_checkTestDoctrine_cons`), and `ModuleRoleAllowlist.filterSubsumedRoleFindings` / `ReachabilityAndLedger.filterSubsumedReachabilityFindings` never drop a refusal.
- **INV-LOGIC-04** (`machine-clause`, rung: `Construction + Check`, Substance):
  Every `ViolationTag` has a real compiling counterexample verified against the real compiled `aspergillus` binary (exact-tag refusal), confirmed live by mechanical sabotage (stubbing violations flips every tag red).
- **INV-DEDUPE-01** (`machine-clause`, rung: `Construction + Proof + Check`, Exact Deduplication & Channel Partition):
  `AspergillusV2.Dedupe` partitions declarations into closed disjoint `DedupeChannel`s, lowers declarations into DAG-memoized `DedupeIR` with μ-self-recursion, local matcher inlining, and `BinderInfo`/`Prop`-argument erasure, isolates elaborated proof bloat under `proofBloatHotspots`, and enforces blocking `duplicateDefinition` and all-scope Di Cosmo `duplicateTheoremStatement` checks deterministically with exact finding-count conservation.
- **INV-DEDUPE-02** (`machine-clause`, rung: `Construction + Proof + Check`, Near-Miss Higher-Order Pattern Anti-Unification):
  `AspergillusV2.Dedupe.AntiUnify` buckets `parametric` `DedupeIR` targets in O(N) time by `(targetKind, hasSelfRec, topMatchedInductive?, depth-3 Merkle hash bag)` with exact multiset Jaccard ≥ 1/3 retrieval, runs linear-time higher-order pattern anti-unification terminating well-foundedly on `lIdx + rIdx` (zero fuel), and retains only proof-carrying `MdlCluster`s with at least two instances, hole arity at most `5`, positive `sharedNodes`, `2 * sharedNodes ≥ maxMemberNodes`, and strictly positive Stitch MDL `netSavings`.
- **INV-DEDUPE-03** (`machine-clause`, rung: `Construction + Proof`, Formal Concept Analysis):
  `AspergillusV2.Fca` computes formal concepts over proof-carrying 64-bit `PackedBitSet` contexts (`AspergillusV2.Types.Values.BitSet`) via fuel-free Ganter `NextClosure` and sparse meet-closure, proving the Galois connection adjunction (`A ⊆ B′ ↔ B ⊆ A′`), closure idempotence, permutation-invariant `cover` determinism, and antichain intent coverage.
- **INV-DEDUPE-04** (`machine-clause`, rung: `Construction + Proof + Check`, Bounded Stitch MDL Search with Virtual Corpus Masking):
  `AspergillusV2.Dedupe.Stitch` runs bounded top-down branch-and-bound MDL abstraction search over Channel A `parametric` `DedupeIR` DAGs with proof-carrying `PackedBitSet` virtual corpus masking between extraction rounds, enforcing `≥ 2` disjoint occurrence sites, positive `sharedNodes`, positive `netSavings`, bounded hole arity (`≤ 5`), monotone mask growth, and zero overlapping double-counting across rounds.
- **INV-DEDUPE-05** (`machine-clause`, rung: `Construction + Proof + Check`, Type-2 CST Clone Hashing):
  `AspergillusV2.Dedupe.CstClones` computes trivia-stripped rolling Merkle-subtree Type-2 clone hashes over parsed `Lean.Syntax` `by ...` tactic blocks and fixture-builder commands with first-occurrence local binder canonicalization and exact canonical verification, enforcing disjoint `tacticBlock`/`fixtureBuilder` channels, `≥ 2` sites per group, and strictly positive CST node and savings metrics.
- **INV-CERT-01** (`machine-clause`, rung: `Construction + Proof + Check`, Transitive Certificate Preservation):
  `AspergillusV2.Certificate` computes the transitive constant-dependency closure of every protected theorem's elaborated `type`, verifies α-identical closure constants and non-weakened standard axioms (blocking indirect helper-definition weakening, direct statement weakening, and axiom escalation), and accepts reshaped protected theorems strictly with a `Lean.Kernel.Environment.replay`-verified `BridgeWitness`.

## 5. Four Temporal & Operational Properties (`process.md` §3.2)

- **INV-TEMP-01** (`machine-clause`, rung: `Proof`, Safety):
  `Machine.step` preserves admissibility on every transition and never emits `.checkClean` when any violation exists.
- **INV-TEMP-02** (`machine-clause`, rung: `Proof`, Termination):
  Every `Machine.step` strictly decreases a well-founded `State.rank : State → Nat` measure toward `.done`, guaranteeing finite termination with zero spin.
- **INV-TEMP-03** (`machine-clause`, rung: `Proof`, Liveness):
  Every `Machine.State` is reachable from the initial state via `runEvents`, and every non-terminal state transitions cleanly on every `Event`.
- **INV-TEMP-04** (`machine-clause`, rung: `Proof`, Controllability):
  Every shell refusal event drives any non-terminal state cleanly to `.done (.refused r)` without panicking or leaking partial state.
- **INV-TEMP-05** (`machine-clause`, rung: `Proof`, Contraction & ChangeSet Monotonicity):
  `Contraction.runContraction` terminates by well-founded rank (`contraction_terminates`, zero fuel), never increases `sourceBytes`, and preserves the oracle predicate; `SyntaxPatch.DisjointPatches` preserves exact byte-length accounting and untouched prefixes, and `SyntaxPatch.ChangeSet` enforces strict lexicographic monotonicity (`ChangeSet.rank_decreases`).
- **INV-TEMP-06** (`machine-clause`, rung: `Construction + Proof + Check`, Local Mechanical Cleanups & Combinator Hoisting):
  `AspergillusV2.Temper.Local` preserves `Certificate` protected roots across reexport deletion, emits strictly disjoint `DisjointPatches`, never emits `Eq.ndrec`/`Eq.rec`/beta-redex rebinding adapters during `aliasHypothesis` elimination (failing closed on `v`-indexed inductions), and lowers `rawScalarIfChain` ladders to `match`; `AspergillusV2.Temper.Hoist` selects pairwise non-overlapping Channel A clusters, derives collision-free longest-shared-stem identifiers with zero `_1`/`_2` numeric suffixes, and accepts hoists strictly when both `DedupeIR` DAG nodes and CST nodes decrease.
- **INV-TEMP-07** (`machine-clause`, rung: `Proof`, Temper Fixpoint Termination & Proof-Shrink Soundness):
  The combined `Contraction → Local → Hoist → Bundle → ShrinkProof` outer loop carries a kernel well-founded lexicographic termination proof (`temperFixpoint_terminates`, zero fuel) over `(openFindingsAndClusters, totalCstNodes, totalSourceBytes)`, and `Temper.ShrinkProof.evaluateShrinkGate` accepts candidate proof replacements strictly when axioms are standard-only, CST nodes strictly decrease, `DedupeIR` proof-DAG nodes do not increase, and deterministic heartbeats stay within `1.10x` of baseline.

## 6. Formal Double Loop: Inner-Loop & Outer-Loop E2E Invariants (`process.md` §8.0, §8.4, §8.8)

- **INV-TEST-01** (`machine-clause`, rung: `Construction + Check`, Inner Loop 1):
  Zero example-based unit test scripts over pure core functions; pure-core guarantees live in Stratum-2 types and Stratum-3 kernel proofs.
- **INV-TEST-02** (`machine-clause`, rung: `Construction + Check`, Inner Loop 2):
  Zero mocks, stubs, fakes, or test doubles anywhere in production code or `Tests/`.
- **INV-TEST-03** (`machine-clause`, rung: `Check`, Outer Loop E2E):
  Every E2E test in `Tests/Main.lean` invokes the real compiled `.lake/build/bin/aspergillus` binary in isolated temporary repositories, walks the computed `Machine` transition tour, verifies every `ViolationTag` counterexample with exact deduplicated `"violationTags"`, and verifies every shell-edge refusal.
- **INV-TEST-04** (`machine-clause`, rung: `Check`, Adversarial Duals):
  Slice 0 closes with mechanical sabotage verification plus fresh independent adversarial red-teaming (Safety Red Team + Size Red Team) producing zero executable bypasses against the real compiled binary.

## 7. Proof Quality (`docs/phase-1-plan.md`)

- **INV-PROOF-ALIAS-01** (`machine-clause`, rung: `Check`):
  No non-auxiliary theorem or definition in pure modules carries a signature alias binder `(v : T)` paired with `(hv : v = rhs)` or `(hv : rhs = v)` where `v` does not occur free in `rhs`, nor a proof-body rebinding adapter (`((fun v hv ... => body) rhs rfl)` or `Eq.ndrec`/`Eq.rec` applied directly to `Eq.refl`/`rfl`).

## 8. Domain Assumptions (`D` — External Boundaries)

- **DA-GIT-01** (`domain-assumption`, boundary: `Git`):
  `git ls-files` accurately enumerates tracked and non-ignored `.lean` files in a repository when `GIT_*` redirection vars are scrubbed.
- **DA-LAKE-01** (`domain-assumption`, boundary: `Lake`):
  `Lake.Toml.loadToml` and `Lake.*Config.decodeToml` faithfully decode `lakefile.toml`, and `lake --no-build --rehash build` faithfully verifies `.olean` content-hash freshness.
- **DA-LEAN-01** (`domain-assumption`, boundary: `Lean`):
  `Lean.importModules` loads elaborated `Lean.Environment` constants matching compiled `.olean` artifacts, and Lean's kernel soundly verifies all Stratum-3 proofs.
