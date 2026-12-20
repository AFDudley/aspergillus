# Aspergillus Roadmap: Unifying `aspergillus`, `lean-temper`, `lean-mend`, and `AspergillusV2`

## 1. Current State

Four repositories currently split static verification, brownfield onboarding, deduplication, refactoring, and toolchain repair:

| Codebase | Location & Toolchain | What Exists Today | What Is Missing |
|---|---|---|---|
| **`AspergillusV2`** | This branch (`v2`, standalone Lake package, Lean `v4.35.0`, zero external dependencies) | Topology-2 FCIS verifier & library (`096009f`, pinned by `exophial5`): single-pass `LoadedRepoEnv` with `Lean.Kernel.Environment.replay` (`loadExts := false`), 36 closed `ViolationTag`s across 8 doctrine passes (`TypeDoctrine`, `ModuleRoleAllowlist`, `ReachabilityAndLedger`, `ProofQuality`, `MetaDoctrine`, `SurfaceDoctrine`, `SourceDoctrine`, `TestDoctrine`), 28 `.olean`-bound `docs/invariants.md` clauses, 291+ real-binary E2E checks, monotonic CST `Contraction`, and initial `ExprCompression` (`DedupeIR` Slice 1 in flight on `worker/v2-dedupe-slice1`). | Full 5-engine `Dedupe` + bitset `Fca`, deterministic `Temper` canonicalization passes, kernel-replayed transitive `Certificate`, `aspergillus mend` toolchain-upgrade CLI, and shell-confined `TreeSitterFfi` multi-language brownfield support (`Python`, `Rust`, `TypeScript`, `Racket`, `C++` + `TestLifting`). |
| **`aspergillus` (v1)** | `integrated` branch (`python/`, `typescript/`, `rust/`, `racket/`, `cpp/`) | Multi-language brownfield rule packs (`ASP201–502`) over Fixit/LibCST, ESLint, Clippy/`ast-grep`, Typed Racket, and `clang-tidy`. | Five separate per-language AST/CST engines and runtimes with zero shared `ByteSpan` CST, `TestLifting`, or `SubsumptionCert` substrate. |
| **`lean-temper`** | Sibling repo (`lean-temper`, Lean `v4.35.0`) | `alias` prototype (`LeanTemper/Alias.lean`) + bitset Ganter `NextClosure` Formal Concept Analysis branch (`concepts/fca`). | Uses `lakefile.lean`, deprecated `leanprover-community/repl`, byte-offset string patching, and brittle per-tactic surface text rewriting (fixed 1/36 by substitution and 5/26 with adapter bloat on brownfield `armada-lean`). Lacks `InfoTree`/solver-driven proof shrinking, `Dedupe` combinator hoisting, and `Pantograph`/in-process verification. |
| **`lean-mend`** | Sibling repo (`lean-mend`, Lean `v4.35.0`) | Pure FCIS deterministic toolchain-bump repair machine (`LeanMend/Core`, `LeanMend/Shell`, `LeanMend/Spec`) preserving theorem statements and axiom sets across Lean upgrades. | Isolated in a separate repo; shares zero CST/edit/certificate code with `AspergillusV2`. |

---

## 2. Target Architecture: One Deterministic Core (`AspergillusV2`)

Consolidate all four capabilities—across **both greenfield and brownfield** Lean and multi-language repositories—into **one deterministic Lean 4.35.0 core (`AspergillusV2`)** driven by one thin shell (`AspergillusV2Shell`), with **zero LLM calls anywhere in the tool**:

```text
                ┌──────────────────────────────────────────────────────────┐
                │             AspergillusV2 (Pure Lean 4.35.0)             │
                │  Zero IO · Zero Lean.Json · Zero @[extern] · Zero LLM    │
                ├──────────────────────────────────────────────────────────┤
                │ Shared Substrate: KernelEnv · DedupeIR · ByteSpan CST    │
                │ DisjointSpans Edit · ViolationTag · Transitive Certs     │
                ├──────────┬──────────┬──────────┬──────────┬──────────────┤
                │ Doctrine │ Dedupe + │  Temper  │   Mend   │ Contraction  │
                │ (Verify) │   Fca    │(Clean Up)│(Upgrade) │ + TestLifting│
                └────┬─────┴────┬─────┴────┬─────┴────┬─────┴──────┬───────┘
                     └──────────┴──────────┴────┬─────┴────────────┘
                                                ▼
                ┌──────────────────────────────────────────────────────────┐
                │ AspergillusV2Shell (Topology-2 Chart.Region Trampoline)  │
                │ DoctrineOps (Lake TOML · rehash · Kernel.replay) ·       │
                │ Closed ExternalTool (lake · pantograph · git) ·          │
                │ TreeSitterFfi (@[extern] libtree-sitter C FFI at edge)   │
                └──────────────────────────────────────────────────────────┘
```

### The Five Deterministic Capabilities

1. **`Doctrine` (Prescriptive Verification — Lean `.olean` + Multi-Language Brownfield CST)**
   - **Lean 4:** Inspects freshness-verified, kernel-replayed `Lean.Environment` + `Lean.Parser` syntax directly (zero regexes, zero name-suffix skip lists), enforcing pure-core isolation, closed domain types, build-graph roles, `ModuleRoleAllowlist`, positive FCIS `Chart.Region` dispatch, transitive `Main.main` reachability, `.olean` `Enforces:` ledgers, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), `ProofQuality` (including `aliasHypothesis`), `MetaDoctrine`, `SurfaceDoctrine`, `SourceDoctrine`, `TestDoctrine`, and exact `Dedupe` clone gates.
   - **Multi-language brownfield (Phase 3):** Runs declarative `.scm` queries over pure `ByteSpan` CSTs lowered at the shell edge by `AspergillusV2Shell.TreeSitterFfi` for `Python`, `Rust`, `TypeScript`, `Racket`, and `C++`.

2. **`Dedupe` & `Fca` (Clone, Combinator, and Concept Extraction — Lean `Expr` + Multi-Language CST)**
   - **Lean 4 (`DedupeIR`):** Lowers declarations once into a DAG-memoized, 4-channel `DedupeIR` (`compDef | theoremSpec | proofBloat | typeLattice`) with $\mu$-self-recursion canonicalization, local matcher recovery, and `BinderInfo` instance/`Prop` erasure; runs $O(N)$ exact $\alpha$/$\mu$ and Di Cosmo type-isomorphism blocking gates (`Engine 1`), DECKARD/MinHash retrieval + linear-time higher-order pattern anti-unification (`Engine 2`, Baumgartner et al. 2017), Stitch top-down MDL combinator search (`Engine 3`, Bowers et al. 2023), 64-bit bitset Ganter `NextClosure` Formal Concept Analysis over both `structure` fields and theorem premises (`Engine 4`), and polymorphic theorem subsumption (`Engine 5`).
   - **Multi-language CST (`Engine 5`):** Runs language-agnostic Type-2/Type-3 subtree and window clone detection (`ASP501–502`) over the shared `ByteSpan` CST across Lean tactic/fixture blocks and any registered Tree-sitter language.

3. **`Temper` (Deterministic Slop Canonicalization — Lean `.olean`/`InfoTree` + Multi-Language CST Rewrites)**
   - **Purpose:** Mechanically rewrite working slop (whether freshly generated or brownfield) into short, idiomatic, human-readable code—with **zero LLM calls, zero novel theorem invention, and zero fallbacks**.
   - **Lean 4 passes (replacing `lean-temper`):** Because every theorem in `Temper`'s input already compiles, no new mathematical fact ever needs to be discovered. Instead of `lean-temper`'s brittle rule-by-rule surface tactic text editing over `lean-repl`, `AspergillusV2.Temper` combines:
     - Local structural cleanups (`v = e` alias inlining, unused hypothesis removal, 1-line re-export wrapper deletion, raw-scalar `if`-chain to closed `match`);
     - Computational helper extraction from `Dedupe` anti-unification LGGs and Stitch MDL clusters (HaRe / Wrangler style);
     - `Fca` premise and field bundling into `structure`s with generated `@[simp]` projections/coercions and deterministic naming (reusing matching existing types or `glossary.md` terms first, otherwise deriving compound names mechanically from predicate and carrier identifiers—never machine-numbered `Foo_1`);
     - `InfoTree`-sliced proof shrinking: keep untouched sub-proof spans intact along `InfoTree` goal boundaries, and run a fixed deterministic Lean solver sequence (`rfl`, `simp`, `omega`, `grind`, `aesop`) on changed or bloated tactic blocks, keeping a rewrite iff CST/DAG node counts strictly shrink and deterministic heartbeats do not regress.
   - **Multi-language CST passes (replacing v1 `ast-grep` / Fixit / ESLint autofixers):** Applies declarative, single-resolution CST shape rewrites over `DisjointSpans` for any registered brownfield language, verified against the target language's build and preserved test oracles via `AspergillusV2Shell.ExternalTool`.

4. **`Contraction` & `TestLifting` (Monotonic CST Minimization + Brownfield Test Promotion)**
   - Atomic multi-span `DisjointSpans` CST deletion driven to fixpoint with kernel-proved termination and strict byte/node monotonicity across both Lean and `TreeSitterFfi` CSTs, paired with `TestLifting` (`TestObservation` extraction + `SubsumptionCert`-guarded deletion of legacy tests promoted into closed types or kernel proofs during `abstract`).

5. **`Mend` (Deterministic Brownfield Toolchain-Bump Repair — absorbs `lean-mend`)**
   - Deterministic rule-driven repair (`derived > ratified > proposed`) over red builds across Lean toolchain upgrades (`aspergillus mend`), reusing shared `DisjointSpans` edits and transitive `Certificate` checks while driving the target project's own `lean-toolchain` via `AspergillusV2Shell.ExternalTool` so older brownfield Lean repositories (e.g. `v4.29.1`) can upgrade cleanly onto the current toolchain.

---

## 3. Mandatory Design Check

- **General classes of illegal state made impossible by construction:**
  1. **Stochastic / LLM non-determinism inside mechanical cleanup, deduplication, contraction, or toolchain repair:** eliminated at the **Construction** rung because `AspergillusV2` and `AspergillusV2Shell` carry zero LLM clients or prompts; every `Temper`, `Dedupe`, `Contraction`, and `Mend` pass is a deterministic function whose edits are checked by Lean's kernel.
  2. **Brittle whole-proof text patching and gensym naming bloat (`Foo_1`) in `Temper`:** eliminated at the **Construction** rung by editing `Lean.Syntax` bounded by `InfoTree` subgoal spans (`Lean.PrettyPrinter.parenthesizeCommand`), discharging changed/bloated goals via a fixed deterministic Lean solver lattice (`rfl`, `simp`, `omega`, `grind`, `aesop`), and deriving names deterministically from existing types, `glossary.md`, or predicate/type stems.
  3. **Computational clone evasion and proof-term ranking starvation:** eliminated at the **Construction** rung by `DedupeIR`'s closed 4-channel partition (`compDef | theoremSpec | proofBloat | typeLattice`), $\mu$-self-recursion canonicalization, `BinderInfo` instance/`Prop` erasure, and Di Cosmo type-isomorphism canonicalization.
  4. **Unverified rewrites silently weakening brownfield specifications or transitive definitions:** eliminated at the **Construction + Proof** rungs by `AspergillusV2.Certificate` verifying kernel-replayed transitive `Expr` entailment (`Cand.Spec → Base.Spec` across every specification theorem and its transitive definition closure) plus `#print axioms` invariance.
  5. **C FFI leakage into the pure core or parallel v1/v2 multi-language engines:** eliminated at the **Construction** rung by confining `@[extern]` `libtree-sitter` strictly to `AspergillusV2Shell.TreeSitterFfi` (`TypeDoctrine` continues to forbid `@[extern]` and `IO` across `AspergillusV2.*`), lowering foreign brownfield files at the shell edge into pure `ByteSpan` CST values.
  6. **Dead speculative library code or untested doctrine tags:** eliminated at the **Construction + Check** rungs by `ReachabilityAndLedger` (`INV-ARCH-17` transitive `Main.main` / `defaultTargets` reachability), `INV-SPEC-04` (`docs/invariants.md` ↔ `.olean` `Enforces:` ledger), and exhaustive `counterexample : ViolationTag → Counterexample` E2E tests.

- **Superseded implementations deleted atomically at each cutover (zero coexistence):**
  - **Completed Phase 0 cutovers (already deleted):** `exophial5/AspergillusV2/TypeDoctrine.lean`, unreachable `traversalBudgetExceeded`, ad-hoc negative test loops, all 8 name-suffix skip lists (unified into `isStructuralAuxDecl`), 133 duplicated helpers/walks/Krivine evaluators (unified into `KernelEnv`), and 7 premature unwired stub modules (`c8b3970`).
  - **Phase 1A (`Dedupe` + `Fca`):** delete `ProofQuality.duplicatedPrivateHelperLemma` / `duplicatePairs`, `ExprCompression`'s shallow depth-8 `alphaNormalizeSchema` / `collectCandidatesAux` / pairwise `analyzeStructFieldBundles`, and v1 `AspergillusLean.TypeDoctrine.alphaClone`.
  - **Phase 1B (`Temper` + `Certificate`):** retire standalone `lean-temper` (`lakefile.lean`, `LeanTemper/Repl.lean`, `LeanTemper/ReplCheck.lean` `leanprover-community/repl`, byte-offset `Alias.lean`, and ad-hoc tactic-text rewriters).
  - **Phase 2 (`Mend`):** retire standalone `lean-mend` once `aspergillus mend` reaches full fixture and brownfield upgrade parity.
  - **Phase 3 (`TreeSitterFfi` + `TestLifting`):** delete `aspergillus` v1's per-language implementations (`python/`, `rust/`, `typescript/`, `racket/`, `cpp/`) language-by-language as each `TreeSitterFfi` vertical slice reaches E2E + counterexample parity.

---

## 4. Phased Delivery Plan

Every phase locks full closed types first, wires a live reachable CLI or library vertical slice end-to-end (`INV-ARCH-17`), and deletes its superseded counterpart in the same atomic change.

### Completed Baseline — Phase 0 & CST `Contraction` Foundation (`v2` @ `096009f`)

Already live and self-dogfooded on `v2` and pinned in `exophial5`:
- Standalone `AspergillusV2` + `AspergillusV2Shell` Topology-2 `Chart.Region` machine, `LoadedRepoEnv` single-pass loader, Lake TOML build-graph decoding, `--rehash`/`.setup.json`/`.trace` freshness verification, and `Lean.Kernel.Environment.replay`.
- 36 closed `ViolationTag`s with kernel-proved `mem_all`, `all_nodup`, and `code_injective`, exhaustive real-binary `counterexample` E2E verification, 28 `.olean`-bound invariants, and monotonic Lean CST `AspergillusV2.Contraction` (`ContractionOps`).

### Phase 1A — Unified `AspergillusV2.Dedupe`, Bitset `Fca`, and `aliasHypothesis` (In Flight)

1. **Slice 1 (`DedupeIR` + Engine 1 + `proofBloat` + `aliasHypothesis`, starting from `worker/v2-dedupe-slice1`):**
   - Finish DAG-memoized 4-channel `DedupeIR` lowering ($\mu$-self-recursion normalization, well-founded `_unary`/`_mutual` & local `match_N` recovery, `BinderInfo` implicit/instance/`Prop` erasure, `s!"..."` folding).
   - Wire `duplicateDefinition` and all-scope Di Cosmo `duplicateTheoremStatement` as blocking `ViolationTag`s, isolate `proofBloat` DAG-ratio diagnostics from computational rankings, add `aliasHypothesis` (`(v : T) (hv : v = rhs)` and proof rebinding adapters) to `ProofQuality`, and atomically delete `ProofQuality.duplicatedPrivateHelperLemma`.
2. **Slice 2 (Engine 2 — Near-Miss Algorithm Clones):**
   - Add weighted `parametricIR` $k$-subtree / MinHash candidate indexing + linear-time higher-order pattern anti-unification (Baumgartner et al. 2017) emitting parameterized combinator skeletons `T(?h₁, …, ?hₖ)`, call-site substitutions, and verified positive MDL gain (`0 < netSavings`).
3. **Slice 3 (Engines 3, 4, 5 — Bitset `Fca`, Stitch MDL, & CST Clones):**
   - Port `lean-temper`'s 64-bit packed `BitSet` Ganter `NextClosure` into `AspergillusV2.Fca` covering both `structure` field bundles and theorem premise bundles; add Stitch top-down MDL search and CST Type-2 hashing for tactic scripts and test fixtures; atomically delete `ExprCompression`'s legacy scanners.

### Phase 1B — Deterministic `AspergillusV2.Temper` & Transitive `Certificate` (`aspergillus temper`)

1. **Transitive kernel-replayed `AspergillusV2.Certificate`:**
   - Verify exact-or-stronger specification preservation (`Cand.Spec → Base.Spec`) across every protected specification theorem and its transitive `Expr` definition closure via `Lean.Kernel.Environment.replay` + `#print axioms` invariance.
2. **`Lean.Syntax` + `InfoTree` rewrite & verification boundary:**
   - Build atomic `Lean.Syntax` command reprinting (`Lean.PrettyPrinter.parenthesizeCommand`, preserving trivia on untouched spans) paired with `InfoTree` subgoal slicing and `Pantograph` / in-process `Lean.Elab` verification (zero `leanprover-community/repl`).
3. **Deterministic slop-to-elegance pass pipeline (`aspergillus temper`, run to fixpoint after `Contraction`):**
   - **Local cleanups:** unused `v = e` hypothesis deletion, `v = e` alias inlining, 1-line re-export wrapper deletion, and raw-scalar `if`-chain to closed-sum `match` lowering.
   - **Combinator hoisting:** extract shared computational `def` helpers directly from `Dedupe` anti-unification LGGs and Stitch clusters and rewrite matched call sites.
   - **`Fca` bundling:** bundle recurring field/premise concepts into `structure`s with generated `@[simp]` projections/coercions and deterministic glossary/morphological naming.
   - **`InfoTree` + solver proof shrinking:** preserve untouched sub-proofs via `InfoTree` spans and run a fixed deterministic tactic sequence (`rfl`, `simp`, `omega`, `grind`, `aesop`) to collapse bloated tactic scripts, accepting a rewrite iff CST/DAG node counts strictly shrink and deterministic heartbeats do not regress.
4. **Atomic cutover + delete:** verify deterministic fixpoint convergence and `Certificate` soundness on brownfield Lean (`armada-lean`, `exophial5`, `aspergillus` `v2`), then retire standalone `lean-temper`.

### Phase 2 — Absorb `lean-mend` for Brownfield Toolchain Upgrades (`aspergillus mend`)

1. **Port `lean-mend` onto the shared `AspergillusV2` substrate:**
   - Move `LeanMend/Core` (diagnostic classification, deterministic `derived > ratified > proposed` rule engine, dependency-DAG frontier scheduling) and `LeanMend/Spec` onto shared `DisjointSpans` and transitive `Certificate`.
   - Expose `aspergillus mend` through `Cli` → `Chart.Region` → `Trampoline` → `AspergillusV2Shell.ExternalTool` (`lake` / `pantograph`) so `Main.main` reachability (`INV-ARCH-17`) holds while target brownfield projects build under their own `lean-toolchain`.
2. **Atomic cutover + delete:** verify parity on `lean-mend`'s fixture suite and brownfield toolchain upgrades (`FlashProve/lean` / `armada-laconic-mono`), then retire standalone `lean-mend`.

### Phase 3 — Extensible Multi-Language Brownfield Support via `TreeSitterFfi` (`LanguagePack`)

1. **Language-agnostic CST engine + declarative `LanguagePack` extension contract:**
   - Confine `@[extern]` `TSParser`/`TSTree`/`TSNode`/`TSQuery` bindings strictly to `AspergillusV2Shell.TreeSitterFfi`, lowering any foreign language at the I/O edge into one shared, pure `AspergillusV2` `ByteSpan` CST (`CstNode`).
   - Unlike `aspergillus` v1—which required a separate runtime and AST engine per language (Python Fixit, Node/ESLint, Rust Cargo, Racket, `clang-tidy`)—the pure CST `Doctrine` evaluator, `DisjointSpans` rewriter, CST `Dedupe` engine, `Contraction` loop, and `TestLifting` projector in `AspergillusV2` are completely language-independent.
   - Adding any new brownfield language (`Solidity`, `Go`, `C`, `Swift`, `Java`, etc.) requires **zero new engine code**:
     1. Pin `tree-sitter-<lang>` in `flake.nix` and bind its C grammar symbol in `AspergillusV2Shell.TreeSitterFfi`;
     2. Add one constructor to the closed `ForeignLanguage` enum and supply its declarative `LanguagePack` (file/manifest recognizers + `.scm` query packs for `Doctrine` rules, deterministic CST rewrites, `abstract` symbol harvesting, and `TestLifting` observations);
     3. Satisfy compiler-enforced exhaustive positive + negative `counterexample` coverage in `Tests/` (`ForeignLanguage.mem_all`, zero `_ =>` wildcards).
2. **Port the initial five v1 brownfield languages (`Python` → `Rust` → `TypeScript` → `Racket` → `C++`):**
   - Port durable structural rules outside native type checkers (`ASP201–206` purity/FCIS/bounds, `ASP302–304` error handling, `ASP408–418` anti-gaming/FSM safety, `ASP501–502` cross-file clones) and single-resolution CST autofixes into each language's `LanguagePack`.
   - Wire `abstract` symbol/manifest harvesting and `TestLifting` `.scm` query packs (`TestObservation` → `SubsumptionCert`-guarded `Contraction` deletion).
3. **Packaging & atomic v1 deletion:** export unified Nix flake outputs and atomically delete each `aspergillus` v1 language directory (`python/`, `rust/`, `typescript/`, `racket/`, `cpp/`) as its `LanguagePack` slice reaches E2E + counterexample parity.

---

## 5. Verification & Acceptance Gate (Every Phase)

1. **Construction:** strict `lakefile.toml` (`autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`), `INV-ARCH-24` native compiler/linker flags, zero `partial`/`unsafe`/`sorry`, zero raw primitives outside `*.Types.Values.*`, zero catch-all `_ =>` wildcards over closed sums, prescriptive `ModuleRoleAllowlist` + positive FCIS `Chart.Region` dispatch, and transitive `Main.main` / `defaultTargets` reachability (`INV-ARCH-17`).
2. **Proof:** `lake build` and `Lean.Kernel.Environment.replay` clean with `#print axioms` restricted strictly to `propext`, `Classical.choice`, and `Quot.sound` (zero `sorryAx`, zero `Lean.ofReduceBool`), and complete 1-to-1 `docs/invariants.md` ↔ `.olean` `Enforces:` ledger coverage (`INV-SPEC-04`).
3. **Real-surface check + mechanical sabotage:**
   - Every `Doctrine` `ViolationTag` passes clean baseline (exit `0`) and exact-tag refusal on every compiling `counterexample` fixture against the real binary, backed by mechanical sabotage and fresh adversarial review.
   - Every `Temper`, `Dedupe`, `Mend`, and `Contraction` pass is 100% deterministic (byte-identical output across repeated runs, zero LLM calls) and passes real `lake build`, `#print axioms`, transitive `Certificate` entailment verification, strict CST/DAG node decrease (for `Contraction` and `Temper` shrinking), and **deterministic heartbeat non-regression** (wall-clock build time is telemetry only, never an acceptance gate).
