# aspergillus (v2)

**Prescriptive static doctrine, kernel-replayed architectural verification, and structural contraction for Lean 4.**

`aspergillus` v2 is a pure Lean 4.35.0 static analyzer and library that enforces Functional Core / Imperative Shell (FCIS), closed domain types, standard-axiom proof discipline, transitive `Main.main` reachability, `.olean`-anchored invariant ledgers, and structural factoring directly over elaborated `Lean.Environment` artifacts—with zero regexes, zero name-suffix skip lists, zero `sorry`, and zero external dependencies.

Named after *Aspergillus nidulans*, the first fungus NASA intentionally grew on the International Space Station, and inspired by Gerard Holzmann's *Power of 10* rules for safety-critical code.

---

## Why Aspergillus v2?

Most linters chase bad idioms with regex denylists that break on every new syntactic workaround. `aspergillus` v2 takes the opposite stance:

- **Kernel-replayed truth, never regexes.** Every checked `.olean` is freshness-verified (`lake --offline --no-build --rehash build` against an empty cache), verified against `.setup.json` and `.trace` hashes, and replayed through `Lean.Kernel.Environment.replay` before inspection (`loadExts := false`).
- **Build-graph derived roles.** Module ownership (`domainPure`, `inspectionPure`, `shell`, `trampoline`, `exe`, `metaLib`, `test`) is derived strictly from Lake's own `lakefile.toml` TOML decoders (`lakefile.lean` is refused in the root and all transitive dependencies).
- **Prescriptive, not denylist-driven.** Instead of enumerating bad patterns one by one, `aspergillus` prescribes closed legal declaration shapes per module role (`ModuleRoleAllowlist`), positive FCIS `Region` dispatch and exit-code ownership (`checkShellRegionConfinement`), and one structural auxiliary classifier (`TypeDoctrine.isStructuralAuxDecl`).
- **Self-dogfooded & proof-carrying.** `aspergillus` v2 enforces every one of its 36 `ViolationTag`s and all 28 `docs/invariants.md` machine-clauses on itself—using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## What It Checks (36 Closed `ViolationTag`s)

All refusals are carried in one authoritative `ViolationTag` enum (with kernel-proved `mem_all`, `all_nodup`, and `code_injective`) and verified against the compiled binary by an exhaustive `counterexample : ViolationTag → Counterexample` suite.

| Pass Module | What It Enforces |
|---|---|
| `AspergillusV2.TypeDoctrine` | Pure-core isolation (`IO`, `EIO`, `BaseIO`, `EST`, `Lean.Json`, `Init.Util`, `unsafe`, `partial`, `sorry`, `@[extern]`, `@[implemented_by]`, `@[csimp]`, non-standard axioms), zero raw primitives in domain `structure`/`inductive` types outside `*.Types.Values.*`, non-trivial value-wrapper proofs, subprocess confinement to `ExternalTool`, escape-hatch bans (`!`, `panic`, `getD`, `pathExists`), strict `lakefile.toml` options & `INV-ARCH-24` native compiler/linker flags (`NativeBuildFlags`), positive FCIS `Chart.Region` dispatch & exit-code ownership, `/-- Concept: ... -/` docstrings. |
| `AspergillusV2.ModuleRoleAllowlist` | Prescriptive 7×10 `ModuleRole × DeclForm` allowlist refusing pure domain ADTs, pure helper functions, and public theorems in `shell`, `trampoline`, and `exe` modules, and refusing `opaque`/`axiom` across production roles. |
| `AspergillusV2.ReachabilityAndLedger` | Transitive `Main.main` runtime reachability (`INV-ARCH-17`, derived from `defaultTargets` with zero whitelist and zero size floor) and complete `docs/invariants.md` ↔ `.olean` `/-- Enforces: INV-... -/` invariant-ledger coverage (`INV-SPEC-04`). |
| `AspergillusV2.ProofQuality` | Software-proof quality rules: re-export wrapper theorems, trivial single-match `cases; rfl` restatements, implementation-echoing or hardcoded negation hypotheses, cross-module α-cloned private lemmas, raw-scalar `if` dispatch chains, anonymous nested `∧` recursive `Prop`s, and manual bit-blasting. |
| `AspergillusV2.MetaDoctrine` | Refuses string-spliced code generation in non-meta modules (`stringSplicedCodegen`). |
| `AspergillusV2.SurfaceDoctrine` | Requires recursive AST/IR emitters to be theorem-anchored (`unanchoredEmitter`) and flags dead parallel surface serializers (`deadParallelSurface`). |
| `AspergillusV2.SourceDoctrine` | Pure syntax-level command allowlist (`Lean.Parser.parseCommand`) refusing `#eval`/`#reduce`/`run_cmd`/`run_meta`/`run_elab` (`evalInPureSource`) and inline resource-budget overrides (`budgetOverrideInSource`). |
| `AspergillusV2.TestDoctrine` | Enforces the formal double loop on `Tests/`: harness confinement (`testBypassesHarness`), zero pure logic masquerading in runtime tests (`pureLogicInRuntimeTest`), duplicate violation witnesses, tests subsumed by kernel proofs, and exhaustive boundary-enum coverage (`untestedBoundaryConstructor`). |

Beyond static doctrine, `aspergillus` v2 also ships pure libraries for meaning-preserving code minimization and structural factoring:

- **`AspergillusV2.ExprCompression`**: Fuel-free elaborated `Lean.Expr` complexity analysis, value-subtree anti-unification, associative/pipeline chain normalization (`++`, `.map`/`.filter`/`.flatMap`), and `analyzeStructFieldBundles` (detecting duplicated multi-field bundles across sibling `structure`s directly from `env.constants`).
- **`AspergillusV2.Contraction`**: Proof-carrying monotonic multi-span CST deletion (`DisjointSpans`, `runContraction`, kernel-proved termination and byte-size monotonicity).

---

## Requirements

- **Lean 4.35.0** via [elan](https://github.com/leanprover/elan) (pinned in [`lean-toolchain`](lean-toolchain))
- **Git** (used via scrubbed `git ls-files` for tracked source enumeration)

---

## Quick Start

### Build

```bash
lake build
```

### Run Against a Repository

```bash
# Human-readable output (defaults to current directory)
.lake/build/bin/aspergillus check /path/to/lean-repo

# Deterministic machine-readable JSON output
.lake/build/bin/aspergillus --json check .
```

Example clean `--json` output:

```json
{
  "checkedDecls": 6445,
  "checkedTheorems": 2123,
  "ok": true,
  "packageName": "aspergillus",
  "violationTags": [],
  "violations": []
}
```

Example refusal exit codes:
- `0` — clean (`ok: true`, `violationTags: []`)
- `1` — doctrine violations or fail-closed refusal (`ok: false`, deduplicated `violationTags` drawn strictly from `ViolationTag.code`)
- `2` — malformed CLI invocation or unknown flag

### Run the Full E2E Test Suite

```bash
.lake/build/bin/aspergillus_tests
```

`aspergillus_tests` invokes the compiled `.lake/build/bin/aspergillus` binary across isolated scratch repositories, walking the `Machine` transition tour, verifying every `ViolationTag` counterexample with exact deduplicated `"violationTags"`, verifying shell-edge refusals, and running compiled-`.olean` `ExprCompression` checks (`291+` checks).

---

## Configuring a Target Repository (`lakefile.toml`)

`aspergillus` v2 reads your repository's `lakefile.toml` directly via Lake's TOML decoders—no separate YAML config is required. A target repository must declare strict `[leanOptions]` and may declare its architectural roles under `[exophial]`:

```toml
name = "my_app"
version = "0.1.0"
defaultTargets = ["my_app", "my_app_tests"]
testDriver = "my_app_tests"

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
warningAsError = true

[exophial]
shellLib = "MyAppShell"
inspectionLib = "MyAppInspect"           # optional: pure Lean.Environment inspection lib
chartModule = "MyApp.Machine.Chart"      # optional: enables positive FCIS Region confinement
trampolineModule = "MyAppShell.Trampoline"
testLib = "Tests"
testHarnessModule = "Tests.Harness"
emitterLibs = ["MyApp.Emitter"]          # optional: theorem-anchored emitter modules
boundaryEnums = ["MyApp.Types.CliCommand"]
```

- **Executable vs. library reachability:** Any `[[lean_lib]]` not listed in `defaultTargets` is checked for full transitive `Main.main` reachability on every non-`Prop` runtime definition. Libraries explicitly exported in `defaultTargets` retain their public API while still failing on dead `private` definitions.
- **Invariant ledger:** If `docs/invariants.md` is present, every declared `machine-clause` (`- **INV-...** (\`machine-clause\`, rung: \`...\`)`) must be bound 1-to-1 to a compiled declaration (and a `.thmInfo` theorem for pure `Proof`-rung clauses) via a `/-- Enforces: INV-... -/` docstring.

---

## Using as a Lean 4 Library

Add `aspergillus` to your `lakefile.toml` (pinning an immutable commit hash):

```toml
[[require]]
name = "aspergillus"
git = "https://github.com/AFDudley/aspergillus.git"
rev = "<commit-sha>"
```

Downstream shells can import `AspergillusV2Shell.DoctrineOps` (which deliberately imports **zero** `AspergillusV2Shell.ExternalTool` or `Store` modules so your own `ExternalTool` remains the sole subprocess boundary) and share one kernel-replayed `Lean.Environment` via `LoadedRepoEnv`:

```lean
import AspergillusV2Shell.DoctrineOps
import AspergillusV2.ExprCompression

-- 1. Decode lakefile.toml and derive the build graph
--    let disc ← AspergillusV2Shell.Doctrine.discoverBuildGraphWith ops repoRoot
-- 2. Import checked .olean modules once into a LoadedRepoEnv
--    let loaded ← AspergillusV2Shell.Doctrine.loadRepoLeanEnvWith ops repoRoot disc
-- 3. Verify freshness/.setup.json/.trace, kernel-replay, and run all doctrine passes
--    let outcome ← AspergillusV2Shell.Doctrine.inspectLoadedLeanEnvWith ops repoRoot loaded
-- 4. Reuse loaded.env directly for structural factoring / complexity analysis
--    let report := AspergillusV2.ExprCompression.analyzeEnvironmentComplexity loaded.env targetModules
```

---

## Architecture

`aspergillus` v2 follows Topology-2 Functional Core / Imperative Shell:

```text
Main.lean (4 lines)
  └─ AspergillusV2Shell.Trampoline   (single Effect → IO Event driver)
       ├─ AspergillusV2.Machine.Slice0   (pure total state machine + rank proofs)
       ├─ AspergillusV2.Cli              (derived help text + total parser)
       └─ AspergillusV2Shell.DoctrineOps (Lake TOML decode, rehash, Kernel.Environment.replay)
            └─ AspergillusV2.*           (pure Lean 4, zero IO, zero Lean.Json)
                 ├─ KernelEnv            (shared loadExts:=false env/Expr/unfold/walk core)
                 ├─ TypeDoctrine         (36 ViolationTags, isStructuralAuxDecl, FCIS)
                 ├─ ModuleRoleAllowlist  (7×10 prescriptive role/form matrix)
                 ├─ ReachabilityAndLedger (Main.main reachability + Enforces: ledger)
                 ├─ ProofQuality · MetaDoctrine · SurfaceDoctrine · SourceDoctrine · TestDoctrine
                 └─ Contraction · ExprCompression
```

---

## Documentation

- [`docs/process.md`](docs/process.md) — Stratified engineering methodology (Strata 0–8), formal double loop, and verified literature bibliography
- [`docs/invariants.md`](docs/invariants.md) — Stratum-1 invariants (`INV-*` and `DA-*`) enforced on `aspergillus` v2
- [`docs/writing-lean.md`](docs/writing-lean.md) — Idiomatic Lean 4.35.0 guide and FCIS composition rules (One Law, 5 legal topologies, ownership rules)
- [`docs/writing-proofs.md`](docs/writing-proofs.md) — Software-proof quality discipline
- [`docs/the-mutation-check.md`](docs/the-mutation-check.md) — Deterministic mutation and adversarial verification
- [`docs/roadmap.md`](docs/roadmap.md) — Unification roadmap (`Doctrine`, `Temper`, `Mend`, `Contraction`)
- [`glossary.md`](glossary.md) — Stratum-0 controlled vocabulary

---

## License

Copyright (c) 2026 A. F. Dudley. All rights reserved.
