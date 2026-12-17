# Labbook: Dogfooding `ExprCompression` to Contract `AspergillusV2` (`-2,529` LOC, `-7M` Elaborated AST Nodes)

- **Date:** 2026-12-16
- **HEAD at observation:** `fb9c085` → `6494dc4` → `c8b3970` (`v2`)
- **Session:** `8497362d-059e-4f77-a596-2f2187d863b6`
- **Trigger:** After adding `ModuleRoleAllowlist`, `ReachabilityAndLedger`, unified `INV-ARCH-24` checks, and `isStructuralAuxDecl`, `aspergillus` `v2` had grown from `16,755` LOC (`fb9c085`) to `19,858` LOC (`+18.5%`). We ran `AspergillusV2.ExprCompression` on `AspergillusV2` itself in a detached review worktree to measure structural duplication and contract the codebase without changing behavior.

---

## 1. What `ExprCompression` + Cross-Module Audit Measured

Scanning all 34 compiled `.olean` modules of `AspergillusV2` + `AspergillusV2Shell` (`totalDecls = 2,190`, `totalValueNodes = 8,874,892`, `totalTypeNodes = 32,610`) surfaced four concrete bloat classes:

1. **Monolithic unfolding explosion (~80% of all elaborated AST nodes):**
   - `TypeDoctrine.olean` reached **21.97 MB**. Seven theorems (`checkBuildGraphSnapshot_*`) unfolded the monolithic 310-line `checkBuildGraphSnapshot` via `simp only [checkBuildGraphSnapshot, List.mem_append]`, generating **>7,000,000** elaborated proof-term AST nodes (occupying 14 of the top 15 `ExprCompression` opportunities).
2. **14 duplicated `structure` field bundles (`analyzeStructFieldBundles`):**
   - `TypeDoctrine.BuildGraphSnapshot` and `DoctrineOps.DecodedExophialSection` duplicated all **10** `[exophial]` fields.
   - `BuildGraphSnapshot`, `LibTargetSnapshot`, and `ExeTargetSnapshot` duplicated **5–8** shared target compile/native fields (`leanOptions`, `moreLeanArgs`, `weakLeanArgs`, `precompileMode`, `nativeExtras`, `nativeFlags`).
   - `CleanReport`/`CleanSummary`, finding structs, and `ContractionReport`/`ContractionState` duplicated shared field tuples.
3. **133 duplicated helper/unfolder/traversal declarations (`1,333` LOC across 9 modules) + 4 Krivine spine evaluators (`363` LOC):**
   - `peelMData` (7×), `returnTypeOf`/`stripLams` (11×), `envConstMap`/`moduleNameOf` (11×), `toNonEmpty*`/`userName` (16×), **11 copy-pasted `.defnInfo` type-alias unfolding loops** (`433` LOC), **3 duplicated visited-cardinality termination proofs** (`112` LOC), **7 constant-graph reachability walks** (`279` LOC), and **4 duplicated Krivine stack reducers** inside `TypeDoctrine.lean` (`isSortGo`, `hasHigherTypeSortGo`, `whnfForallGo`, `isDataFieldTypeGo`).
4. **7 zero-caller legacy Phase-0 modules (`1,132` LOC) + test fixture repetition (`505` LOC):**
   - `Syntax/Cst.lean`, `Syntax/Edit.lean`, `Certificate.lean`, `Mend/Classify.lean`, `Mend/Graph.lean`, `Types/Values/Span.lean`, and `Types/LawfulText.lean` had zero callers anywhere in `aspergillus` or `exophial5` (imported only by the barrel `AspergillusV2.lean`).
   - `Tests/Main.lean` repeated `SoundCheckerCert` 13×, `ExternalTool.runTrue` 7×, `lakefile.toml` headers 6×, and `git init/add/commit` sequences 8×.

---

## 2. Nine-Pass Behavior-Preserving Contraction (`c8b3970`)

| Pass | Transformation | Structural Mechanism |
|---:|---|---|
| 1 | Extract single pure `AspergillusV2.KernelEnv` core (`371` LOC) + `NonEmptyText.ofOr` | Replaced all 133 duplicated env/`Expr` helpers, 11 type-alias unfolding loops, 3 termination proofs, and 8 graph walks across 9 analysis modules. |
| 2 | Factor `Tests/Main.lean` fixture builders | Unified `patch`, `soundCheckerCertSrc`, `externalToolRunTrueSrc`, `mkStrictLakefile`, `compileLeanFiles`, `initGitRepo`, `runPositiveFixtureE2E`. |
| 3 | Factor `ExophialConfig` & `TargetBuildConfig`; decompose `checkBuildGraphSnapshot` | Deleted `DecodedExophialSection` and 3× duplicated target fields; lifted all 7 `checkBuildGraphSnapshot_*` theorems via `List.mem_append` (`mem_checkBuildGraphSnapshot_of_*`). |
| 4 | Unify 4 Krivine spine evaluators in `TypeDoctrine.lean` | Single `SpineMode` + `SpineWhnf` + well-founded `whnfSpineGo` + thin consumers. |
| 5 | Collapse verbose proof boilerplate | Shared native-flag lemma, `section variable`s in `TestDoctrine`, `stepContraction_cases` in `Contraction`, O(N) `all.find?` proof for `ViolationTag.code_injective`, `abbrev structBundleSavingsCalc := estimatedSavingsCalc`. |
| 6 | Deduplicate doctrine loops, comparators, & `HashSet` foldl lemmas | Unified `SurfaceDoctrine.collectSurfaceFindings`, `ExprCompression.ordLe`, `ModuleRoleAllowlist.mem_foldl_insert_filter`, `ProofQuality.DeclHeader`. |
| 7 | Deduplicate `DoctrineOps` dep-dir discovery & shell DTOs | Unified `collectResolvedDepDirs` (preserving `DoctrineOps`'s `ExternalTool`-free boundary) and `CleanSummary extends CleanReport`. |
| 8 | Compact `SourceDoctrine` scanner & `TypeDoctrine` shell confinement | Local `let rec go` in `scanSourceForRole`; unified `.defnInfo`/`.opaqueInfo` handling. |
| 9 | Delete 7 zero-caller legacy Phase-0 modules | Removed all 7 unreferenced files and barrel imports (confirmed zero callers across `aspergillus` and `exophial5`). |

---

## 3. Measured Results (`c8b3970`)

- **Size:** `19,858` LOC (36 files) → **`17,329` LOC (30 files)** (**`-2,529` LOC**, `-12.7%` from peak; only `+574` net LOC vs. the `16,755` `fb9c085` baseline while carrying `KernelEnv`, `ModuleRoleAllowlist`, `ReachabilityAndLedger`, `INV-ARCH-24` native flags, `ExprCompression` bundle+chain analysis, 28 bound invariants, and 5 new counterexample arms).
- **Build & E2E verification:** `lake build` (`64` jobs, down from `67`), clean-HOME `aspergillus --json check .` (`checkedDecls: 6412`, `checkedTheorems: 2123`, `violationTags: []`), full E2E suite `ALL TESTS PASSED (291 checks)`, standard axioms only.
- **Bonus dogfood catch:** Wiring `ReachabilityAndLedger` immediately caught a real dead `private def isHigherSortInEnv` in `TypeDoctrine.lean` during self-check.

---

## 4. Design Check

- **Illegal states made impossible by construction:** Cross-module drift in `loadExts := false` type-alias unfolding, visited-cardinality termination, Krivine spine reduction, `[exophial]`/target build-config decoding, and dependency-directory discovery is eliminated by anchoring each in one authoritative pure module or product type (`KernelEnv`, `ExophialConfig`, `TargetBuildConfig`, `whnfSpineGo`, `collectResolvedDepDirs`).
- **Deleted atomically:** 133 duplicated helper/unfolder/walk definitions, 3 redundant Krivine engines, `DecodedExophialSection` + 3× duplicated target fields, 4 duplicate savings theorems, 7 unreferenced legacy modules, and `isHigherSortInEnv`.
