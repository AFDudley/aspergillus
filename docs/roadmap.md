# Aspergillus Roadmap: Unifying `aspergillus`, `lean-temper`, `lean-mend`, and `AspergillusV2`

## 1. Current State

Four separate codebases currently own pieces of the same verification, linting, refactoring, and repair problem with zero shared substrate:

| Codebase | Current Location & Toolchain | What Exists Today | What Is Missing |
|---|---|---|---|
| **`aspergillus` (v1)** | This repository (`python/`, `typescript/`, `rust/`, `racket/`, `cpp/`) | Multi-language rule packs (`ASP201–502`) over Fixit/LibCST, ESLint, Clippy/`ast-grep`, Typed Racket, and `clang-tidy`. | **Zero Lean 4 support.** Separate per-language AST/CST engines and wrappers. |
| **`AspergillusV2`** | `[[lean_lib]]` inside `exophial5` (`exophial5/AspergillusV2/TypeDoctrine.lean`, Lean `v4.35.0`) | Pure `Lean.Environment` inspection (`IO`/`Json` purity, primitive discipline, build graph, `#print axioms`, `sorry`/`unsafe`, value-wrapper proofs, Concept bindings, enforcer ledgers). | 7 software-proof quality classes (see Phase 0), byte-span CST contraction (`Contraction`/`SpecGap`), `TestLifting`, and non-Lean `libtree-sitter` grammars. No standalone `aspergillus-v2` repo exists. |
| **`lean-temper`** | Sibling repo (`lean-temper`, Lean `v4.35.0`) | `alias` pass (`LeanTemper/Alias.lean`) + parked FCA branch (`concepts/fca`). Still uses `lakefile.lean`, byte-offset string edits, and deprecated `leanprover-community/repl`. | `alias-proof`, `variant`, `refine`, `cleanup`, `Syntax`-tree reprinting, Pantograph integration, and any proof-quality/bloat passes. |
| **`lean-mend`** | Sibling repo (`lean-mend`, Lean `v4.35.0`) | Pure FCIS toolchain-bump repair machine (`LeanMend/Core`, `LeanMend/Shell`, `LeanMend/Spec`) preserving theorem statements and axiom sets across Lean upgrades. | Shares zero AST/edit/certificate code with `AspergillusV2` or `lean-temper`. |

---

## 2. Target Architecture: One Authoritative Core (`AspergillusV2`)

Consolidate all four capabilities into **one pure Lean 4.35.0 library core (`AspergillusV2`)** organized as four pure pass families over one shared substrate, driven by one thin shell (`Pantograph` + `lake` + `libtree-sitter` C FFI, packaged via `flake.nix`):

```text
                ┌────────────────────────────────────────────────────┐
                │          AspergillusV2 (Pure Lean 4.35.0)          │
                │  Zero IO · Zero Lean.Json · Standard Axioms Only   │
                ├────────────────────────────────────────────────────┤
                │ Shared Core: Lean.Environment · Lean.Syntax/CST    │
                │ DisjointSpans Edit · ViolationTag · Certificates   │
                ├───────────┬───────────┬────────────┬───────────────┤
                │ Doctrine  │  Temper   │    Mend    │  Contraction  │
                │ (Detect)  │ (Refactor)│  (Upgrade) │ (Minimize +   │
                │           │           │            │  TestLifting) │
                └─────┬─────┴─────┬─────┴─────┬──────┴───────┬───────┘
                      └───────────┴─────┬─────┴──────────────┘
                                        ▼
                ┌────────────────────────────────────────────────────┐
                │ Thin Shell (Topology-2 Effect Trampoline)          │
                │ Closed ExternalTool: lake · pantograph · git ·     │
                │ libtree-sitter C FFI (zero lean-repl fallback)     │
                └────────────────────────────────────────────────────┘
```

### The Four Pass Families

1. **`Doctrine` (Static Detection — replaces `aspergillus` v1 + expands `TypeDoctrine`)**
   - Lean 4: reads elaborated `Lean.Environment` + `Lean.Syntax` directly (zero source regexes), enforcing purity, primitive discipline, build-graph ownership, standard axioms only (`propext`, `Classical.choice`, `Quot.sound` — zero `sorry`, `bv_decide`, `native_decide`), and software-proof quality rules.
   - Non-Lean (Phase 3): runs declarative `libtree-sitter` `.scm` queries over the shared `ByteSpan` CST for Python, Rust, TypeScript, Racket, and C++.
2. **`Temper` (Equivalence-Preserving Structural Rewrites — absorbs `lean-temper`)**
   - Rewrites elaborating Lean into declared type-doctrine and idiomatic proof form: `alias`, `alias-proof`, `variant`, FCA premise-bundling `refine`, plus mechanical rewrites paired 1-to-1 with `Doctrine` `ViolationTag`s (re-export theorem deletion, cross-module duplicate private lemma hoisting, scalar `if`-chain to closed-sum `match`).
   - Decides on elaborated `Expr`/info trees, rewrites on `Lean.Syntax`, and verifies every change set through **Pantograph** + `lake build` (weak form: definitions/specs unchanged; strong form: kernel-checked equivalence proofs for rewritten specs).
3. **`Mend` (Toolchain-Bump Repair — absorbs `lean-mend`)**
   - Rule-driven body repairs over red builds across Lean toolchain bumps, reusing the shared `Edit` and statement/axiom-invariance certificate layer (never altering theorem statements or weakening axioms).
4. **`Contraction` (HDD/Perses Minimization + `TestLifting`)**
   - Atomic multi-span `DisjointSpans` CST deletion driven to fixpoint with kernel-proved termination and strict node-count monotonicity (`SpecGap` classifies surviving deletions as removable bloat vs. missing spec clauses), plus certificate-guarded deletion of lifted tests (`SubsumptionCert`).

---

## 3. Mandatory Design Check

- **General classes of illegal state made impossible by construction:**
  1. **Split AST/edit/certificate cores and `ViolationTag`-to-pass drift:** eliminated at the **Construction + Proof** rungs by compiling all four pass families inside one pure `AspergillusV2` Lake target over one `ViolationTag` enum (with kernel proofs `ViolationTag.mem_all` and `ViolationTag.all.Nodup`), one `DisjointSpans` edit type, and one `Pantograph` + `lake` shell boundary (honoring operator ruling `7374f164` retiring `leanprover-community/repl`).
  2. **Checker rules shipping without live, tag-verified negative coverage:** eliminated at the **Construction** rung by requiring an exhaustive `counterexample : ViolationTag → NonEmpty MutationPatch` in `Tests/` (`defaultTargets`) that compiles cleanly under `warningAsError = true` and asserts exact structured `"violationTags"` emission against the real binary.
  3. **Unverified rewrites silently altering theorem meaning or weakening axioms:** eliminated at the **Construction + Proof** rungs by requiring `StatementCertificate` / equivalence proofs and `#print axioms` verification before any `Temper`, `Mend`, or `Contraction` edit is accepted.
- **Superseded mechanisms deleted atomically at each cutover (zero permanent coexistence):**
  - **Phase 0:** delete unreachable `ViolationKind.traversalBudgetExceeded`, delete the hand-written non-exhaustive `checkNegativeCase` block in `exophial5/Tests/Main.lean`, and delete unstructured `repr v` doctrine refusal stringification in `Exophial5Shell/Trampoline.lean`.
  - **Phase 1:** delete standalone `lean-temper`'s `lakefile.lean`, `LeanTemper/Repl.lean`, `LeanTemper/ReplCheck.lean` (`leanprover-community/repl`), byte-offset text patching in `Alias.lean`, and standalone driver once its passes cut over to `AspergillusV2.Temper` + `Pantograph`.
  - **Phase 2:** delete standalone `lean-mend`'s duplicate edit/probe/certificate shell once its rule engine and static-diff certificates cut over to `AspergillusV2.Mend`.
  - **Phase 3:** delete `aspergillus` v1's per-language implementations (`python/`, `typescript/`, `rust/`, `racket/`, `cpp/`) language-by-language as each `libtree-sitter` vertical slice passes real-surface E2E + mutation verification.

---

## 4. Phased Delivery Plan

Every phase locks full closed types first, lands one verified vertical slice end-to-end, and deletes its superseded counterpart in the same atomic change.

### Phase 0 — `AspergillusV2.TypeDoctrine` Hardening & Proof-Quality Rules (Immediate, `exophial5` Slice 0)

None of the following 7 Lean software-proof quality classes exist in `aspergillus` v1, `lean-temper`, or `AspergillusV2` today (`nonStandardAxiom` already exists in `AspergillusV2`):

1. **Structural `ViolationTag` lock (per `exophial5/docs/the-mutation-check.md`):**
   - Eliminate unreachable `traversalBudgetExceeded` via well-founded termination over unvisited `Lean.Environment` constants.
   - Anchor violations on one authoritative `ViolationTag` enum with injective `ViolationTag.toCode`, `ViolationTag.all`, and kernel proofs `mem_all` + `Nodup`.
   - Emit structured `"violationTags"` in `--json` refusals and replace ad-hoc negative tests in `Tests/` with exhaustive `counterexample : ViolationTag → NonEmpty MutationPatch` (preserving all multi-case regressions, testing `sorryUsed` via `sorryAx`, and isolating `jsonReachable` with an `[exophial] inspectionLib`).
2. **Add the 7 Lean proof-quality `ViolationTag`s (per `exophial5/docs/writing-proofs.md`):**
   - **Re-export wrapper theorems:** a `theorem` whose elaborated proof term reduces to a direct application of another `theorem` of identical type.
   - **Trivial single-match `cases; rfl` restatement theorems:** a `theorem` whose body only `cases` on a finite sum and closes every arm by `rfl` / `⟨_, rfl⟩` over a single `match`.
   - **Implementation-echoing hypotheses & hardcoded `≠` negation chains:** hypotheses verbatim-copying a target function's `if`-guard, or ≥3 `x ≠ <literal>` hypotheses on the same variable instead of membership in a derived closed list.
   - **Cross-module duplicated private helper lemmas:** alpha-equivalent private `Prop` declarations repeated across modules in the same package (e.g., `prefix_append_ne_empty`).
   - **Raw-scalar `if/else if` dispatch chains:** ≥3 `==` branches on `UInt*`/`Nat`/`String` where a closed `inductive` + `match` belongs.
   - **Anonymous nested `∧ ... ∧ True` recursive `Prop` predicates:** recursive `Prop` definitions returning unnamed conjunction tuples instead of `Decidable` / named `inductive` predicates.
   - **Manual bit-blasting & proof bloat without `@[simp]`/`@[grind]` APIs:** `Nat.eq_of_testBit_eq` + nested `by_cases` ladders and proof-heavy modules shipping zero `@[simp]`/`@[grind]` lemmas.
3. **Remediate `exophial5` itself** (cutting `DagCbor.lean` and `Proofs/Slice0.lean` proof bloat using parametric `encodeBE`/`decodeBE`, arithmetic header packing, closed `CborMajor` dispatch, `Decidable` `IsCanonical`, `Std` orderings, and `NonEmptyText.prepend`) so `exophial5` passes its own new `TypeDoctrine` rules cleanly.

### Phase 1 — Absorb `lean-temper` & Land Lean CST `Contraction` (`exophial5` Slice 2)

Triggered when `Pantograph` and `AspergillusV2`'s byte-span `Ast` / `Edit` core land in Slice 2:

1. **Shared pure CST + `Edit` core:** `Lean.Syntax` (`getPos?`/`getTailPos?`) lowering, `DisjointSpans` atomic multi-span edits, and `Lean.PrettyPrinter.parenthesizeCommand` reprinting (replacing `lean-temper`'s string-offset editing).
2. **Pantograph verification boundary:** wire `AspergillusV2.Temper` change-set checking onto `ExternalTool.pantograph` + `lake build` (zero `leanprover-community/repl`).
3. **Port `lean-temper` passes into `AspergillusV2.Temper`:**
   - `alias` and `alias-proof` (removing `(v : T) (hv : v = rhs)` binders and every adapter).
   - `variant` and FCA-based `refine` (from `lean-temper`'s `concepts/fca` branch, bundling repeated hypotheses into named structures).
   - Mechanical rewrites bound 1-to-1 to Phase 0's `Doctrine` tags (re-export deletion, duplicate private lemma hoisting, scalar `if`-chain rewrites).
   - Strong-form equivalence proof generation for modified specification statements (`lean-temper/docs/design.md` §9.1).
4. **Land `AspergillusV2.Contraction` (`SpecGap`)** for Lean CSTs with kernel-proved termination and strict node-count monotonicity.
5. **Atomic cutover + delete:** retire standalone `lean-temper` once `AspergillusV2.Temper` reproduces all `lean-temper` acceptance criteria on `armada-lean` and `exophial5`.

### Phase 2 — Absorb `lean-mend` (`exophial5` Slice 3)

1. **Port `lean-mend`'s pure core into `AspergillusV2.Mend`:**
   - Move `LeanMend/Core` (diagnostic classification, rule ordering `derived > ratified > proposed`, frontier scheduling) and `LeanMend/Spec` (static-diff statement-region protection + axiom-invariance certificate) onto the shared `AspergillusV2` `Ast`/`Edit`/`Certificate` types.
   - Reuse `exophial5`'s `ExternalTool.lake` and `ExternalTool.pantograph` shell adapters (keeping `lean-mend`'s version-boundary separation so target projects build under their own `lean-toolchain`).
2. **Atomic cutover + delete:** verify parity on `lean-mend`'s test suite and `armada-laconic-mono` upgrade fixtures, then retire standalone `lean-mend`.

### Phase 3 — Replace `aspergillus` v1 Multi-Language Gates via `libtree-sitter` (`exophial5` Slice 3)

1. **Shared `libtree-sitter` C FFI (`TreeSitterFfi`):** populate the exact same `AspergillusV2` `ByteSpan` CST (`Ast`) from `TSParser`/`TSTree`/`TSNode`/`TSQuery`.
2. **Port durable non-Lean rules language-by-language** (Python → Rust → TypeScript → Racket → C++):
   - Keep rules that enforce structural boundaries outside the target compiler (`ASP201–206` purity/FCIS/bounds, `ASP302–304` error handling, `ASP408–417` anti-gaming/FSM safety, `ASP501–502` cross-file clones), dropping rules already absorbed by native type systems.
   - Wire `TestLifting` `.scm` query packs onto the same `TreeSitterFfi` layer (`SubsumptionCert`-guarded deletion).
3. **Packaging & repository cutover:** export the unified `aspergillus` v2 binary and Nix flake outputs (either directly from `exophial5`'s `flake.nix` or by cutting this repository over to the standalone `AspergillusV2` Lake package once v1 subtrees are deleted). Delete each v1 language directory (`python/`, `rust/`, `typescript/`, `racket/`, `cpp/`) atomically as its `AspergillusV2` vertical slice reaches parity.

---

## 5. Verification & Acceptance Gate (Every Phase)

1. **Construction:** strict `lakefile.toml` (`autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`), zero `partial`, zero raw primitives outside validated value wrappers, zero catch-all `_ =>` wildcards over closed sums.
2. **Proof:** `lake build` clean with `#print axioms` restricted strictly to `propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`, zero `Lean.ofReduceBool`).
3. **Real-surface check + mechanical sabotage:**
   - Every `Doctrine` `ViolationTag` passes clean baseline (exit `0`) and exact-tag refusal on every `counterexample` fixture (fixture compiles with `lake build` exit `0`, real binary emits exact `"violationTags"`).
   - Mechanical sabotage on a throwaway worktree confirms: stubbing merged violations flips *every* tag red; disabling one rule arm in each producer flips its exact tag red while unrelated tags stay green.
   - Fresh adversarial review produces zero executable bypasses before merge.
   - Every `Temper`, `Mend`, and `Contraction` pass passes real `lake build` + `#print axioms` + statement/equivalence verification on a real target checkout.
