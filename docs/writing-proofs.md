# Writing Software Proofs in `exophial5`

> *"In pure mathematics, definitions are fixed by centuries of literature and the work lives in the proof. In software verification, you own the definitions—most proof bloat is a definition defect in disguise."*

How to design, structure, and maintain **software-verification proofs** in Lean 4.35.0 across `exophial5` (binary codecs, parsers, state machines, AST/CST transformations, and pure checkers). This guide pairs with `docs/writing-lean.md` (idiomatic functional Lean), `docs/process.md` (Construction → Proof → Check), and `docs/invariants.md` (Stratum-1 invariants).

**Community authorities:** Lean 4 `Std` / `Init` verification conventions (`grind`, `fun_induction`, `@[simp]` API design), Lean FRO software-verification practices, AWS Cedar's Verification-Guided Development (VGD), and *Functional Programming in Lean* (Ch. 3 & Ch. 8).

---

## 0. Software Verification vs. Pure Mathematics

Mathlib-style formalization optimizes for proving deep theorems over canonical mathematical objects whose definitions cannot change. Systems verification in Lean 4 operates under different economics:

1. **You control the code.** When a proof gets long, ugly, or repetitive, the highest-leverage move is almost always refactoring the *program definition* (closed sums, parametric loops, decidable predicates, clean combinators), not writing another 150 lines of tactics.
2. **Types absorb local invariants; proofs discharge relational and trace invariants.** Never prove with 40 lines of tactics what a closed `inductive`, `NonEmpty`, `Fin`, or smart constructor makes unrepresentable in 0 lines (`docs/process.md` Stratum 2–3).
3. **Standard axioms only (`INV-LOGIC-01`).** Every theorem in `Exophial5` and `AspergillusV2` must depend solely on `propext`, `Classical.choice`, and `Quot.sound`—zero `sorry`, zero `unsafe`, and zero `native_decide` or `bv_decide` (both introduce `Lean.ofReduceBool`, moving trust outside the minimal kernel). All examples and tactics below (`rfl`, `decide`, `simp`, `omega`, `grind`, `fun_induction`) stay strictly within standard axioms.

---

## 1. Proof-Oriented Definitions First (Shape Eliminates Tactics)

Before writing a single `theorem`, shape the executable definitions so Lean's reduction and decision procedures do the work automatically.

### 1.1 Match the arithmetic of the automation, not C bit-twiddling idioms

When bit shifts and masks are simply encoding quotient/remainder or big-endian base-256 arithmetic, write the arithmetic form—or isolate the bit-level identity once. `omega` and `grind` decide linear integer arithmetic natively, whereas `Nat.eq_of_testBit_eq` forces manual bit-blasting across every bit position.

```lean
-- Byte-identical packing for major < 8, addInfo < 32:
-- `grind` + `omega` discharge round-trip in 4 lines instead of 60+ lines of testBit cases.
theorem head_byte_major (major a : UInt8) (hm : major < 8) (ha : a < 32) :
    (major * 32 + a) / 32 = major := by
  have : major.toNat < 8 := hm
  have : a.toNat < 32 := ha
  apply UInt8.toNat_inj.mp
  grind
```

### 1.2 Parameterize instead of unrolling

Unrolling 1-, 2-, 4-, and 8-byte branches in an encoder/decoder multiplies every downstream proof by four. Write one parametric `k`-byte function and prove one 6-line induction theorem covering all widths:

```lean
def encodeBE : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => encodeBE k (n / 256) ++ [(n % 256).toUInt8]

def decodeBE (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

@[simp] theorem decodeBE_append_singleton (bs : List UInt8) (b : UInt8) :
    decodeBE (bs ++ [b]) = decodeBE bs * 256 + b.toNat := by
  simp [decodeBE]

theorem decodeBE_encodeBE (k n : Nat) (h : n < 256 ^ k) :
    decodeBE (encodeBE k n) = n := by
  induction k generalizing n with
  | zero => simp [encodeBE, decodeBE]; omega
  | succ k ih =>
    simp [encodeBE, ih (n / 256) (by rw [Nat.pow_succ] at h; omega)]
    omega
```

### 1.3 Dispatch on closed sums, never `if/else if` chains on raw scalars

An `if major.val == 0 ... else if major.val == 6` chain forces every proof branch to prove $O(n)$ disequalities (`6 != 0`, `6 != 2`, ..., `6 == 6`). Define a closed `inductive` (`CborMajor.uint | .bytes | .text | .array | .map | .tag | .simple`) and `match` on it so every branch reduces by `rfl`.

### 1.4 Use `Decidable` predicates—never anonymous nested `∧` tuples

Defining structural invariants as recursive chains of `A ∧ (B ∧ (C ∧ True))` produces unreadable `.2.2.1` projections and deeply nested `⟨by decide, ⟨by decide, ...⟩⟩` proof terms for concrete values. Define invariants as either:
- a `Bool` predicate `isCanonical : CborVal → Bool` (with `= true` in types and `by decide` on closed constants), or
- a named `inductive` / `structure` predicate with a `Decidable` instance (bridged cleanly to the `Bool` checker via `isCanonical_iff`).

### 1.5 Reuse `Std` orderings and collections instead of hand-rolling loops

Do not write custom indexed `ByteArray` comparison loops and prove asymmetry, transitivity, and totality across 200 lines when `List.Lex` / `Ord` on `s.toUTF8.toList` gives a strict total order directly. Do not hand-prove `Nat.max_left_comm` or insertion-sort preservation lemmas that `Std` already provides or that `List.Pairwise` + `grind` handle cleanly.

### 1.6 Abstract byte-stream slicing once

Never repeat `pre ++ (a ++ b) ++ suf`, `ByteArray.append_assoc`, and `ByteArray.size_append` across 10 proof branches. Either work over `List UInt8` at the specification layer (connecting to `ByteArray` once at the boundary via `toList`) or define a small `Slice`/`Reader` combinator with a compact `@[simp]`/`@[grind]` equational API.

---

## 2. Modern Lean 4.35 Automation Hierarchy

Following Lean 4 `Std` conventions, prefer concise, high-level native automation over manual `rw`/`have`/`rcases` scripts, reaching for the lightest tool that cleanly closes the goal:

| Priority | Tactic / Mechanism | Best For | Axioms |
|---|---|---|---|
| 1 | `rfl` / `decide` | Definitional equalities, closed finite checks, `Decidable` predicates on concrete values | `propext` / none |
| 2 | `simp` / `simp only` + `@[simp]` API | Rewriting via small equational/reading lemmas declared right below each definition | Standard |
| 3 | `omega` | Linear arithmetic over `Nat` and `Int` (bounds, lengths, offsets, constant div/mod) | Standard |
| 4 | `grind` + `@[grind]` | Congruence closure, E-matching, constructor injectivity, boolean/option/except case splits, combined equality + linear arithmetic | Standard |
| 5 | `fun_induction` / `fun_cases` | Inducting or case-splitting along a recursive function's exact branches and termination structure | Standard |

### Practical rules for these tactics

- **Build a small, confluent `@[simp]` API next to every core definition.** Tag reading/equational lemmas (`decodeBE_append_singleton`, `Block.verify_self`, `CborText.parse_raw`) directly beneath the definition they describe. Downstream proofs call `simp` or `simp only [...]`—they never `unfold` another module's internals or replay its `split` tree.
- **Annotate structural helper lemmas with `@[grind]` selectively.** Lean core and `Std` already annotate core `List`, `Option`, `Except`, `Array`, and `BitVec` lemmas for `grind`. Adding `@[grind]` to key domain invariants (e.g., frame preservation, canonicality closure) lets `grind` close multi-step equational/arithmetic goals in one line instead of 20 lines of `have`/`rw`.
- **Use `fun_induction` instead of manual custom induction schemes.** When verifying a well-founded recursive parser, reducer, or graph traversal `f`, write `fun_induction f arg1 arg2` rather than manually reconstructing `f`'s case tree with nested `match`/`by_cases`. Keep fixed context parameters clean so the generated induction principle stays compact.
- **Keep `simp` bounded on hot paths.** Inside large files or recursive proofs, prefer `simp only [...]` or `simp [localDef]` over bare `simp` so build times stay fast and library updates cannot silently break proofs.
- **Avoid `bv_decide` and `native_decide` in production libraries.** Both rely on `Lean.ofReduceBool`, violating `INV-LOGIC-01`. If a proof seems to demand `bv_decide`, revisit §1.1–§1.2: simplify the encoding to arithmetic or parametric loops.

---

## 3. Well-Formed Theorem Statements (Substance Over Ceremony)

Short proofs are worthless if the theorem statement itself is vacuous, brittle, or redundant.

### 3.1 Never copy an implementation's `if`-guard into the theorem hypothesis

**Poorly formed (implementation echo):**
```lean
-- Merely proves `if c then err else ...` returns `err` when `c = true`.
theorem konclude_error_never_consistent (combined : String)
    (h : ((combined.splitOn "\n").filter (fun l => hasSubstr l "{error}")).isEmpty = false) :
    parseConsistencyOutput combined ≠ .consistent
```

**Well-formed (independent specification predicate):**
```lean
-- States the actual boundary contract over lines, independent of how `filter`/`isEmpty` is coded.
theorem konclude_error_never_consistent (combined : String)
    (h : ∃ line ∈ combined.splitOn "\n", hasSubstr line "{error}" = true) :
    parseConsistencyOutput combined ≠ .consistent
```

Better still: parse external output into a closed line/event AST at the edge so the invariant reads directly over typed records rather than raw `String` splitting.

### 3.2 Never hardcode closed-enum negation lists

**Poorly formed (drifts on every new flag or command):**
```lean
theorem cli_unknown_leading_token_refused (r : TargetRepo) (tok : String) (rest : List String)
    (h1 : tok ≠ "-h") (h2 : tok ≠ "--help") ... (h9 : tok ≠ "abstract") : ...
```

**Well-formed (quantified over the derived single source of truth):**
```lean
theorem cli_unknown_leading_token_refused (r : TargetRepo) (tok : String) (rest : List String)
    (h : tok ∉ allKnownLeadingTokens) :
    ∃ e, parseArgs r (tok :: rest) = .error e
```
paired with kernel completeness proofs (`∀ c, c ∈ allSubcommands`, `∀ f, f ∈ allGlobalFlags`) so adding a constructor automatically updates the theorem without touching a single hypothesis.

### 3.3 No 1-line re-export wrapper files and no `cases; rfl` restatements

- **Prove each theorem once, in the module that owns the definition.** Do not maintain a separate `Proofs/` file full of 1-line aliases (`theorem foo := Bar.foo`) that duplicate names without adding proof content. Reserve cross-module proof files strictly for genuinely cross-cutting theorems (e.g., end-to-end machine invariants spanning multiple modules).
- **Do not write theorems that merely `cases` a small `match` with `rfl`.** If `step` has a 4-arm `match` mapping error outcomes to `.done (.refused _)`, a 15-line theorem with 8 unused parameters proving `outcome ≠ .ok → ∃ r, step ... = .done (.refused r)` by `cases outcome <;> exact ⟨_, rfl⟩` adds maintenance noise without checking anything non-trivial. Let the closed sum and exhaustive `match` carry single-step dispatch; spend theorems on multi-step trace properties, round-trips, conservation, and acyclicity.

### 3.4 Put value-wrapper combinators once on the type

Never copy-paste `private theorem prefix_append_ne_empty` across five modules. Expose a total, proof-carrying combinator (`NonEmptyText.prepend : NonEmptyText → String → NonEmptyText`) once in `Exophial5/Types/Values.lean` so callers construct validated values directly with zero local proofs.

### 3.5 Generalize accumulators and context before inducting

For tail-recursive functions or streaming decoders, state the private inductive lemma with arbitrary accumulator `acc` and trailing suffix `suf` first; the public theorem is then a 2-line specialization (`acc := []`, `suf := empty`). Never copy-paste the body of a recursive step to avoid generalizing `acc`.

---

## 4. Architecture Patterns by Verification Target

### 4.1 Binary Codecs and Parsers (`DagCbor`, `Cid`, `Sha256`, `Ulex`, `OwlFss`)

1. **Split canonicalization from raw serialization.**
   - `canonicalize : CborVal → Except EncodeError CborVal` establishes canonicality and depth bounds (`canonicalize_sound`).
   - `encodeRaw : CborVal → ByteArray` is total and simple, making `decode (encodeRaw v) = .ok v` clean to prove under `v.IsCanonical ∧ v.depth ≤ maxDecodeDepth`.
   - `encode` composes the two; `encode_ok_decode_isOk` follows in 5 lines.
2. **Prove structural rejection once over the canonical representation** (e.g., duplicate map keys refused regardless of position, non-canonical wire encodings rejected, depth overflow bounded).
3. **Follow the VGD split (Cedar pattern):** kernel proofs establish *internal soundness and round-trip consistency*; external RFC / known-answer wire vectors in `Tests/` (`INV-TEST-03`) pin exact agreement with external specifications (RFC 6234 SHA-256, RFC 8949 / IPLD DAG-CBOR, CIDv1). Never try to prove external specs inside Lean, and never replace kernel round-trip proofs with unit tests.

### 4.2 Explicit State Machines (`Machine.step` and `runEvents`)

1. **Frame conditions by construction:** use `{ s with field := v }` structure updates so unchanged fields reduce definitionally (`rfl`).
2. **Uniform trace proofs via `fun_induction`:** prove safety (`Every transition preserves an invariant`), conservation, and crash-resumability (`Idempotence`) by induction over `runEvents` / `step`, factoring out small `@[simp]` step-characterization lemmas rather than threading 8 concrete state fields through a single giant theorem.
3. **Avoid proving properties already absorbed by the plan type:** if two modes (`dryRun` and `commit`) both consume the output of one pure function `computeAbstractPlan`, prove the trace behavior of `applyAbstractPlan` on `.unchanged` / `.changed` directly (clean 5-line lemma) instead of repeating the full `step` state signature twice.

### 4.3 Pure Checkers and AST/CST Contraction (`AspergillusV2`)

1. **Eliminate unreachable fuel errors via real termination measures.** Use structural recursion on `Expr`/`Syntax`/`CborVal` or well-founded termination (`termination_by`) on remaining unvisited nodes or CST node count (`INV-TEMP-03`, `INV-TEMP-04`). A dead `budgetExceeded` constructor cannot be exercised by real counterexamples and forces special-case exemptions in exhaustive tests.
2. **Close finite-enum coverage loops in the kernel.** Whenever a test suite or `--help` renderer enumerates a closed sum (`ViolationTag`, `EffectTag`, `Slice0Subcommand`), prove `∀ x, x ∈ allX` and `allX.Nodup` with `by cases x <;> decide` (2 lines) right next to the enum definition.

---

## 5. Proof-Review Checklist (Red Flags)

Treat any of the following as a **definition or structuring defect to fix before merging**, not a reason to add more tactics:

- **Proof-to-code ratio > 2×** on a codec, parser, or checker module (check whether unrolled branches, raw scalars, or missing `@[simp]` lemmas are causing the blowup).
- **Zero `@[simp]` or `@[grind]` lemmas** in a file containing >50 lines of proofs.
- **Manual bit-blasting** (`Nat.eq_of_testBit_eq` with nested `by_cases h8 ... h56`) where arithmetic or a parametric loop works.
- **Repeated `have hassoc`, `ByteArray.size_append`, or `show ((k : UInt8) == j) = false from by decide`** across branches.
- **Anonymous tuple projections (`.2.2`)** or deeply nested `⟨by decide, ...⟩` proof terms on concrete values.
- **Implementation-echoing hypotheses** (copy-pasting the function's `if` condition into the theorem) or **hardcoded `≠` lists** instead of quantified membership.
- **1-line re-export wrapper theorems** or `cases; rfl` restatements of trivial single-step matches.
- **Duplicated helper lemmas** across multiple files (e.g., `prefix_append_ne_empty` outside `Values.lean`).
- **Any non-standard axiom** in `#print axioms` (`sorryAx`, `Lean.ofReduceBool`, or custom axioms).
