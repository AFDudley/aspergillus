# Writing Lean in `exophial5`

> *"Exophial is a logic system for generating proven code from human utterances."*

How Lean 4.35.0 is written in this repository. This guide pairs with
`docs/process.md` (the methodology), `docs/DESIGN.md` (FCIS composition),
`docs/implementation.md` (architecture), and `docs/the-bootstrap.md` (Stage-0
bootstrap).

**Primary authority:** David Thrane Christiansen, *Functional Programming in
Lean* (official Lean 4 book, `lean-lang.org/functional_programming_in_lean/`),
complemented by *The Lean Language Reference*, *Theorem Proving in Lean 4*, and
Lean core's `doc/std/style.md` and `doc/std/naming.md`.

Every line of Stage-0 Lean is hand-written to serve as the known-good target
that Stage 1's `abstract` recovers and `refine` reproduces
(`docs/the-bootstrap.md`). Write idiomatic functional Lean directly rather than
writing imperative code and trying to patch it with custom lint rules.

---

## 0. Compiler Strictness First

Rely on Lean 4's built-in elaborator and linters before writing any custom
checker (`lakefile.toml`):

```toml
[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
warningAsError = true
```

Keep `Exophial5` and `AspergillusV2` pure stdlib-only (zero external Lake
packages in Slice 0). Never silence compiler warnings with pragmas or escape
hatches; fix the code.

---

## 1. Structures, Smart Constructors, and Record Updates

*Sources: Functional Programming in Lean Ch. 1.4 ("Structures") & Ch. 8.3;
Borgida, Mylopoulos & Reiter (1995) on frame conditions; `doc/std/style.md`.*

- **Put value-decidable invariants inside the type.** Atomic domain leaves in
  `*.Types.Values` are single-constructor `structure`s with `private mk ::`
  pairing a raw carrier with a `Prop` proof field (`NonEmptyText`,
  `Sha256Digest`, `GitCommitHash`, `PosNat`). Outside `*.Types.Values`, domain
  `structure`s and `inductive` constructors compose closed domain types only —
  zero raw `String`, `Nat`, `Bool`, or `Option` fields.
- **Use `{ s with field := v }` structure updates.** Frame conditions stay
  definitional (unchanged fields reduce by `rfl`) instead of requiring manual
  preservation lemmas across every field.
- **Derive standard type classes.** Put `deriving Repr, BEq, DecidableEq` (and
  `Ord` / `Hashable` where keyed) on closed domain types rather than hand-coding
  equality helpers.

```lean
structure TargetRepo where
  path : CanonicalGitRoot
  deriving Repr, BEq, DecidableEq

-- Frame-preserving update: `r'.path` is definitionally `newPath`.
def retarget (r : TargetRepo) (newPath : CanonicalGitRoot) : TargetRepo :=
  { r with path := newPath }
```

---

## 2. Closed Inductive Sums and Exhaustive Pattern Matching

*Sources: Functional Programming in Lean Ch. 1.5 ("Datatypes and Patterns");
`docs/process.md` Strata 2 & 5.*

- **One constructor per legal configuration or failure mode.** Use named absence
  sums (`MissingLkbArtifact`) and closed refusal sums (`Refusal`,
  `CliParseError`) instead of `Option` or `Except String`.
- **Match exhaustively with zero catch-all wildcards.** Never write `| _ => ...`
  over a domain state, command, effect, or refusal sum, and avoid `if`/`else`
  boolean chains that hide sum structure from the elaborator. Adding a new
  constructor must force the compiler to flag every consumer.
- **Derive surface metadata from the sum type.** `--help` text and CLI parsing
  share one closed `CliCommand` declaration; never maintain a second parallel
  `List (String × String)` table that can drift.
- **Delete unreferenced declarations.** Every domain type declared in a slice
  must be wired into live code (`docs/process.md`, Bowen & Hinchey 1995).

---

## 3. Standard Library Collections and Safe Indexing

*Sources: Functional Programming in Lean Ch. 4 & Ch. 8 ("Programming, Proving,
and Performance"); Lean 4.35 stdlib.*

- **Use keyed maps and sets when uniqueness or membership is an invariant.**
  Lean 4.35 stdlib ships `Std.TreeMap`, `Std.HashMap`, and `Std.HashSet` with
  zero external dependencies. Prefer them over `List` association lists,
  post-hoc deduplication, or `O(n²)` `visited.contains` scans.
- **Use proof-carrying indexing (`arr[i]`, `Fin n`) — zero `!` escape hatches.**
  Never write `get!`, `head!`, `tail!`, `Option.get!`, or `panic!`. Thread the
  bounds proof `h : i < arr.size` or pattern-match on the constructor directly.

```lean
def headOrRefusal (xs : List α) (r : Refusal) : Except Refusal α :=
  match xs with
  | x :: _ => .ok x
  | []     => .error r
```

---

## 4. Structural and Well-Founded Recursion — Zero Arbitrary Fuel

*Sources: Functional Programming in Lean Ch. 8.2–8.3 ("Tail Recursion",
"Proving Termination"); The Lean Language Reference ("Recursive Definitions").*

- **Recurse structurally over inductive terms.** Walking `Expr`, `CborVal`,
  `List`, or `Syntax` is structurally decreasing — never introduce magic
  `fuel : Nat` counters (`64`, `256`, `2048`) to traverse finite syntax trees.
- **Prove termination for non-structural loops.** Byte-stream parsers and
  bounded graph traversals use `termination_by` (and `decreasing_by` where
  needed) on a real decreasing measure such as `bytes.size - pos` or remaining
  unvisited nodes. Arbitrary fuel either fails open or introduces spurious
  hardcoded limits.
- **Keep pure core total.** `partial` is forbidden in `Exophial5` and
  `AspergillusV2`.

---

## 5. Type Classes, `Except`, `Applicative`, and Monad Transformers

*Sources: Functional Programming in Lean Ch. 4 ("Overloading and Type Classes"),
Ch. 5 ("Monads"), Ch. 7 ("Monad Transformers").*

- **Compose pure fallible computations with `Except Refusal` and `do`-notation.**
  Use `←` (bind), `<$>` / `<*>` (`Functor` / `Applicative`), and `Except.mapError`
  instead of nested `match ... | .error e => ... | .ok x => ...` pyramids.
- **Compose shell workflows with monad transformers.** In `Exophial5Shell`, use
  a single effect stack such as `ReaderT TargetRepo (ExceptT Refusal IO)` and
  translate `.error r` to stderr + exit code **once** at the top-level CLI
  entrypoint (`Main` / `Trampoline.run`).
- **Prefer pure combinators over `let mut` + `for`.** Use `List.map`,
  `List.filterMap`, `List.foldl`, and `List.mapM` / `List.flatMapM` instead of
  mutating local accumulators across imperative loops. Reserve `let mut` strictly
  for shell I/O where a pure fold would obscure control flow.

```lean
abbrev ShellM := ReaderT TargetRepo (ExceptT Refusal IO)

def loadVerifiedHead : ShellM Block := do
  let cid ← readOntologyHead
  blockStoreGet cid
```

---

## 6. Shell Edge Parsing and Serialization — Zero String Hacks

*Sources: Functional Programming in Lean Ch. 4; Alexis King (2019), "Parse,
don't validate"; `docs/process.md` Stratum 4; `docs/DESIGN.md` §11.*

- **Use `Lean.Json` (`Json.parse`, `FromJson`, `ToJson`, `Json.mkObj`) strictly
  at the `Exophial5Shell` edge.** Never hand-parse JSON with `String.splitOn`,
  and never hand-build JSON by string-interpolating escaped fields.
- **Parse once at ingress into closed domain types.** Parse `.exophial/ontology.cid`
  into `Cid` (`Cid.parse`) and verify blocks through `Block.verify`; parse
  `~/.exophial/host.json` via `FromJson` into a closed `HostConfig` (failing
  closed on malformed JSON rather than returning `none`).
- **Propagate every failure — zero fallbacks.** No `Option.getD` substituting a
  default on parse failure, no `catch _ => pure ()` swallowing write/read errors,
  and no returning `[]` when a subprocess (`git ls-files`, etc.) exits non-zero.

---

## 7. Pure Core vs. Imperative Shell (Explicit `Machine` and `Effect`)

*Sources: Functional Programming in Lean Ch. 2 ("Hello, World!") & Ch. 5;
Bernhardt (2012); Seemann (2017, 2020); `docs/DESIGN.md` §8–10.*

- **Pure core (`Exophial5`)** owns domain types, pure encoders/decoders, formal
  parsers, and the explicit `Machine` (`State`, `Event`, `Effect`, `Refusal`,
  total `step`). Zero `IO`, zero `Lean.Json`, zero `Lean` compiler internals.
- **Thin shell (`Exophial5Shell`)** owns the Topology-2 trampoline executing one
  atomic `Effect` at a time and feeding the parsed `Event` back to `step`.
  Domain decisions (drift comparison, idempotence, parity checks, command
  dispatch logic) live in pure functions, never inside `IO` scripts.
- **One authoritative `Lean.Environment` boundary (`AspergillusV2`).** The shell
  calls `Lean.importModules` once and passes the immutable `Lean.Environment`
  value into pure `AspergillusV2` functions.

---

## 8. Proofs, `@[simp]` APIs, and Standard Axioms

*Sources: Functional Programming in Lean Ch. 3 ("Interlude: Propositions, Proofs,
and Indexing") & Ch. 8; Theorem Proving in Lean 4; `doc/std/naming.md`.*

- **Build a small `@[simp]` lemma API around every core definition.** State the
  reading/equational lemmas right below each definition and tag them `@[simp]`.
  Downstream proofs use `simp`, `omega`, and the API — they do not `unfold` the
  definition or destructure its internal body with brittle `split` trees.
- **State universal theorems over rich types.** Never write vacuous `congrArg`
  tautologies (`a = b → f a = f b`) or fixed-input `rfl` examples masquerading
  as Stratum-3 proofs.
- **Standard axioms only.** Every theorem in `Exophial5` must depend solely on
  `propext`, `Classical.choice`, and `Quot.sound` — zero `sorry`, zero `unsafe`,
  and zero `bv_decide` / `native_decide` (which introduce `Lean.ofReduceBool`).

```lean
@[simp] theorem Block.verify_self (b : Block) :
    Block.verify b.cid b.bytes = .ok b := by
  cases b with
  | mk cid bytes verified canonical =>
    simp [Block.verify, verified, canonical]
```

---

## 9. File Layout, Naming, and Docstrings

*Sources: Lean core `doc/std/style.md` and `doc/std/naming.md`;
`docs/process.md` Stratum 0.*

- **Namespaces match file paths.** Module `Exophial5.Ipld.Cid` defines
  `namespace Exophial5.Ipld`. Mark internal helpers `private`.
- **Follow Lean core naming conventions:**
  - `UpperCamelCase`: `structure`, `inductive`, `class`, `abbrev` for types.
  - `lowerCamelCase`: functions, constructors, fields, variables.
  - `snake_case`: `theorem` names describing the conclusion (`decode_encode`,
    `verify_mismatch_refused`, `error_line_never_consistent`).
- **Keep docstrings truthful.** Only use `/-- Concept: ... -/` when the
  sentence genuinely defines the declaration immediately beneath it (1-to-1
  subject match against `glossary.md`); write concise rationale prose on all
  other declarations.

---

## 10. Stage-0 Enforcement Scope

In Stage 0 (`docs/the-bootstrap.md`), keep custom enforcement minimal so `code₀`
stays small and bootstrappable:

1. **Construction:** Lean 4.35.0 built-in compiler options/linters + Lake target
   DAG + closed domain types (plus Nix/Podman worker isolation in Slice 3).
2. **Proof:** Lean 4 kernel (`lake build`) verifying Stratum-3 theorems with
   standard axioms only.
3. **Check:**
   - Slim `AspergillusV2.TypeDoctrine` reading `Lean.Environment` directly (zero
     line-scanning regexes): pure-core `IO`/`Lean.Json` isolation, zero raw
     primitives in domain `structure`/`inductive` types, zero `sorry`/unsafe/
     non-standard axioms, and `lakefile.toml` target isolation.
   - Real `ape.exe -solo owlfsspp` + `Konclude` (`consistency`,
     `classification`, `satisfiability`).
   - `exophial5_tests` in isolated `HOME`/`XDG_STATE_HOME` scratch directories
     for real-binary E2E, RFC wire vectors, and a Stratum-5 missing-arm compiler
     check (rootless Podman worker tests land in Slice 3).
