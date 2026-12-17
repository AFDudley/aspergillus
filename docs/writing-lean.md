# Writing Lean in `aspergillus` (`v2`)

How Lean 4.35.0 is written in `aspergillus` v2 and enforced across Lean target
repositories. This guide pairs with `docs/process.md` (the methodology),
`docs/invariants.md` (Stratum-1 invariants), `docs/writing-proofs.md`
(software-proof discipline), and `docs/the-mutation-check.md` (adversarial
mutation verification).

**Primary authority:** David Thrane Christiansen, *Functional Programming in
Lean* (official Lean 4 book, `lean-lang.org/functional_programming_in_lean/`),
complemented by *The Lean Language Reference*, *Theorem Proving in Lean 4*, and
Lean core's `doc/std/style.md` and `doc/std/naming.md`.

Write idiomatic functional Lean directly rather than writing imperative code
and trying to patch it with ad-hoc denylist rules.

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

Keep `AspergillusV2` pure with zero `IO`, zero `Lean.Json`, and zero external
Lake packages. Never silence compiler warnings with pragmas or escape hatches;
fix the code.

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
- **Keep pure core total.** `partial` is forbidden across `AspergillusV2` and
  `AspergillusV2Shell`.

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
don't validate"; `docs/process.md` Stratum 4.*

- **Use `Lean.Json` (`Json.parse`, `FromJson`, `ToJson`, `Json.mkObj`) strictly
  at the shell edge (`AspergillusV2Shell`).** Never hand-parse JSON with
  `String.splitOn`, and never hand-build JSON by string-interpolating escaped
  fields.
- **Parse once at ingress into closed domain types.** Parse CLI arguments once
  into closed `CliInvocation`, decode `lakefile.toml` strictly via Lake's own
  TOML decoders into `BuildGraphSnapshot` (`ExophialConfig` +
  `TargetBuildConfig`), and parse `~/.exophial/host.json` via `FromJson` into a
  closed `HostConfig` (failing closed on unknown keys or malformed JSON rather
  than returning `none`).
- **Propagate every failure — zero fallbacks.** No `Option.getD` substituting a
  default on parse failure, no `catch _ => pure ()` swallowing write/read errors,
  and no returning `[]` when a subprocess (`git ls-files`, `lake`, etc.) exits
  non-zero.

---

## 7. Pure Core vs. Imperative Shell (FCIS Composition Rules)

*Sources: Functional Programming in Lean Ch. 2 ("Hello, World!") & Ch. 5;
Bernhardt (2012); Seemann (2017, 2020).*

> **The One Law of FCIS Composition:** Cores compose with cores. Shells compose
> with shells. A shell may call any core. A core **never** calls any shell — not
> its own, and not another library's (`INV-ARCH-01`, `INV-ARCH-02`).

- **Pure core (`domainPure` / `inspectionPure`)** owns all domain types, formal
  parsers, theorem-anchored emitters, kernel proofs, and explicit state machines
  (`Command → Region` / `Machine` with closed `State`, `Event`, `Effect`,
  `TerminalOutcome`, total `step`). Zero `IO`, zero `Lean.Json`, zero
  side-effects.
- **Trampoline (`trampolineModule` + `exe`)** is the sole bridge from `Main.main`
  and the sole owner of OS exit codes (`IO UInt32`): parse raw OS input into a
  closed `Command`, dispatch every command branch independently through the
  pure `chartModule` `Region` / `Machine` driver (`drive`), and render the pure
  terminal outcome back to bytes and an exit code (`TypeDoctrine.checkShellRegionConfinement`).
- **Thin imperative shell (`shellLib`)** contains only stateless, atomic leaf
  effect adapters (`Effect → IO Event`) and one authorized OS/subprocess
  boundary module (`ExternalTool`) — never pure domain ADTs, public theorems,
  pure helper logic (`ModuleRoleAllowlist`), or `IO UInt32` command runners.
- **Single-pass `Lean.Environment` boundary (`LoadedRepoEnv`).** Downstream
  shells invoke `AspergillusV2Shell.Doctrine.loadRepoLeanEnvWith` once to
  verify build-graph freshness, `.trace`/`.setup.json` integrity, and kernel
  replay, then pass the verified `LoadedRepoEnv` into
  `inspectLoadedLeanEnvWith` and any repo-local checks without reloading
  `.olean`s or coupling `aspergillus` to any downstream repository.

### Legal Composition Topologies

1. **Direct Pure Core Composition:** `Core A` calls `Core B` directly in the
   same process with shared immutable domain types (zero `IO`).
2. **Lifted Effect Trampoline:** `Core A` embeds `Core B`'s pure state and lifts
   `EffectB`/`EventB` into `EffectA`/`EventA`; `Shell A` stays the sole event
   loop, timeout, and cancellation owner while `Shell B` exposes atomic
   single-step adapters only (no hidden retry loops).
3. **Cross-Language Compiled Core (C-ABI):** Foreign `Shell A` (Python, TS,
   Rust, C++) calls a compiled Lean C-ABI library through hash-verified
   generated bindings anchored in the build graph; `Core A` never duplicates
   `Core B`.
4. **Cross-Language Lean-Hosted Emitter:** A Lean `emitterLibs` pure function
   emits target code (e.g., Solidity, `#![no_std]` Rust/WASM, C FFI shims,
   Python) from a bounded target-faithful Lean IR or elaborated
   `Lean.Environment`, anchored by kernel theorems (`SurfaceDoctrine`) and
   byte-for-byte hash checks in the target repo's default build graph (never
   external regex scripts).
5. **Independent FCIS Processes:** Separate OS processes or network peers share
   only pure protocol types and round-trip-proved codecs; both shell edges parse
   once at ingress and surface transport failures as typed `Event` variants.

### Five Ownership Rules & Anti-Patterns

- **Single authoritative owner:** Every invariant and transition has one pure
  core owner; never maintain shadow client copies.
- **Trust boundary vs. in-process boundary:** Parse once at every
  process/network/FFI shell edge; never re-validate across in-process
  `Core A → Core B` calls.
- **Topmost shell owns runtime policy:** Only the topmost shell owns the event
  loop, clock, concurrency, cancellation, and OS exit codes; library shells are
  atomic leaf adapters only.
- **Closed data across core seams:** Exchange closed sum/result types
  (`Ok | Refusal`), handled exhaustively (`warningAsError = true`), never raw
  strings or JSON.
- **Pure-first composition, zero mocks:** Never inject live `IO` callbacks into
  pure core (`Shell-in-Core Injection`), hide retry loops in library shells, or
  swallow shell errors silently. Move decision logic into pure core where types
  and kernel proofs discharge it directly; verify real I/O seams with unmocked
  boundary oracles and real-binary E2E checks.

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
- **Standard axioms only.** Every theorem in `AspergillusV2` must depend solely
  on `propext`, `Classical.choice`, and `Quot.sound` — zero `sorry`, zero
  `unsafe`, and zero `bv_decide` / `native_decide` (which introduce
  `Lean.ofReduceBool`).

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

- **Namespaces match file paths.** Module `AspergillusV2.Machine.Slice0` defines
  `namespace AspergillusV2.Machine.Slice0`. Mark internal helpers `private`.
- **Follow Lean core naming conventions:**
  - `UpperCamelCase`: `structure`, `inductive`, `class`, `abbrev` for types.
  - `lowerCamelCase`: functions, constructors, fields, variables.
  - `snake_case`: `theorem` names describing the conclusion (`decode_encode`,
    `code_injective`, `contraction_terminates`).
- **Keep docstrings truthful.** Use `/-- Concept: ... -/` only when the sentence
  genuinely defines the declaration immediately beneath it (1-to-1 subject match
  against `glossary.md`), and `/-- Enforces: INV-... -/` only on the real
  declaration or theorem enforcing that `docs/invariants.md` machine-clause.

---

## 10. Enforcement Architecture (`AspergillusV2`)

Enforce invariants in strict rung order (`Construction → Proof → Check`):

1. **Construction:** Lean 4.35.0 compiler strictness (`autoImplicit = false`,
   `relaxedAutoImplicit = false`, `warningAsError = true`), Lake target DAG,
   closed domain types (`ExophialConfig`, `TargetBuildConfig`,
   `NativeBuildFlags`), and `AspergillusV2.KernelEnv` as the single pure
   `Lean.Environment` inspection substrate.
2. **Proof:** Lean 4 kernel (`lake build`) verifying Stratum-3 theorems with
   standard axioms only (`INV-LOGIC-01`).
3. **Check:**
   - `AspergillusV2` static doctrine passes over a single kernel-replayed
     `LoadedRepoEnv` (`loadExts := false`, zero regexes, zero name-suffix skip
     lists): `TypeDoctrine` (purity, primitive discipline, build-graph &
     `INV-ARCH-24` native flags, positive FCIS `Region`/exit-code confinement,
     `isStructuralAuxDecl`), `ModuleRoleAllowlist`, `ReachabilityAndLedger`
     (`Main.main` reachability + `docs/invariants.md` `Enforces:` ledger),
     `ProofQuality`, `MetaDoctrine`, `SurfaceDoctrine`, `SourceDoctrine`,
     `TestDoctrine`, plus `Contraction` and `ExprCompression` (value-subtree,
     associative/pipeline chain, and `structure` field-bundle factoring).
   - `aspergillus_tests` driving the compiled `.lake/build/bin/aspergillus`
     binary across exhaustive `ViolationTag` counterexamples (`counterexample`),
     `Machine` transition tours, and shell-edge refusals in isolated scratch
     repositories.
