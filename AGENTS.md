# Agent context (`aspergillus` v2 — Pure Lean 4.35.0)

This branch (`v2`) is the standalone `AspergillusV2` Lean 4.35.0 pure verifier, doctrine
checker, CST budget oracle, statement certificate, and theme extractor (`check`, `budget`,
`themes`), operated strictly under `docs/process.md`. Rewriting lives in `exophial`, never
in `aspergillus`.

## Mandatory reading BEFORE editing

1. Process & strata: `docs/process.md` (Strata 0–8, formal double loop, zero inner-loop unit tests)
2. Vocabulary authority (Stratum 0): `glossary.md`
3. Formal invariants (Stratum 1): `docs/invariants.md`
4. Architecture & roadmap: `docs/roadmap.md`
5. Idiomatic Lean 4 & software proof discipline: `docs/writing-lean.md`, `docs/writing-proofs.md`
6. Deterministic mutation check: `docs/the-mutation-check.md`
7. Exophial doctrine: `.claude/doctrine/codebase.md`, `.claude/doctrine/worker.md`, `.claude/doctrine/testing.md`, `.claude/doctrine/principal.md`

## Non-negotiable invariants

- Follow `docs/process.md` in strict rung order: **Construction → Proof → Check**.
- Pure core (`AspergillusV2`): zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`, zero arbitrary hardcoded fuel (`exprFuel := 256`), zero raw primitives in domain `structure`/`inductive` fields outside `AspergillusV2.Types.Values.*`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- Shell (`AspergillusV2Shell`, `Main`): Topology-2 thin trampoline over `AspergillusV2.Machine.Slice0`; all `IO.Process.*` confined strictly to `AspergillusV2Shell.ExternalTool`; zero `pathExists`, zero `!`/`getD`/`panic*` escape hatches.
- Formal double loop (`docs/process.md` §8.0, §8.4): zero example-based unit tests over pure core code; pure guarantees live in types and kernel proofs; `Tests/Main.lean` drives the real compiled `.lake/build/bin/aspergillus` binary end-to-end with exhaustive `ViolationTag` counterexamples, tour coverage, and shell-edge refusals.
- Verification: `lake build`, `.lake/build/bin/aspergillus --json check .`, `.lake/build/bin/aspergillus_tests`, `#print axioms`, mechanical sabotage, and independent adversarial red-team pass must all succeed.
