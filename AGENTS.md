# Agent context (`aspergillus` v2 — Pure Lean 4.35.0)

This branch (`v2`) is the standalone `AspergillusV2` Lean 4.35.0 repository unifying
`aspergillus`, `AspergillusV2`, `lean-temper`, and `lean-mend` under one pure core.

## Mandatory reading before editing

- Architecture & roadmap: `docs/roadmap.md`
- Idiomatic Lean 4 rules: `docs/writing-lean.md`
- Software proof discipline: `docs/writing-proofs.md`
- Deterministic mutation check: `docs/the-mutation-check.md`
- Exophial doctrine: `.claude/doctrine/codebase.md`, `.claude/doctrine/worker.md`, `.claude/doctrine/testing.md`, `.claude/doctrine/principal.md`

## Non-negotiable invariants

- Pure core (`AspergillusV2`): zero `IO`, zero `Lean.Json`, zero `partial`, zero `sorry`, zero `unsafe`, zero raw primitives in domain `structure`/`inductive` fields outside `AspergillusV2.Types.Values`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- Shell (`AspergillusV2Shell`, `Main`): all `IO.Process.*` confined strictly to `AspergillusV2Shell.ExternalTool`; zero `pathExists`, zero `!`/`getD`/`panic*` escape hatches.
- Build options: `autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`.
- Verification: `lake build`, `lake exe aspergillus_tests`, and `lake exe aspergillus --json check .` must all exit `0`.
