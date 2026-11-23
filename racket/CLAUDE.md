# Aspergillus Racket Gate

Native `#lang typed/racket` implementation of the Aspergillus rule pack
(ASP201–206, ASP301–304, ASP401–417, plus strict Typed Racket core checks)
with zero Python or Node runtime dependencies.

## Layout

- `src/` — pure rule analyzers (`findings.rkt`, `core_declaration.rkt`, `rules.rkt`) and the CLI gate (`gate.rkt`).
- `tests/` — self-contained fail-closed test suite exercising positive and negative fixtures for every rule.

## Running

```bash
racket racket/tests/test_racket_gate.rkt
racket racket/src/gate.rkt <workspace-dir>
```
