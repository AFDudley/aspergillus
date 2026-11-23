# racket/src

- `findings.rkt`: canonical `AspFinding` struct (`path`, `line`, `rule-id`, `detail`, `blocking?`) and renderer (`path:line: ASPnnn`).
- `core_declaration.rkt`: parses `aspergillus.toml` (`core_paths` and optional `boundary_parse_paths`).
- `rules.rkt`: pure syntax-object and source analyzers for ASP201–206, ASP301–304, ASP401–417, and `#lang typed/racket` core integrity.
- `gate.rkt`: imperative shell CLI walking a workspace and reporting findings.
