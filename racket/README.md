# aspergillus/racket

NASA-grade static gate for `#lang typed/racket` workspaces, implemented natively
in Typed Racket using `read-syntax` source-annotated ASTs.

## Configuration (`aspergillus.toml`)

```toml
core_paths = ["core/**"]
boundary_parse_paths = ["core/parse.rkt"]
```

## Usage

```bash
racket racket/src/gate.rkt /path/to/workspace
```

Every finding renders in canonical Aspergillus format:

```text
path/to/file.rkt:42: ASP201
```

Exit code `0` when zero blocking findings exist; exit code `1` otherwise.
