# Aspergillus C++ Gate

Native Rust gate (`aspergillus-cpp-gate`) implementing the Aspergillus rule
pack (ASP201–206, ASP301–304, ASP411–416) for C++20/23 and UE5/Verse C++
engine shims, using `ast-grep-core` + `SupportLang::Cpp` and a reference
`.clang-tidy` configuration — zero Python or Node runtime dependencies.

## Layout

- `Cargo.toml` — standalone workspace crate matching `rust/Cargo.toml`'s exact crate pins.
- `configs/` — reference `.clang-tidy` configuration.
- `ast-grep-rules/` — declarative tree-shape YAML rules for C++.
- `src/` — pure C++ analyzers (`lib.rs`, `core_declaration.rs`) and CLI binary (`src/bin/aspergillus_cpp_gate.rs`).

## Running

```bash
cargo test --manifest-path cpp/Cargo.toml
cargo run --manifest-path cpp/Cargo.toml -- <workspace-dir>
```
