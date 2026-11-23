# aspergillus/cpp

NASA-grade static gate for C++20/23 and UE5/Verse C++ shims, built on
`ast-grep-core` + `SupportLang::Cpp` (mirroring `aspergillus/rust/`) alongside
a reference `.clang-tidy` configuration.

## Configuration (`aspergillus.toml`)

```toml
core_paths = ["core/**"]
```

## Usage

```bash
cargo run --manifest-path cpp/Cargo.toml -- /path/to/workspace
```

Every finding renders in canonical Aspergillus format (`path:line: ASPnnn`).
Exit code `0` with zero blocking findings; `1` otherwise.
