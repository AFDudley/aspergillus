//! Imperative shell CLI for `aspergillus-cpp-gate`.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use aspergillus_cpp_gate::core_declaration::read_core_declaration;
use aspergillus_cpp_gate::{analyze_cpp_source, exit_status, Finding};
use walkdir::WalkDir;

fn is_cpp_file(path: &Path) -> bool {
    matches!(
        path.extension().and_then(|e| e.to_str()),
        Some("cpp" | "cc" | "cxx" | "hpp" | "hh" | "hxx" | "h")
    )
}

fn main() -> ExitCode {
    let workspace = std::env::args()
        .nth(1)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."));
    let toml_path = workspace.join("aspergillus.toml");
    let decl = match read_core_declaration(&toml_path) {
        Ok(d) => d,
        Err(msg) => {
            eprintln!("aspergillus-cpp-gate error: {msg}");
            return ExitCode::from(2);
        }
    };

    let mut all_findings: Vec<Finding> = Vec::new();
    for entry in WalkDir::new(&workspace)
        .into_iter()
        .filter_entry(|e| {
            let name = e.file_name().to_str().unwrap_or("");
            name != ".git" && name != "target" && name != "build" && name != ".worktrees"
        })
        .flatten()
    {
        if entry.file_type().is_file() && is_cpp_file(entry.path()) {
            let rel = entry.path().strip_prefix(&workspace).unwrap_or(entry.path());
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            let source = match std::fs::read_to_string(entry.path()) {
                Ok(s) => s,
                Err(err) => {
                    eprintln!("aspergillus-cpp-gate error reading {rel_str}: {err}");
                    return ExitCode::from(2);
                }
            };
            all_findings.extend(analyze_cpp_source(&rel_str, &source, decl.is_core(rel)));
        }
    }

    for f in &all_findings {
        println!("{}", f.render());
    }
    ExitCode::from(exit_status(&all_findings))
}
