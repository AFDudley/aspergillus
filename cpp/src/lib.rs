//! The Aspergillus C++ gate's functional core.
//!
//! Pure AST analysis over C++20/23 and UE5/Verse C++ source strings using
//! `ast-grep-language::SupportLang::Cpp` (tree-sitter-cpp). Zero filesystem
//! or process IO appears here.

use std::collections::HashSet;

use ast_grep_core::Node;
use ast_grep_language::{LanguageExt, SupportLang};

pub mod core_declaration;

const MAX_FUNCTION_LINES: usize = 60;

const IMPURE_HEADERS: &[&str] = &[
    "<iostream>",
    "<fstream>",
    "<cstdio>",
    "<filesystem>",
    "<chrono>",
    "<random>",
    "<cstdlib>",
];

const IMPURE_CALLS: &[&str] = &[
    "std::cout",
    "std::cerr",
    "std::cin",
    "std::system",
    "printf(",
    "fprintf(",
    "fopen(",
    "std::fopen(",
    "std::rand(",
    "rand(",
    "system_clock::now",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finding {
    pub path: String,
    pub line: usize,
    pub rule_id: String,
    pub detail: String,
    pub blocking: bool,
}

impl Finding {
    pub fn render(&self) -> String {
        format!("{}:{}: {} — {}", self.path, self.line, self.rule_id, self.detail)
    }
}

pub fn exit_status(findings: &[Finding]) -> u8 {
    u8::from(findings.iter().any(|f| f.blocking))
}

fn node_line<D: ast_grep_core::Doc>(node: &Node<'_, D>) -> usize {
    node.start_pos().line().saturating_add(1)
}

fn node_line_span<D: ast_grep_core::Doc>(node: &Node<'_, D>) -> usize {
    node.end_pos()
        .line()
        .saturating_sub(node.start_pos().line())
        .saturating_add(1)
}

fn contains_any(haystack: &str, needles: &[&'static str]) -> Option<&'static str> {
    needles.iter().copied().find(|n| haystack.contains(n))
}

fn check_functions<D: ast_grep_core::Doc>(
    root: &Node<'_, D>,
    path: &str,
    is_core: bool,
    out: &mut Vec<Finding>,
) {
    for func in root.find_all(ast_grep_core::matcher::KindMatcher::new(
        "function_definition",
        SupportLang::Cpp,
    )) {
        let line = node_line(&func);
        let span = node_line_span(&func);
        let text = func.text();
        if span > MAX_FUNCTION_LINES {
            out.push(Finding {
                path: path.to_string(),
                line,
                rule_id: "ASP201".to_string(),
                detail: format!("function has {span} lines (max {MAX_FUNCTION_LINES})"),
                blocking: true,
            });
        }
        if is_core {
            if let Some(tok) = contains_any(&text, IMPURE_CALLS) {
                out.push(Finding {
                    path: path.to_string(),
                    line,
                    rule_id: "ASP205".to_string(),
                    detail: format!("impure call `{tok}` forbidden in core"),
                    blocking: true,
                });
            }
            if text.contains("std::optional<") && text.starts_with("std::optional<") {
                out.push(Finding {
                    path: path.to_string(),
                    line,
                    rule_id: "ASP302".to_string(),
                    detail: "std::optional return forbidden in core; use std::expected or named absence"
                        .to_string(),
                    blocking: false,
                });
            }
        } else {
            let has_io = contains_any(&text, IMPURE_CALLS).is_some();
            if has_io && span > 5 {
                let guards = text.matches("assert(").count()
                    + text.matches("check(").count()
                    + text.matches("ensure(").count()
                    + text.matches("std::unexpected(").count()
                    + text.matches("if (").count()
                    + text.matches("if(").count();
                if guards < 2 {
                    out.push(Finding {
                        path: path.to_string(),
                        line,
                        rule_id: "ASP202".to_string(),
                        detail: "shell IO function has fewer than 2 guards/assertions".to_string(),
                        blocking: true,
                    });
                }
                let branches = text.matches("if (").count()
                    + text.matches("if(").count()
                    + text.matches("switch (").count()
                    + text.matches("switch(").count();
                if branches > 3 {
                    out.push(Finding {
                        path: path.to_string(),
                        line,
                        rule_id: "ASP206".to_string(),
                        detail: format!("shell IO function mixes IO with {branches} logic branches"),
                        blocking: true,
                    });
                }
            }
        }
        check_validate_not_parse(&text, path, line, out);
    }
}

fn check_validate_not_parse(text: &str, path: &str, line: usize, out: &mut Vec<Finding>) {
    let first_line = text.lines().next().unwrap_or("");
    let returns_bool = first_line.trim_start().starts_with("bool ");
    let is_validate_verb = ["is_", "has_", "validate_", "check_", "verify_"]
        .iter()
        .any(|v| first_line.contains(v));
    let takes_raw = first_line.contains("std::string_view")
        || first_line.contains("std::string")
        || first_line.contains("const char*");
    if returns_bool && is_validate_verb && takes_raw && !text.contains("// asp-fsm: boundary-parse")
    {
        out.push(Finding {
            path: path.to_string(),
            line,
            rule_id: "ASP416".to_string(),
            detail: "validate-not-parse: raw string reduced to bool instead of parsed domain type"
                .to_string(),
            blocking: false,
        });
    }
}

fn check_unbounded_loops<D: ast_grep_core::Doc>(
    root: &Node<'_, D>,
    path: &str,
    out: &mut Vec<Finding>,
) {
    for kind in ["while_statement", "for_statement"] {
        for lp in root.find_all(ast_grep_core::matcher::KindMatcher::new(
            kind,
            SupportLang::Cpp,
        )) {
            let text = lp.text();
            let compact: String = text.chars().filter(|c| !c.is_whitespace()).collect();
            let infinite_hdr = compact.starts_with("while(true)")
                || compact.starts_with("while(1)")
                || compact.starts_with("for(;;)");
            if infinite_hdr && !text.contains("break;") && !text.contains("return") {
                out.push(Finding {
                    path: path.to_string(),
                    line: node_line(&lp),
                    rule_id: "ASP204".to_string(),
                    detail: "unbounded loop without break or return".to_string(),
                    blocking: true,
                });
            }
        }
    }
}

fn check_exceptions_and_switches<D: ast_grep_core::Doc>(
    root: &Node<'_, D>,
    path: &str,
    is_core: bool,
    out: &mut Vec<Finding>,
) {
    if is_core {
        for thr in root.find_all(ast_grep_core::matcher::KindMatcher::new(
            "throw_statement",
            SupportLang::Cpp,
        )) {
            out.push(Finding {
                path: path.to_string(),
                line: node_line(&thr),
                rule_id: "ASP301".to_string(),
                detail: "throw forbidden in core; return std::expected / TValueOrError".to_string(),
                blocking: true,
            });
        }
    }
    for cat in root.find_all(ast_grep_core::matcher::KindMatcher::new(
        "catch_clause",
        SupportLang::Cpp,
    )) {
        let compact: String = cat.text().chars().filter(|c| !c.is_whitespace()).collect();
        if compact.starts_with("catch(...)") {
            out.push(Finding {
                path: path.to_string(),
                line: node_line(&cat),
                rule_id: "ASP303".to_string(),
                detail: "catch (...) swallows errors without evidence".to_string(),
                blocking: true,
            });
        }
    }
    for sw in root.find_all(ast_grep_core::matcher::KindMatcher::new(
        "switch_statement",
        SupportLang::Cpp,
    )) {
        let mut seen_bodies: HashSet<String> = HashSet::new();
        for case_node in sw.find_all(ast_grep_core::matcher::KindMatcher::new(
            "case_statement",
            SupportLang::Cpp,
        )) {
            let txt = case_node.text();
            let trimmed = txt.trim_start();
            if trimmed.starts_with("default:") {
                out.push(Finding {
                    path: path.to_string(),
                    line: node_line(&case_node),
                    rule_id: "ASP413".to_string(),
                    detail: "default: wildcard in switch defeats -Wswitch-enum exhaustiveness"
                        .to_string(),
                    blocking: true,
                });
            } else if let Some((_, body)) = trimmed.split_once(':') {
                let norm: String = body.chars().filter(|c| !c.is_whitespace()).collect();
                if norm.len() > 8 && !seen_bodies.insert(norm) {
                    out.push(Finding {
                        path: path.to_string(),
                        line: node_line(&case_node),
                        rule_id: "ASP411".to_string(),
                        detail: "redundant identical case body in switch".to_string(),
                        blocking: false,
                    });
                }
            }
        }
    }
}

fn check_top_level_globals_and_includes<D: ast_grep_core::Doc>(
    root: &Node<'_, D>,
    source: &str,
    path: &str,
    is_core: bool,
    out: &mut Vec<Finding>,
) {
    if is_core {
        for (idx, line) in source.lines().enumerate() {
            let trimmed = line.trim();
            if trimmed.starts_with("#include") {
                if let Some(hdr) = contains_any(trimmed, IMPURE_HEADERS) {
                    out.push(Finding {
                        path: path.to_string(),
                        line: idx + 1,
                        rule_id: "ASP205".to_string(),
                        detail: format!("impure header {hdr} forbidden in core"),
                        blocking: true,
                    });
                }
            }
        }
    }
    for child in root.children() {
        if child.kind() == "declaration" {
            let txt = child.text();
            let trimmed = txt.trim();
            let is_const = trimmed.contains("const ")
                || trimmed.contains("constexpr ")
                || trimmed.contains("consteval ");
            let is_fn_proto = trimmed.contains('(') && trimmed.ends_with(");");
            if !is_const && !is_fn_proto && !trimmed.starts_with("using ") && !trimmed.starts_with("typedef ") {
                out.push(Finding {
                    path: path.to_string(),
                    line: node_line(&child),
                    rule_id: "ASP203".to_string(),
                    detail: "non-const global mutable variable forbidden".to_string(),
                    blocking: true,
                });
            }
        }
    }
}

pub fn analyze_cpp_source(path: &str, source: &str, is_core: bool) -> Vec<Finding> {
    let grep = SupportLang::Cpp.ast_grep(source);
    let root = grep.root();
    let mut findings = Vec::new();
    check_top_level_globals_and_includes(&root, source, path, is_core, &mut findings);
    check_functions(&root, path, is_core, &mut findings);
    check_unbounded_loops(&root, path, &mut findings);
    check_exceptions_and_switches(&root, path, is_core, &mut findings);
    findings.sort_by(|a, b| a.line.cmp(&b.line).then_with(|| a.rule_id.cmp(&b.rule_id)));
    findings
}

#[cfg(test)]
mod tests {
    use super::*;

    fn has_rule(findings: &[Finding], id: &str) -> bool {
        findings.iter().any(|f| f.rule_id == id)
    }

    #[test]
    fn clean_pure_core_cpp_has_zero_findings() {
        let src = "constexpr int MAX_SLOTS = 16;\nint add_one(int x) { return x + 1; }\n";
        assert_eq!(analyze_cpp_source("core/math.cpp", src, true), Vec::new());
    }

    #[test]
    fn asp201_flags_function_over_60_lines() {
        let body = "  x += 1;\n".repeat(62);
        let src = format!("int f(int x) {{\n{body}  return x;\n}}\n");
        assert!(has_rule(&analyze_cpp_source("core/long.cpp", &src, true), "ASP201"));
    }

    #[test]
    fn asp203_flags_non_const_global_but_allows_constexpr() {
        let bad = "int g_counter = 0;\n";
        let good = "constexpr int G_LIMIT = 16;\n";
        assert!(has_rule(&analyze_cpp_source("core/g.cpp", bad, true), "ASP203"));
        assert!(!has_rule(&analyze_cpp_source("core/g.cpp", good, true), "ASP203"));
    }

    #[test]
    fn asp204_flags_unbounded_while_true_without_exit() {
        let bad = "void spin() { while (true) { int x = 1; } }\n";
        let good = "void ok() { while (true) { break; } }\n";
        assert!(has_rule(&analyze_cpp_source("core/loop.cpp", bad, true), "ASP204"));
        assert!(!has_rule(&analyze_cpp_source("core/loop.cpp", good, true), "ASP204"));
    }

    #[test]
    fn asp205_and_asp206_enforce_core_purity_and_shell_separation() {
        let bad_core = "#include <iostream>\nvoid f() { std::cout << 1; }\n";
        assert!(has_rule(&analyze_cpp_source("core/io.cpp", bad_core, true), "ASP205"));

        let bad_shell = "void run(int a, int b, int c, int d) {\n  std::cout << a;\n  if (a) {}\n  if (b) {}\n  if (c) {}\n  if (d) {}\n}\n";
        assert!(has_rule(&analyze_cpp_source("shell/s.cpp", bad_shell, false), "ASP206"));
    }

    #[test]
    fn asp301_asp302_asp303_catch_throw_optional_and_catch_all() {
        let src = "std::optional<int> f(int x) { try { throw 1; } catch (...) { return {}; } }\n";
        let fs = analyze_cpp_source("core/err.cpp", src, true);
        assert!(has_rule(&fs, "ASP301"));
        assert!(has_rule(&fs, "ASP302"));
        assert!(has_rule(&fs, "ASP303"));
    }

    #[test]
    fn asp411_asp413_asp416_catch_fsm_and_validate_not_parse() {
        let src = "int sw(int s) {\n  switch (s) {\n    case 1: return 100 + 200;\n    case 2: return 100 + 200;\n    default: return 0;\n  }\n}\nbool validate_name(std::string_view s) { return !s.empty(); }\n";
        let fs = analyze_cpp_source("core/fsm.cpp", src, true);
        assert!(has_rule(&fs, "ASP411"));
        assert!(has_rule(&fs, "ASP413"));
        assert!(has_rule(&fs, "ASP416"));
    }
}
