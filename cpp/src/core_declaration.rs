//! Reads a consumer's functional-core path declaration (`aspergillus.toml`).

use std::path::{Path, PathBuf};

use globset::{Glob, GlobSet, GlobSetBuilder};

pub struct CoreDeclaration {
    pub globset: GlobSet,
    pub source_path: PathBuf,
    pub path_count: usize,
}

impl CoreDeclaration {
    pub fn is_core(&self, relative_path: &Path) -> bool {
        self.globset.is_match(relative_path)
    }
}

pub fn read_core_declaration(path: &Path) -> Result<CoreDeclaration, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let value: toml::Value =
        toml::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    let patterns = value
        .get("core_paths")
        .and_then(toml::Value::as_array)
        .ok_or_else(|| format!("{}: missing a 'core_paths' array", path.display()))?;
    let mut builder = GlobSetBuilder::new();
    for pattern in patterns {
        let pat = pattern
            .as_str()
            .ok_or_else(|| format!("{}: a 'core_paths' entry must be a string", path.display()))?;
        let glob = Glob::new(pat).map_err(|e| format!("{}: {pat}: {e}", path.display()))?;
        builder.add(glob);
    }
    let globset = builder
        .build()
        .map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(CoreDeclaration {
        globset,
        source_path: path.to_path_buf(),
        path_count: patterns.len(),
    })
}
