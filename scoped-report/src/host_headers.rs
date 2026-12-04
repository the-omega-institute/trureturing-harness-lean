//! Read project imports for the host-source Omega preflight.
use super::{Result, git, lines0, omega_interface, policy};
use serde::Deserialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{Seek, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

type Graph = BTreeMap<String, BTreeSet<String>>;

fn sources(root: &Path) -> Result<BTreeMap<String, PathBuf>> {
    let mut modules = omega_interface::host_sources(root)?;
    let listed = git(
        root,
        &[
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            "D5",
            "Reg",
            "Trureturing.lean",
            "src",
        ],
    )?;
    let mut files = lines0(&listed)?;
    files.dedup();
    for file in files {
        let path = Path::new(file);
        if path.file_name().is_some_and(|name| name == "lakefile.lean")
            || !root.join(path).is_file()
        {
            continue;
        }
        let relative = path.strip_prefix("src").unwrap_or(path).with_extension("");
        let name = relative
            .to_str()
            .ok_or("invalid Lean source path")?
            .replace('/', ".");
        if !matches!(
            name.split('.').next(),
            Some("D5" | "Reg" | "Trureturing" | "LeanInformationAuditInterface")
        ) {
            continue;
        }
        if modules.insert(name.clone(), path.to_owned()).is_some() {
            return Err(format!("ambiguous module ownership: {name}").into());
        }
    }
    Ok(modules)
}

#[derive(Deserialize)]
struct Response {
    imports: Vec<Header>,
}
#[derive(Deserialize)]
struct Header {
    errors: Vec<Value>,
    result: Option<Parsed>,
}
#[derive(Deserialize)]
struct Parsed {
    imports: Vec<Import>,
}
#[derive(Deserialize)]
struct Import {
    module: String,
}

fn graph(names: impl ExactSizeIterator<Item = String>, rows: Vec<Header>) -> Result<Graph> {
    let errors: Vec<usize> = rows.iter().map(|row| row.errors.len()).collect();
    if !policy::complete_headers(names.len(), &errors) {
        if names.len() != rows.len() {
            return Err(format!(
                "expected {} Lean module headers, got {}",
                names.len(),
                rows.len()
            )
            .into());
        }
        for (name, row) in names.zip(rows) {
            if !row.errors.is_empty() {
                return Err(
                    format!("invalid Lean module header for {name}: {:?}", row.errors).into(),
                );
            }
        }
        unreachable!("incomplete header batch requires a mismatched count or a parser error");
    }
    names
        .zip(rows)
        .map(|(name, row)| {
            let parsed = row
                .result
                .ok_or_else(|| format!("missing Lean parser result for {name}"))?;
            Ok((
                name,
                parsed.imports.into_iter().map(|item| item.module).collect(),
            ))
        })
        .collect()
}

pub fn read(root: &Path) -> Result<Graph> {
    let modules = sources(root)?;
    // A regular input file allows the parser to emit output as it reads even a large workspace.
    let mut input = tempfile::tempfile()?;
    for path in modules.values() {
        let path = path.to_str().ok_or("invalid Lean source path")?;
        if path.contains(['\n', '\r']) {
            return Err(format!(
                "source path cannot be passed to the Lean header parser: {path:?}"
            )
            .into());
        }
        writeln!(input, "{path}")?;
    }
    input.rewind()?;
    let parsed = Command::new("lean")
        .current_dir(root)
        .args(["--deps-json", "--stdin"])
        .stdin(input)
        .output()?;
    if !parsed.status.success() {
        return Err(format!(
            "Lean header parser failed ({}): {}",
            parsed.status,
            String::from_utf8_lossy(&parsed.stderr)
        )
        .into());
    }
    graph(
        modules.into_keys(),
        serde_json::from_slice::<Response>(&parsed.stdout)?.imports,
    )
}
