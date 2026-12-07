#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod contribution;
mod policy;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use serde_json::json;
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::io;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use std::process::Command;

/// Each dotted module segment starts with an ASCII letter or underscore.
#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid ==
    (bytes.len() > 0 && forall|i: int| 0 <= i < bytes.len() ==>
        (65 <= #[trigger] bytes@[i] <= 90 || 97 <= bytes@[i] <= 122 || bytes@[i] == 95
         || (i > 0 && 48 <= bytes@[i] <= 57)))))]
fn module_segment(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(), forall|j: int| 0 <= j < i ==>
            (65 <= #[trigger] bytes@[j] <= 90 || 97 <= bytes@[j] <= 122 || bytes@[j] == 95
             || (j > 0 && 48 <= bytes@[j] <= 57)),
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        if !policy::identifier_byte(bytes[i], i == 0) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn module_path(module: &str) -> Result<String, String> {
    let mut pieces = module.split('.');
    let prefix = pieces.next();
    if !matches!(prefix, Some("D5" | "Reg"))
        || pieces.clone().next().is_none()
        || !pieces.all(|piece| module_segment(piece.as_bytes()))
    {
        return Err(format!(
            "expected an explicit D5/Reg dotted module: {module}"
        ));
    }
    Ok(format!("{}.lean", module.replace('.', "/")))
}

#[cfg(not(verus_keep_ghost))]
fn git_paths(arguments: &[&str]) -> Result<Vec<String>, Box<dyn Error>> {
    let result = Command::new("git").args(arguments).output()?;
    if !result.status.success() {
        return Err(format!(
            "git {}: {}",
            arguments[0],
            String::from_utf8_lossy(&result.stderr).trim()
        )
        .into());
    }
    Ok(String::from_utf8(result.stdout)?
        .split('\0')
        .filter(|path| !path.is_empty())
        .map(str::to_owned)
        .collect())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
struct Pair {
    owner_selected: bool,
    mirror_selected: bool,
}

#[cfg(not(verus_keep_ghost))]
fn select(base: &str, modules: &[String]) -> Result<serde_json::Value, Box<dyn Error>> {
    let mut changed: BTreeSet<_> = git_paths(&["diff", "--name-only", "-z", base, "--"])?
        .into_iter()
        .collect();
    changed.extend(git_paths(&[
        "ls-files",
        "--others",
        "--exclude-standard",
        "-z",
    ])?);
    let mut seeds = modules
        .iter()
        .map(|module| module_path(module))
        .collect::<Result<BTreeSet<_>, _>>()?;
    seeds.extend(
        changed
            .iter()
            .filter(|p| (p.starts_with("D5/") || p.starts_with("Reg/")) && p.ends_with(".lean"))
            .cloned(),
    );
    let mut roots = BTreeSet::new();
    let mut pairs: BTreeMap<String, Pair> = BTreeMap::new();
    for path in seeds {
        if let Some(owner) = path.strip_prefix("Reg/").filter(|p| p.starts_with("D5/")) {
            pairs.entry(owner.to_owned()).or_default().mirror_selected = true;
        } else if path.starts_with("D5/") {
            pairs.entry(path).or_default().owner_selected = true;
        } else {
            roots.insert(path);
        }
    }
    for (owner, pair) in pairs {
        let mirror = format!("Reg/{owner}");
        if policy::include_root(
            pair.owner_selected,
            pair.mirror_selected,
            Path::new(&owner).is_file(),
        ) {
            roots.insert(owner);
        }
        if policy::include_root(
            pair.mirror_selected,
            pair.owner_selected,
            Path::new(&mirror).is_file(),
        ) {
            roots.insert(mirror);
        }
    }
    if roots.is_empty() {
        return Err("no Lean targets; specify --module or change D5/Reg sources".into());
    }
    for path in &roots {
        if !Path::new(path).is_file() {
            return Err(
                format!("missing/deleted Lean input requires separate review: {path}").into(),
            );
        }
    }
    let mut paths = roots.clone();
    for path in roots.iter().filter(|p| p.starts_with("D5/")) {
        let scribe = format!(
            "Blueprint/{}.scribe.cs",
            path.strip_suffix(".lean").expect("selected Lean source")
        );
        if !Path::new(&scribe).is_file() {
            return Err(format!("missing Blueprint Scribe: {scribe}").into());
        }
        paths.insert(scribe);
    }
    paths.extend(changed.into_iter().filter(|p| {
        p.starts_with("Blueprint/") && (p.ends_with(".scribe.cs") || p.ends_with(".md"))
    }));
    Ok(json!({"roots": roots, "paths": paths}))
}

#[cfg(not(verus_keep_ghost))]
fn run() -> Result<(), Box<dyn Error>> {
    let mut args = std::env::args().skip(1);
    let base = args
        .next()
        .ok_or("usage: trureturing-fork-scope BASE [MODULE ...]")?;
    if base == "check" {
        return contribution::run(args).map_err(|e| format!("FORK_CHECK_FAILED: {e}").into());
    }
    if base.len() != 40
        || !base
            .bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
    {
        return Err("expected the resolved protected base commit".into());
    }
    let scope = select(&base, &args.collect::<Vec<_>>())?;
    serde_json::to_writer(io::stdout().lock(), &scope)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}

// Cargo exercises the executable's actual parser with the same accepted and
// rejected inputs that the command-boundary suite passes to the binary.
#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn command_suite() -> &'static str {
    include_str!("../../../tests/fork_scope.py")
}

#[cfg(test)]
mod admission_tests {
    use super::*;

    #[test]
    fn command_suite_exercises_parser_boundaries() {
        let suite = command_suite();
        let literal = |name: &str| {
            suite
                .lines()
                .find_map(|line| line.strip_prefix(name))
                .expect("missing CLI fixture")
        };
        let accepted: String = serde_json::from_str(literal("ACCEPTED_INPUT = ")).unwrap();
        let rejected: Vec<String> = serde_json::from_str(literal("REJECTED_INPUTS = ")).unwrap();
        let accepts = |value: &str| module_path(value).is_ok();
        assert!(accepts(&accepted), "expected acceptance of {accepted:?}");
        assert!(!rejected.is_empty());
        for value in rejected {
            assert!(!accepts(&value), "expected rejection of {value:?}");
        }
    }
}
