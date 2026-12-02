mod policy;

use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::io;
use std::path::Path;
use std::process::Command;

fn module_path(module: &str) -> Result<String, String> {
    let mut pieces = module.split('.');
    let prefix = pieces.next();
    if !matches!(prefix, Some("D5" | "Reg"))
        || pieces.clone().next().is_none()
        || !pieces.all(|piece| {
            !piece.is_empty()
                && piece
                    .bytes()
                    .enumerate()
                    .all(|(i, byte)| policy::identifier_byte(byte, i == 0))
        })
    {
        return Err(format!(
            "expected an explicit D5/Reg dotted module: {module}"
        ));
    }
    Ok(format!("{}.lean", module.replace('.', "/")))
}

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

#[derive(Default)]
struct Pair {
    owner_selected: bool,
    mirror_selected: bool,
}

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

fn run() -> Result<(), Box<dyn Error>> {
    let mut args = std::env::args().skip(1);
    let base = args
        .next()
        .ok_or("usage: trureturing-fork-scope BASE [MODULE ...]")?;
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

fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}
