//! Direct producer inputs. The caller holds both prebuilt reader locks and
//! keeps the checkout and cache directories stable until handoff.
#![cfg(not(verus_keep_ghost))]

use crate::receipt::{Result, Snapshot};
use crate::{discovery, inventory, policy, publication, writer};
use rustix::fs::FileType;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, Permissions};
use std::io::{self, Read, Write};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};

const FORMAT: &[u8] = b"stratalint-raw-lean-report-v4\n";

// The capture has already validated the complete utility shape and order.
// Its reply would lose off-scope obligations, so use the original request.
fn obligations<'a>(
    utilities: &'a Value,
    observed: &mut Snapshot,
) -> Result<BTreeMap<&'a str, &'a Value>> {
    let mut map = BTreeMap::new();
    for row in utilities.as_array().ok_or("expected utility array")? {
        let path = row["modulePath"].as_str().ok_or("missing utility path")?;
        if map.insert(path, row).is_some() {
            return Err(format!("duplicate utility obligation: {path}").into());
        }
        let source = row["claimSourcePath"]
            .as_str()
            .ok_or("missing claim source")?;
        let mut file =
            inventory::claim_source(source).map_err(|e| format!("claim source {source}: {e}"))?;
        observed.track(Path::new(source))?;
        let mut hash = Sha256::new();
        io::copy(&mut file, &mut hash)?;
        let actual = format!("sha256:{:x}", hash.finalize());
        let expected = row["claimSourceSha256"]
            .as_str()
            .ok_or("missing claim digest")?;
        if !policy::same_fact_bytes(actual.as_bytes(), expected.as_bytes()) {
            return Err(format!("stale authoritative claim source: {path}").into());
        }
    }
    observed.unchanged()?;
    Ok(map)
}

pub(super) fn directory(path: &Path) -> Result<()> {
    match fs::create_dir(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists && path.symlink_metadata()?.is_dir() => {
            Ok(())
        }
        Err(e) => Err(format!("cache directory {}: {e}", path.display()).into()),
    }
}

// Preserve the inode and timestamps of an equal file. Replace changed
// files by name so a restored hard link keeps its original contents.
pub(super) fn install(path: &Path, bytes: &[u8], identities: &BTreeSet<(u64, u64)>) -> Result<()> {
    let mut prior = Vec::new();
    let current = match path.symlink_metadata() {
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => return Err(e.into()),
        Ok(m) if !m.is_file() => {
            return Err(format!("expected regular cache file: {}", path.display()).into())
        }
        Ok(m) => {
            if identities.contains(&(m.dev(), m.ino())) {
                return Err(
                    format!("cache file aliases a producer input: {}", path.display()).into(),
                );
            }
            writer::read_scope(path)?
                .take(bytes.len() as u64 + 1)
                .read_to_end(&mut prior)?;
            Some(prior.as_slice())
        }
    };
    if policy::replace_input(current, bytes) {
        let mut tmp = tempfile::Builder::new()
            .permissions(Permissions::from_mode(0o666))
            .tempfile_in(path.parent().ok_or("missing cache directory")?)?;
        tmp.write_all(bytes)?;
        tmp.persist(path).map_err(|e| e.error)?;
    }
    Ok(())
}

pub(super) struct Input {
    pub name: String,
    pub source: String,
    pub claim: Option<String>,
}

pub(super) fn prepare(
    scope: &Value,
    utilities: &Value,
    wanted: Option<&BTreeSet<String>>,
    observed: &mut Snapshot,
) -> Result<Vec<Input>> {
    let claims = obligations(utilities, observed)?;
    let host = std::env::current_dir()?.canonicalize()?;
    let base = host.join(".lake/build/lean-inspector");
    let mut dirs = vec![host.join(".lake"), host.join(".lake/build"), base.clone()];
    if wanted.is_none_or(|set| !set.is_empty()) {
        dirs.push(base.join("inputs"));
    }
    inventory::check_outputs(&host, &dirs, FileType::Directory, || {
        publication::folds_case(&host)
    })?;
    for path in &dirs {
        directory(path)?;
    }
    materialize(
        &host,
        &base.canonicalize()?,
        scope,
        &claims,
        wanted,
        observed,
    )
}

// Globs see the spelling stored on disk, including existing upper-case
// aliases on a case-insensitive volume. Check those and missing outputs.
pub(super) fn destinations(host: &Path, base: &Path, paths: &mut Vec<PathBuf>) -> Result<()> {
    let mut aliases = Vec::new();
    for path in paths.iter() {
        if path.symlink_metadata().is_ok_and(|m| m.is_file()) {
            let actual = path.canonicalize()?;
            if actual != *path {
                aliases.push(actual);
            }
        }
    }
    paths.extend(aliases);
    inventory::check_outputs(host, paths, FileType::RegularFile, || {
        publication::folds_case(base)
    })?;
    Ok(())
}

fn materialize(
    host: &Path,
    base: &Path,
    scope: &Value,
    claims: &BTreeMap<&str, &Value>,
    wanted: Option<&BTreeSet<String>>,
    observed: &mut Snapshot,
) -> Result<Vec<Input>> {
    // Even a missing leaf will be enumerated through the physical
    // directory spelling (for example INPUTS on a case-folding volume).
    let mut dir = base.join("inputs");
    if wanted.is_none_or(|set| !set.is_empty()) {
        dir = dir.canonicalize()?;
    }
    let mut modules = Vec::new();
    let mut paths = Vec::new();
    for row in scope["modules"].as_array().ok_or("missing scope members")? {
        let name = row["module"].as_str().ok_or("missing module name")?;
        if wanted.is_some_and(|set| !set.contains(name)) {
            continue;
        }
        let source = row["source_path"].as_str().ok_or("missing module source")?;
        let claim = claims.get(source).and_then(|u| u["claimModule"].as_str());
        modules.push(Input {
            name: name.to_owned(),
            source: source.to_owned(),
            claim: claim.map(str::to_owned),
        });
        paths.push(dir.join(format!("{name}.json")));
    }
    let format = base.join("report-format");
    paths.push(format.clone());
    destinations(host, base, &mut paths)?;
    let identities = observed.identities().collect();
    for (module, output) in modules.iter().zip(&paths) {
        let path = module.source.as_str();
        let document = match claims.get(path) {
            Some(u) => json!({"source_path":path, "utilities":[u], "claims":[u["claimModule"]]}),
            None => json!({"source_path":path, "utilities":[], "claims":[]}),
        };
        let mut data = Vec::new();
        discovery::line(&mut data, &document)?;
        install(output, &data, &identities)?;
    }
    install(&format, FORMAT, &identities)?;
    // Replacing a later name can change ctime on an earlier, unchanged
    // hard link. Observe the finished set before any compiler reads.
    for path in paths.iter().take(modules.len() + 1) {
        observed.track(path)?;
    }
    observed.unchanged()?;
    Ok(modules)
}

#[cfg(test)]
#[test]
fn an_explicit_empty_subset_still_installs_the_format() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let host = dir.path().canonicalize()?;
    let empty = json!({"include":[],"exclude":[]});
    let registration = json!({"schema_version":1,"report_modules":empty,"inspector_sources":empty,
        "config_inputs":empty,"producer_scopes":{"lean-report":empty,"scribe-content":empty}});
    fs::write(host.join(inventory::DECLARATION), registration.to_string())?;
    materialize(
        &host,
        &host,
        &json!({"modules":[{"module":"A"}]}),
        &BTreeMap::new(),
        Some(&BTreeSet::new()),
        &mut Snapshot::default(),
    )?;
    assert!(!dir.path().join("inputs").exists());
    assert_eq!(fs::read(dir.path().join("report-format"))?, FORMAT);
    Ok(())
}
