#![cfg(not(verus_keep_ghost))]

use crate::command::{git, git_with_index, supplemental_paths, tree, Result, BOUND, CONTENT};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

const LOCK: &str = "Meta/tools-release.json";
const FILEMAP: &str = "Meta/FILEMAP.toml";

pub(super) fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

pub(super) fn regular(path: &Path) -> Result<Vec<u8>> {
    if !fs::symlink_metadata(path)?.is_file() {
        return Err(format!("expected a regular file: {}", path.display()).into());
    }
    Ok(fs::read(path)?)
}

pub(super) fn absent(path: &Path) -> Result<()> {
    match fs::symlink_metadata(path) {
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(error.into()),
        Ok(_) => Err(format!("expected path to be absent: {}", path.display()).into()),
    }
}

pub(super) fn blob(repo: &str, revision: &str, path: &str, mode: &str) -> Result<Vec<u8>> {
    if !mode.starts_with("100644 blob ") && !mode.starts_with("100755 blob ") {
        return Err(format!("selected input is not a regular Git blob: {path}").into());
    }
    git(repo, &["show", &format!("{revision}:{path}")], None)
}

pub(super) fn oid(data: Vec<u8>) -> Result<String> {
    Ok(String::from_utf8(data)?.trim_end().to_string())
}

pub(super) fn matched_delta(
    repo: &str,
    base: &str,
    head: &str,
    paired_base: &str,
    paired_head: &str,
) -> Result<Vec<u8>> {
    let raw = [
        "diff-tree",
        "--no-commit-id",
        "--raw",
        "--no-abbrev",
        "--no-renames",
        "-r",
        "-z",
    ];
    let delta = |left: &str, right: &str| {
        let mut args = raw.to_vec();
        args.extend([left, right]);
        git(repo, &args, None)
    };
    let original = delta(base, head)?;
    if !crate::policy::exact_content_delta(
        original.len(),
        delta(paired_base, paired_head)? == original,
    ) {
        return Err(
            "historical paths, modes or blob identities differ after applying the overlay".into(),
        );
    }
    Ok(original)
}

pub(super) fn write_json(path: &Path, value: &Value) -> Result<()> {
    let mut file = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
    serde_json::to_writer(file.as_file_mut(), value)?;
    use std::io::Write;
    file.write_all(b"\n")?;
    file.persist(path)?;
    Ok(())
}

pub(super) fn run(
    candidate: &str,
    revision: &str,
    historical: &str,
    head: &str,
    area: &str,
    chrono: &str,
    controller: &str,
    mode: &str,
) -> Result<()> {
    let ordinary = match mode {
        "ordinary" => true,
        "reviewed" => false,
        _ => return Err("unknown comparison selection mode".into()),
    };
    let area = fs::canonicalize(area)?;
    let current = tree(candidate, revision)?;
    let old = tree(historical, head)?;
    let base = oid(git(historical, &["rev-parse", "HEAD^1"], None)?)?;
    let mut plan: Value = serde_json::from_slice(&regular(&area.join("plan.json"))?)?;
    if plan["base"] != base {
        return Err("scope was planned against a different historical comparison".into());
    }

    let retired =
        crate::policy::retired_lock(ordinary, current.contains_key(LOCK), old.contains_key(LOCK));
    // Historical reference execution must still have a real tracked lock to restore.
    let historical_lock = old.get(LOCK).ok_or("historical tools lock missing")?;
    blob(historical, head, LOCK, historical_lock)?;
    let retained_lock = area.join("tools-release.json");
    let mut hashes = BTreeMap::new();
    for path in BOUND {
        let name = Path::new(path).file_name().unwrap();
        if *path == LOCK && retired {
            absent(&Path::new(candidate).join(path))?;
            absent(&retained_lock)?;
            absent(&Path::new(historical).join(path))?;
            // An uncommitted addition in the selected checkout is not a retirement.
            if !git(candidate, &["ls-files", "--stage", "--", LOCK], None)?.is_empty() {
                return Err("retired lock still present in the candidate index".into());
            }
            continue;
        }
        let bytes = blob(
            candidate,
            revision,
            path,
            current
                .get(*path)
                .ok_or_else(|| format!("selected candidate input missing: {path}"))?,
        )?;
        if regular(&Path::new(candidate).join(path))? != bytes
            || regular(&area.join(name))? != bytes
        {
            return Err(format!("retained input differs from selected Git blob: {path}").into());
        }
        let expected = if ordinary && *path == FILEMAP {
            crate::filemap::paired(candidate, revision, historical, head)?.into_bytes()
        } else {
            bytes.clone()
        };
        if regular(&Path::new(historical).join(path))? != expected {
            return Err(format!("effective overlay differs from selected input: {path}").into());
        }
        hashes.insert(path.to_string(), hash(&bytes));
    }
    let mut overlay = BOUND.to_vec();
    let supplemental = if ordinary {
        supplemental_paths(candidate, revision, &current, &old)?
    } else {
        Default::default()
    };
    let actual = regular(&area.join("producer-paths"))?;
    let expected: String = supplemental.iter().map(|p| format!("{p}\n")).collect();
    if actual != expected.as_bytes() {
        return Err("supplemental paths differ from selected producer declarations".into());
    }
    for path in &supplemental {
        let bytes = blob(candidate, revision, path, &current[path])?;
        if regular(&Path::new(historical).join(path))? != bytes {
            return Err(
                format!("projected producer differs from selected Git blob: {path}").into(),
            );
        }
        hashes.insert(path.clone(), hash(&bytes));
        overlay.push(path);
    }

    let paths = git(
        historical,
        &["diff", "--name-only", "--no-renames", "-z", &base, head],
        None,
    )?;
    if paths
        .split(|&b| b == 0)
        .any(|p| !p.is_empty() && !CONTENT.iter().any(|r| p.starts_with(r.as_bytes())))
    {
        return Err("historical delta extends beyond benchmark content roots".into());
    }
    let patch = git(
        historical,
        &[
            "diff",
            "--binary",
            "--full-index",
            "--no-renames",
            "--no-ext-diff",
            "--no-textconv",
            &base,
            head,
        ],
        None,
    )?;
    let temporary = tempfile::tempdir_in(&area)?;
    let index = temporary.path().join("index");
    let indexed =
        |args: &[&str], data: Option<&[u8]>| git_with_index(historical, args, data, Some(&index));
    indexed(&["read-tree", head], None)?;
    let mut add = vec!["add", "-A", "--sparse", "--"];
    add.extend(overlay);
    indexed(&add, None)?;
    let candidate_tree = oid(indexed(&["write-tree"], None)?)?;
    let tree_entry = |path: &str| -> Result<Vec<u8>> {
        git(
            historical,
            &["ls-tree", "-z", &candidate_tree, "--", path],
            None,
        )
    };
    if retired && !tree_entry(LOCK)?.is_empty() {
        return Err("retired historical lock was not deleted from the paired tree".into());
    }
    let filemap_entry = tree_entry(FILEMAP)?;
    let filemap_mode = current[FILEMAP]
        .split_whitespace()
        .next()
        .ok_or("missing FILEMAP mode")?;
    if !filemap_entry.starts_with(format!("{filemap_mode} blob ").as_bytes()) {
        return Err("paired FILEMAP mode differs from the selected candidate".into());
    }
    // Check the exact object and mode, including new executable producer files.
    for path in BOUND
        .iter()
        .copied()
        .filter(|p| *p != FILEMAP && !(*p == LOCK && retired))
        .chain(supplemental.iter().map(String::as_str))
    {
        if tree_entry(path)? != format!("{}\t{path}\0", current[path]).as_bytes() {
            return Err(
                format!("paired tree entry differs from selected Git object: {path}").into(),
            );
        }
    }
    indexed(
        &["apply", "--cached", "--reverse", "--whitespace=nowarn", "-"],
        Some(&patch),
    )?;
    let base_tree = oid(indexed(&["write-tree"], None)?)?;
    git(
        historical,
        &["diff", "--exit-code", "--quiet", &candidate_tree, "--"],
        None,
    )?;
    if !git(
        historical,
        &["ls-files", "--others", "--exclude-standard", "-z"],
        None,
    )?
    .is_empty()
    {
        return Err("untracked candidate contents in the historical checkout".into());
    }
    let original = matched_delta(historical, &base, head, &base_tree, &candidate_tree)?;
    let comparison = oid(git(
        historical,
        &[
            "-c",
            "user.name=Benchmark",
            "-c",
            "user.email=benchmark@invalid",
            "commit-tree",
            &base_tree,
            "-p",
            &base,
            "-m",
            "Historical benchmark parent with candidate tools",
        ],
        None,
    )?)?;
    let paired_paths = temporary.path().join("paired-paths");
    let status = Command::new(chrono)
        .current_dir(historical)
        .args(["worktree-paths", &comparison])
        .arg(&paired_paths)
        .status()?;
    if !status.success() || regular(&paired_paths)? != regular(&area.join("changed"))? {
        return Err("paired checkout differs from the original changed-path manifest".into());
    }
    let mut manifests = BTreeMap::new();
    for name in ["changed", "roots", "documents", "targets"] {
        manifests.insert(name, hash(&regular(&area.join(name))?));
    }
    let identity = json!({
        "comparison": "historical-content-with-candidate-tools",
        "integration": controller,
        "controller_sha": controller,
        "candidate_sha": revision,
        "candidate_selection": mode,
        "candidate_lock": if retired { "retired" } else { "pinned" },
        "candidate_files_sha256": hashes,
        "paired_filemap_sha256": hash(&regular(&Path::new(historical).join(FILEMAP))?),
        "historical_base": base,
        "historical_head": head,
        "paired_base": comparison,
        "paired_head_tree": candidate_tree,
        "raw_delta_sha256": hash(&original),
        "manifest_sha256": manifests,
    });
    plan["base"] = comparison.into();
    fs::rename(paired_paths, area.join("paired-paths"))?;
    write_json(&area.join("comparison.json"), &identity)?;
    write_json(&area.join("plan.json"), &plan)?;
    println!("{identity}");
    Ok(())
}

#[cfg(test)]
mod tests {
    #[test]
    fn lock_retirement_requires_ordinary_committed_absence_and_historical_presence() {
        for ordinary in [false, true] {
            for candidate in [false, true] {
                for historical in [false, true] {
                    assert_eq!(
                        crate::policy::retired_lock(ordinary, candidate, historical),
                        ordinary && !candidate && historical
                    );
                }
            }
        }
    }
}
