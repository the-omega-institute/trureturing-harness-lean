#![cfg(not(verus_keep_ghost))]

use crate::command::{git, Result};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

#[derive(Deserialize, Serialize)]
struct Selection {
    targets: Vec<String>,
    programs: Vec<String>,
    paths: Vec<String>,
    definitions: BTreeMap<String, Vec<String>>,
    #[serde(flatten)]
    additional: BTreeMap<String, serde_json::Value>,
}

pub(super) fn historical_head(scope: u32) -> Result<&'static str> {
    match scope {
        218 => Ok("854c1eac3911ec9a2e0a4dfd5da2082a1a50b90a"),
        219 => Ok("9ecf1146bd2c24d35006b7901810539f5bb0e84e"),
        373 => Ok("10e12f3e6aaba35d74ffe07bdd32586b50397dd2"),
        _ => Err(format!("unknown historical scope {scope}").into()),
    }
}

fn nul(paths: impl IntoIterator<Item = String>) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    for path in paths {
        if path.contains('\0') {
            return Err("unexpected NUL in Scribe path".into());
        }
        bytes.extend_from_slice(path.as_bytes());
        bytes.push(0);
    }
    Ok(bytes)
}

fn manifests(
    scope: u32,
    base: &str,
    selection: Selection,
) -> Result<BTreeMap<&'static str, Vec<u8>>> {
    if !crate::policy::benchmark_roots(scope, selection.targets.len(), selection.programs.len()) {
        return Err("scope roots differ from the original benchmark".into());
    }
    let mut files = BTreeMap::new();
    files.insert(
        "targets",
        format!("{}\n", selection.targets.join(" ")).into_bytes(),
    );
    files.insert(
        "roots",
        nul(selection
            .targets
            .iter()
            .map(|target| format!("{}.lean", target.replace('.', "/"))))?,
    );
    files.insert("documents", nul(selection.paths.iter().cloned())?);
    let mut plan = serde_json::to_value(selection)?;
    plan["base"] = base.into();
    let mut bytes = serde_json::to_vec(&plan)?;
    bytes.push(b'\n');
    files.insert("plan.json", bytes);
    Ok(files)
}

// Publish the complete selection in one rename. Concurrent retries can reuse identical bytes.
fn publish(directory: &Path, files: BTreeMap<&str, Vec<u8>>) -> Result<()> {
    let temporary = directory.with_file_name(format!(".benchmark-plan-{}", std::process::id()));
    fs::create_dir(&temporary)?;
    let result = (|| {
        for (name, bytes) in &files {
            fs::write(temporary.join(name), bytes)?;
        }
        if let Err(error) = fs::rename(&temporary, directory) {
            if !directory.is_dir() {
                return Err(error.into());
            }
            for (name, bytes) in &files {
                if fs::read(directory.join(name))? != *bytes {
                    return Err(format!("conflicting plan output {name}").into());
                }
            }
        }
        Ok(())
    })();
    if temporary.exists() {
        fs::remove_dir_all(temporary)?;
    }
    result
}

fn check_archive(root: &Path) -> Result<()> {
    #[derive(Deserialize)]
    struct ArchivePin {
        sha256: String,
    }

    let pin: ArchivePin = serde_json::from_slice(&fs::read(root.join("Meta/tools-release.json"))?)?;
    let marker = fs::read_to_string(root.join("tools/.release-sha256"))?;
    if !crate::policy::matching_archive(pin.sha256.as_bytes(), marker.trim().as_bytes()) {
        return Err("installed tools differ from pin".into());
    }
    Ok(())
}

pub(super) fn run(
    scope: &str,
    changed: &str,
    scribe: &str,
    directory: &str,
    reviewed: bool,
) -> Result<()> {
    let scope = scope.parse()?;
    let expected = historical_head(scope)?;
    if git(".", &["rev-parse", "HEAD"], None)? != format!("{expected}\n").as_bytes() {
        return Err("incorrect historical benchmark checkout".into());
    }
    if reviewed {
        check_archive(Path::new("."))?;
    }
    let base = String::from_utf8(git(".", &["rev-parse", "HEAD^1"], None)?)?;
    let base = base.trim_end();
    let selection = Command::new(scribe)
        .args([
            "lean-inputs",
            "--affected",
            "--paths-from",
            changed,
            "--base",
            base,
        ])
        .stderr(Stdio::inherit())
        .output()?;
    if !selection.status.success() {
        return Err(format!("Scribe exited with {}", selection.status).into());
    }
    let mut files = manifests(scope, base, serde_json::from_slice(&selection.stdout)?)?;
    files.insert("changed", fs::read(changed)?);
    publish(Path::new(directory), files)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reviewed_archive_requires_its_installed_marker() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::create_dir(root.join("Meta")).unwrap();
        fs::create_dir(root.join("tools")).unwrap();
        let pin = root.join("Meta/tools-release.json");
        let marker = root.join("tools/.release-sha256");
        let digest = "ab".repeat(32);
        fs::write(&pin, serde_json::json!({"sha256": &digest}).to_string()).unwrap();
        assert!(check_archive(root).is_err());
        fs::write(&marker, format!("{digest}\n")).unwrap();
        check_archive(root).unwrap();
        fs::write(&marker, "ba".repeat(32)).unwrap();
        assert!(check_archive(root).is_err());
        fs::write(&marker, &digest).unwrap();
        fs::remove_file(pin).unwrap();
        assert!(check_archive(root).is_err());
    }

    fn selection(count: usize) -> Selection {
        Selection {
            targets: (0..count).map(|i| format!("D5.Test.T{i}")).collect(),
            programs: vec![],
            paths: vec![
                "Blueprint/one file.scribe.cs".into(),
                "Blueprint/two.scribe.cs".into(),
            ],
            definitions: BTreeMap::from([(
                "Blueprint/two.scribe.cs".into(),
                vec!["D5.Test.T2".into()],
            )]),
            additional: BTreeMap::new(),
        }
    }

    #[test]
    fn writes_the_original_order_nul_paths_and_selection() {
        let files = manifests(219, "parent", selection(20)).unwrap();
        assert!(files["roots"].starts_with(b"D5/Test/T0.lean\0D5/Test/T1.lean\0"));
        assert!(files["targets"].ends_with(b"D5.Test.T19\n"));
        assert_eq!(
            files["documents"],
            b"Blueprint/one file.scribe.cs\0Blueprint/two.scribe.cs\0"
        );
        let plan: serde_json::Value = serde_json::from_slice(&files["plan.json"]).unwrap();
        assert_eq!(
            plan["definitions"]["Blueprint/two.scribe.cs"][0],
            "D5.Test.T2"
        );
        assert_eq!(plan["base"], "parent");
    }

    #[test]
    fn enforces_the_historical_roots_and_rejects_programs() {
        assert!(manifests(373, "parent", selection(20)).is_err());
        assert!(manifests(373, "parent", selection(28)).is_ok());
        let mut extra = selection(20);
        extra.programs.push("inspector".into());
        assert!(manifests(218, "parent", extra).is_err());
        assert!(historical_head(1).is_err());
    }
}
