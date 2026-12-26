//! Ordinary private staging with fresh provenance and complete row verification.
#![cfg(not(verus_keep_ghost))]

use crate::aggregate::{self, BUNDLE, ORIGIN, RAW};
use crate::receipt::{Result, Snapshot};
use crate::{lake, policy, report::Inputs, writer};
use rustix::fs::{renameat_with, RenameFlags, CWD};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, Read, Seek, Write};
use std::path::Path;
use std::process::Command;
use zip::ZipArchive;

fn document(path: &Path) -> Result<Value> {
    let mut bytes = Vec::new();
    writer::read_scope(path)?.read_to_end(&mut bytes)?;
    lake::parse(&bytes)
}

pub(super) fn fingerprints(dir: &Path) -> Result<Vec<[u8; 32]>> {
    // The caller will transfer the entire directory. Do not admit a child
    // output alongside the five named files.
    if !dir.symlink_metadata()?.is_dir()
        || fs::read_dir(dir)?
            .take(BUNDLE.len() + 1)
            .collect::<io::Result<Vec<_>>>()?
            .len()
            != BUNDLE.len()
    {
        return Err("unexpected staged bundle members".into());
    }
    BUNDLE
        .iter()
        .map(|name| {
            let mut file = writer::read_scope(&dir.join(name))?;
            let mut hash = Sha256::new();
            let mut buf = [0u8; 65536];
            let mut empty = true;
            loop {
                let n = file.read(&mut buf)?;
                if n == 0 {
                    break;
                }
                hash.update(&buf[..n]);
                empty = false;
            }
            if empty {
                return Err(format!("empty staged member: {name}").into());
            }
            Ok(hash.finalize().into())
        })
        .collect()
}

fn evidence(dir: &Path, current: &Value, expected: &Value) -> Result<(Value, Value)> {
    let mut record = document(&dir.join(ORIGIN))?;
    let object = record
        .as_object_mut()
        .ok_or("expected ordinary provenance")?;
    if object.len() != 4
        || object.get("schema").and_then(Value::as_str)
            != Some("stratalint-scoped-lean-report-provenance-v1")
        || !object
            .get("report_sha256")
            .and_then(Value::as_str)
            .is_some_and(|s| policy::lower_hex(s.as_bytes(), 64))
    {
        return Err("invalid ordinary scoped provenance".into());
    }
    let origin_data = object
        .remove("module_origins")
        .ok_or("missing module origins")?;
    let origins = origin_data.as_object().ok_or("invalid module origins")?;
    let rows = current["scope"]["modules"]
        .as_array()
        .ok_or("missing scoped modules")?;
    if !policy::provenance_matches(
        rows.len(),
        origins.len(),
        object.get("inputs") == Some(current),
        current == expected,
    ) {
        return Err("stale scoped inputs or incorrect origin count".into());
    }
    for row in rows {
        let name = row["module"].as_str().ok_or("invalid scoped module")?;
        aggregate::origin(
            origins.get(name).ok_or("missing selected module origin")?,
            name,
        )?;
    }
    Ok((
        json!({"schema":record["schema"], "report_sha256":record["report_sha256"],
        "inputs": record["inputs"], "current":current, "expected":expected}),
        origin_data,
    ))
}

pub(super) fn run(raw: &OsStr, discovery: &Path, work: &Path) -> Result<i32> {
    let destination = work.join("staged");
    if destination.try_exists()? || destination.is_symlink() {
        return Err("expected no staged report".into());
    }
    let (temp, _) = validate(raw, discovery, work, work)?;
    renameat_with(CWD, temp.path(), CWD, destination, RenameFlags::NOREPLACE)?;
    let _ = temp.keep();
    Ok(0)
}

pub(super) fn validate(
    raw: &OsStr,
    discovery: &Path,
    work: &Path,
    parent: &Path,
) -> Result<(tempfile::TempDir, Vec<[u8; 32]>)> {
    let roots = raw.to_str().ok_or("invalid scope roots")?;
    if !work.is_absolute() || work.canonicalize()? != work {
        return Err("expected a physical work directory".into());
    }
    let archive = work.join("scoped-report.zip");
    let before = work.join("captured-inputs.json");
    let mut snapshot = Snapshot::default();
    snapshot.track(&before)?;
    snapshot.track(&archive)?;
    let inputs = Inputs::load(discovery, &mut snapshot)?;
    let expected = document(&before)?;
    let temp = tempfile::Builder::new()
        .prefix(".stage-")
        .tempdir_in(parent)?;
    let dir = temp.path();
    {
        let file = writer::read_scope(&archive)?;
        let mut zip = ZipArchive::new(&file)?;
        for name in BUNDLE {
            let path = dir.join(name);
            aggregate::member(
                &file,
                &mut zip,
                name,
                BUNDLE.len(),
                File::create_new(&path)?,
            )?;
            snapshot.track(&path)?;
        }
    }
    snapshot.track(dir)?;
    let saved = fingerprints(dir)?;
    let current = inputs.capture(roots)?;
    snapshot.unchanged()?;
    let (evidence, origins) = evidence(dir, &current, &expected)?;
    let mut stdin = tempfile::tempfile_in(work)?;
    serde_json::to_writer(&mut stdin, &evidence)?;
    stdin.write_all(b"\n")?;
    stdin.rewind()?;
    let output = Command::new(inputs.selector())
        .args(["--verify-captured-inputs", "--"])
        .arg(dir.join(RAW))
        .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
        .stdin(stdin)
        .output()?;
    drop(evidence);
    drop(expected);
    if !policy::provenance_checked(
        output.status.success(),
        output.stdout == b"accepted\n",
        dir.symlink_metadata()?.is_dir() && snapshot.unchanged().is_ok(),
    ) {
        io::stderr().write_all(&output.stderr)?;
        return Err("scoped provenance verification or stable snapshot check failed".into());
    }
    crate::rows::check(dir, inputs.selector(), &current, &origins)?;
    if fingerprints(dir)? != saved {
        return Err("scoped snapshot changed during row verification".into());
    }
    snapshot.unchanged()?;
    Ok((temp, saved))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_staged_digest_covers_the_entire_member() {
        let root = tempfile::tempdir().unwrap();
        let dir = root.path();
        let mut data = vec![b'a'; 65537];
        for name in BUNDLE {
            fs::write(dir.join(name), &data).unwrap();
        }
        let before = fingerprints(dir).unwrap();
        data[65536] = b'b';
        for (i, name) in BUNDLE.iter().enumerate() {
            fs::write(dir.join(name), &data).unwrap();
            let after = fingerprints(dir).unwrap();
            for j in 0..BUNDLE.len() {
                assert_eq!(before[j] != after[j], i == j);
            }
            fs::write(dir.join(name), vec![b'a'; 65537]).unwrap();
        }
    }
}
