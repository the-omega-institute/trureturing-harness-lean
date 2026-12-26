//! Reuse live judge inputs only for the verified compiler and discovery program.
//! The caller holds the candidate guard until the private result is installed.
#![cfg(not(verus_keep_ghost))]
use crate::policy::{live_projection, Projection};
use crate::receipt::{read_file, Result, Session, Snapshot};
use crate::{aggregate, direct::ALGORITHM, inventory, lake, link, publication};
use rustix::fs::{open, FileType, Mode, OFlags};
use serde::Serialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::fs::File;
use std::io::Read;
use std::os::unix::fs::MetadataExt;
use std::path::Path;

pub(super) fn lock(session: &mut Session, base: &Path) -> Result<File> {
    let path = base.join("report-candidates.lock");
    inventory::check_outputs(
        &session.root,
        std::slice::from_ref(&path),
        FileType::RegularFile,
        || publication::folds_case(base),
    )?;
    let file = File::from(open(
        &path,
        OFlags::RDWR | OFlags::CREATE | OFlags::NONBLOCK | OFlags::CLOEXEC | OFlags::NOFOLLOW,
        Mode::from_raw_mode(0o600),
    )?);
    let held = file.metadata()?;
    if !held.is_file() {
        return Err("expected a regular report candidate lock".into());
    }
    file.lock_shared()?;
    session.track(&path)?;
    let named = path.symlink_metadata()?;
    if held.dev() != named.dev() || held.ino() != named.ino() {
        return Err("report candidate lock changed".into());
    }
    Ok(file)
}

pub(super) fn program_digest(session: &mut Session) -> Result<String> {
    let program = session.discovery_program()?;
    let mut sha = Sha256::new();
    std::io::copy(&mut crate::writer::read_scope(&program)?, &mut sha)?;
    session.track(&program)?;
    Ok(format!("{:x}", sha.finalize()))
}

#[derive(Serialize)]
pub(super) struct Hit {
    evidence: &'static str,
    projection: Value,
    judged: bool,
}

impl Hit {
    pub(super) fn recovered(projection: Value, evidence: &'static str) -> Self {
        Self {
            evidence,
            judged: projection["inputs"]
                .as_array()
                .is_some_and(|a| !a.is_empty()),
            projection,
        }
    }
}

fn evidence(
    observed: &mut Snapshot,
    dir: &Path,
    name: &str,
    classification: &Value,
    discovery: &str,
) -> Result<Option<Hit>> {
    let path = dir.join(format!("{name}.json"));
    observed.track(&path)?;
    let bytes = read_file(&path)?;
    let projection = lake::parse(&bytes)?;
    aggregate::validate_projection(&projection, name)?;
    let empty = projection["inputs"].as_array().is_some_and(Vec::is_empty);
    let receipt = dir.join(format!("{name}.projection-receipt.json"));
    observed.track_optional(&receipt)?;
    let choice = if receipt.is_file() {
        let proof = lake::parse(&read_file(&receipt)?)?;
        let expected = json!({"algorithm":ALGORITHM,"module":name,
            "compiler_inputs":classification["depHash"],"discovery_sha256":discovery,
            "projection_sha256":format!("{:x}",Sha256::digest(&bytes))});
        live_projection(true, proof == expected, empty, false, false, false)
    } else {
        let metadata = dir.join(format!("{name}.json.trace"));
        let hash = dir.join(format!("{name}.json.hash"));
        observed.track(&metadata)?;
        let trace = lake::metadata(&read_file(&metadata)?, false)?;
        let matched = trace["synthetic"] == false
            && trace.get("outputs").is_some_and(Value::is_null)
            && trace["depHash"] == classification["depHash"]
            && link::matching_tree(
                &trace["inputs"],
                &classification["inputs"],
                &Default::default(),
            );
        let expected = format!("stdout:\nLEAN_INSPECTOR_DISCOVER module={name} inputs=0");
        // The first malformed record ends the search. A later message
        // cannot rescue it, and rows after a match are never consulted.
        let zero = trace["log"].as_array().is_some_and(|rows| {
            rows.iter()
                .take_while(|r| r.is_object())
                .any(|r| r["message"] == expected)
        });
        let valid = if matched && empty && zero {
            observed.track(&hash)?;
            // Sixteen raw hex bytes and at most one byte to reject trailing data.
            let mut sidecar = Vec::with_capacity(17);
            crate::receipt::regular_file(&hash)?
                .take(17)
                .read_to_end(&mut sidecar)?;
            sidecar == lake::bootstrap(&bytes).as_bytes()
        } else {
            false
        };
        live_projection(false, false, empty, matched, valid, zero)
    };
    let evidence = match choice {
        Projection::Miss => return Ok(None),
        Projection::Direct => "direct",
        Projection::LakeZero => "lake-zero",
    };
    Ok(Some(Hit {
        evidence,
        projection,
        judged: !empty,
    }))
}

pub(super) fn current(
    snapshot: &mut Snapshot,
    base: &Path,
    name: &str,
    classification: &Value,
    discovery: &str,
) -> Result<Option<Hit>> {
    let mut observed = Snapshot::default();
    // Unreadable or malformed optional cache data is a miss. A hit binds
    // all its observations, including the absence of a preferred receipt.
    let hit = evidence(
        &mut observed,
        &base.join("judge-inputs"),
        name,
        classification,
        discovery,
    )
    .unwrap_or(None);
    if hit.is_some() {
        observed.unchanged()?;
        snapshot.retain_observations(observed)?;
    }
    Ok(hit)
}
