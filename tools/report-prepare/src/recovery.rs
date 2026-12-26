//! Recover an authenticated classification for the direct worker. The worker
//! opens the live projection by name, including after an adjacent proof hit.
#![cfg(not(verus_keep_ghost))]
use crate::policy::{recovery, recovery_evidence, Recovery};
use crate::receipt::{read_file, Result, Session, Snapshot};
use crate::{
    aggregate, direct::ALGORITHM, discovery, inventory, lake, module_inputs, projection::Hit,
    publication,
};
use rustix::fs::FileType;
use serde_json::Value;
use std::fs;
use std::io;
use std::path::Path;

fn remove(path: &Path) -> io::Result<()> {
    match fs::remove_file(path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        other => other,
    }
}

fn install(
    session: &Session,
    live: &Path,
    proof: &Snapshot,
    before: &Snapshot,
    row: &Value,
) -> Result<Snapshot> {
    let dir = live.parent().ok_or("missing judge input directory")?;
    let parent = dir.parent().ok_or("missing report cache")?;
    inventory::check_outputs(
        &session.root,
        &[dir.to_owned()],
        FileType::Directory,
        || publication::folds_case(parent),
    )?;
    module_inputs::directory(dir)?;
    let physical = dir.canonicalize()?;
    let leaf = live.file_name().ok_or("missing projection name")?;
    let path = physical.join(leaf);
    let trace = path.with_extension("json.trace");
    let hash = path.with_extension("json.hash");
    let mut paths = vec![path.clone()];
    // A missing sidecar stays absent. Only names we actually change
    // can invalidate the caller's registered capture.
    for sidecar in [&trace, &hash] {
        match sidecar.symlink_metadata() {
            Err(e) if e.kind() == io::ErrorKind::NotFound => (),
            Err(e) => return Err(e.into()),
            Ok(m) if session.snapshot.includes(&m) || proof.includes(&m) => {
                return Err("projection sidecar aliases a producer input".into());
            }
            Ok(_) => paths.push(sidecar.to_owned()),
        }
    }
    module_inputs::destinations(&session.root, &physical, &mut paths)?;
    let mut bytes = Vec::new();
    discovery::line(&mut bytes, row)?;
    let identities = session
        .snapshot
        .identities()
        .chain(proof.identities())
        .collect();
    proof.unchanged()?;
    before.unchanged()?;
    // Retire both old authorizations before exposing any new bytes. If
    // the second removal fails, a retry must tolerate an absent trace.
    remove(&trace)?;
    remove(&hash)?;
    module_inputs::install(&path, &bytes, &identities)?;
    let mut after = Snapshot::default();
    after.track(live)?;
    after.track_optional(&trace)?;
    after.track_optional(&hash)?;
    if trace.try_exists()? || hash.try_exists()? || read_file(live)? != bytes {
        return Err("recovered projection changed during install".into());
    }
    Ok(after)
}

fn attempt(
    session: &Session,
    source: &Path,
    live: &Path,
    name: &str,
    key: &Value,
    discovery: &str,
) -> Result<Option<(Value, Snapshot)>> {
    let mut observed = Snapshot::default();
    observed.track(source)?;
    let mut proof = lake::parse(&read_file(source)?)?;
    let Some(fields) = proof.as_object() else {
        return Ok(None);
    };
    let program = fields
        .get("discovery_sha256")
        .map(|value| value == discovery);
    let projection = &proof["projection"];
    if !recovery_evidence(
        fields.len() == 4 + usize::from(program.is_some()),
        proof["compiler_inputs"] == *key,
        proof["module"] == name,
        proof["algorithm"] == ALGORITHM,
        aggregate::validate_projection(projection, name).is_ok(),
        program,
    ) {
        return Ok(None);
    }
    let mut before = Snapshot::default();
    before.track_optional(live)?;
    let current = if live.try_exists()? {
        Some(lake::parse(&read_file(live)?))
    } else {
        None
    };
    let action = recovery(
        current.as_ref().is_none_or(|r| r.is_ok()),
        current
            .as_ref()
            .is_some_and(|r| r.as_ref().is_ok_and(|v| v == projection)),
    );
    let final_files = match action {
        Recovery::Miss => return Ok(None),
        Recovery::Keep => before,
        Recovery::Replace => install(session, live, &observed, &before, projection)?,
    };
    observed.retain_observations(final_files)?;
    Ok(Some((proof["projection"].take(), observed)))
}

pub(super) fn recover(
    session: &mut Session,
    base: &Path,
    name: &str,
    classification: &Value,
    discovery: &str,
) -> Result<Option<Hit>> {
    let dir = base.join("judge-inputs");
    let live = dir.join(format!("{name}.json"));
    let candidates = [
        ("adjacent", live.with_extension("json.classification.json")),
        (
            "restored",
            base.join("report-candidates")
                .join(format!("{name}.classification.json")),
        ),
    ];
    for (kind, source) in candidates {
        // Bad optional evidence or an unsuccessful repair leaves the next
        // source eligible. Recheck any selected result through reader exit.
        if let Ok(Some((projection, observed))) = attempt(
            session,
            &source,
            &live,
            name,
            &classification["depHash"],
            discovery,
        ) {
            observed.unchanged()?;
            session.snapshot.retain_observations(observed)?;
            return Ok(Some(Hit::recovered(projection, kind)));
        }
    }
    Ok(None)
}
