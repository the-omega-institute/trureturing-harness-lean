//! Project the ordered Omega waves into chrono-ci's batch allocation request.
use super::{policy, profile, Dag, Profile, Result};
use serde::ser::{SerializeMap, Serializer};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::io;
use std::process::{Command, Stdio};

const MINIMUM_BATCH_SIZE: usize = 8;
const AUDIT_WAVE: usize = 2;
const DISPLACED_STAGE: u8 = 2;

#[derive(Serialize)]
struct Request {
    seconds: u32,
    minimum_batch_size: usize,
    displaced_stage: u8,
    waves: Vec<Vec<Batch>>,
}

#[derive(Serialize)]
struct Batch {
    id: String,
    size: usize,
    load: usize,
    stage: u8,
    tail_weight: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Share {
    seconds: u32,
    stage: u8,
    deferred: bool,
}

#[derive(Serialize)]
struct Assignment {
    wave: usize,
    keys: Vec<String>,
    seconds: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    audit_stage: Option<u8>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    deferred: bool,
}

fn schedule(request: &Request) -> Result<BTreeMap<String, Share>> {
    let mut child = Command::new("chrono-ci")
        .arg("allocate-batches")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let sent = serde_json::to_writer(
        child.stdin.take().ok_or("missing allocator stdin")?,
        request,
    );
    let result = child.wait_with_output()?;
    if !result.status.success() {
        return Err(format!("compute allowance allocation failed ({})", result.status).into());
    }
    sent?;
    Ok(serde_json::from_slice(&result.stdout)?)
}

pub(super) fn run(dag: Dag, remaining: &str) -> Result<()> {
    let remaining = remaining.parse::<f64>()?;
    if !policy::admitted_allowance(remaining.to_bits()) {
        return Err("no valid Omega compute allowance remaining".into());
    }
    let waves: Vec<Vec<Vec<String>>> = serde_json::from_reader(io::stdin().lock())?;
    let mut assignments = Vec::new();
    if waves.iter().all(Vec::is_empty) {
        return write_assignments(&assignments);
    }
    let mut request = Request {
        seconds: remaining.floor() as u32,
        minimum_batch_size: MINIMUM_BATCH_SIZE,
        displaced_stage: DISPLACED_STAGE,
        waves: Vec::new(),
    };
    for (wave, groups) in waves.iter().enumerate() {
        let mut batches = Vec::with_capacity(groups.len());
        for (slot, keys) in groups.iter().enumerate() {
            let Profile {
                load,
                audit_stage,
                tail_weight,
            } = if wave == AUDIT_WAVE {
                profile(keys, &dag.units)?
            } else {
                Profile {
                    load: 0,
                    audit_stage: 0,
                    tail_weight: 0,
                }
            };
            batches.push(Batch {
                id: format!("{wave}-{slot}"),
                size: keys.len(),
                load,
                stage: audit_stage,
                tail_weight,
            });
        }
        request.waves.push(batches);
    }
    let mut shares = schedule(&request)?;
    for (wave, (groups, batches)) in waves.into_iter().zip(request.waves).enumerate() {
        for (keys, batch) in groups.into_iter().zip(batches) {
            let share = shares
                .remove(&batch.id)
                .ok_or_else(|| format!("missing allocation for {}", batch.id))?;
            assignments.push((
                batch.id,
                Assignment {
                    wave,
                    keys,
                    seconds: share.seconds,
                    audit_stage: (share.stage != 0).then_some(share.stage),
                    deferred: share.deferred,
                },
            ));
        }
    }
    if !shares.is_empty() {
        return Err("unexpected allocation for an unrequested batch".into());
    }
    write_assignments(&assignments)
}

fn write_assignments(assignments: &[(String, Assignment)]) -> Result<()> {
    let mut serializer = serde_json::Serializer::new(io::stdout().lock());
    let mut object = serializer.serialize_map(Some(assignments.len()))?;
    for (id, assignment) in assignments {
        object.serialize_entry(id, assignment)?;
    }
    object.end()?;
    Ok(())
}
