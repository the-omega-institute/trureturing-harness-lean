//! Project the ordered Omega waves into chrono-ci's batch allocation request.
use super::{policy, profile, Dag, Profile, Result, Unit};
use serde::de::{Error, MapAccess, Visitor};
use serde::ser::{SerializeMap, Serializer};
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use std::collections::{BTreeMap, BTreeSet};
use std::process::{Command, Stdio};
use std::{fmt, io};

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

struct ShareMap;

impl<'de> Visitor<'de> for ShareMap {
    type Value = BTreeMap<String, Share>;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a worker allocation object keyed by batch ID")
    }

    fn visit_map<A: MapAccess<'de>>(
        self,
        mut rows: A,
    ) -> std::result::Result<Self::Value, A::Error> {
        let mut shares = BTreeMap::new();
        while let Some((id, share)) = rows.next_entry::<String, Share>()? {
            match shares.entry(id) {
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert(share);
                }
                std::collections::btree_map::Entry::Occupied(entry) => {
                    return Err(A::Error::custom(format!(
                        "duplicate allocation for {}",
                        entry.key()
                    )))
                }
            }
        }
        Ok(shares)
    }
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
    decode_shares(&result.stdout)
}

fn decode_shares(bytes: &[u8]) -> Result<BTreeMap<String, Share>> {
    let mut decoder = serde_json::Deserializer::from_slice(bytes);
    let shares = serde::Deserializer::deserialize_map(&mut decoder, ShareMap)?;
    decoder.end()?;
    Ok(shares)
}

#[derive(Deserialize)]
struct Dependencies {
    deps: Option<Vec<String>>,
}

fn independent_batches(
    groups: &[Vec<String>],
    units: &BTreeMap<String, Box<RawValue>>,
) -> Result<BTreeSet<usize>> {
    let owners: BTreeMap<_, _> = groups
        .iter()
        .enumerate()
        .flat_map(|(batch, keys)| keys.iter().map(move |key| (key.as_str(), batch)))
        .collect();
    if owners.len() != groups.iter().map(Vec::len).sum::<usize>() {
        return Ok(BTreeSet::new());
    }
    let mut independent: BTreeSet<_> = (0..groups.len()).collect();
    for (&key, &batch) in &owners {
        let row = units
            .get(key)
            .ok_or_else(|| format!("unknown unit {key}"))?;
        let Ok(Dependencies { deps: Some(deps) }) = serde_json::from_str(row.get()) else {
            return Ok(BTreeSet::new());
        };
        for dep in &deps {
            if let Some(&producer) = owners.get(dep.as_str()) {
                if producer != batch {
                    independent.remove(&batch);
                    independent.remove(&producer);
                }
            }
        }
    }
    Ok(independent)
}

fn is_strict_audit_batch(keys: &[String], units: &BTreeMap<String, Box<RawValue>>) -> Result<bool> {
    if !policy::large_group(keys.len()) {
        return Ok(false);
    }
    for key in keys {
        let row = units
            .get(key)
            .ok_or_else(|| format!("unknown unit {key}"))?;
        match serde_json::from_str::<Unit>(row.get())? {
            Unit::Audit(audit) if audit.comparisons == ["strict"] => (),
            _ => return Ok(false),
        }
    }
    Ok(true)
}

// The worker compares direct consumers together by backend. Strict comparisons
// split again when a nonempty foundation is required. Basis-only rows carry
// no client, and an owner imported by a client is not itself another client.
fn mixed_work(keys: &[String], units: &BTreeMap<String, Box<RawValue>>) -> Result<bool> {
    let mut hosted = BTreeMap::<String, BTreeSet<String>>::new();
    let mut strict = BTreeSet::new();
    let mut compile = false;
    for key in keys {
        let row = units
            .get(key)
            .ok_or_else(|| format!("unknown unit {key}"))?;
        match serde_json::from_str::<Unit>(row.get())? {
            Unit::Compile => compile = true,
            Unit::Audit(audit) if !audit.basis_only => {
                if audit.comparisons.iter().any(|side| side == "strict") {
                    strict.insert((audit.backend.clone(), !audit.basis.is_empty()));
                }
                if audit.comparisons.iter().any(|side| side == "hosted") {
                    hosted
                        .entry(audit.backend)
                        .or_default()
                        .insert(audit.module);
                }
            }
            _ => (),
        }
    }
    let clients = hosted.values().map(BTreeSet::len).max().unwrap_or(0);
    Ok(policy::mixed_work(clients, compile, strict.len()))
}

// Use declared strict-only clients. The worker may subsequently exclude
// Mathlib-only modules using compilation receipts unavailable at plan time.
fn compile_comparisons(
    keys: &[String],
    units: &BTreeMap<String, Box<RawValue>>,
) -> Result<(bool, usize, usize)> {
    let mut compile = false;
    let mut groups = BTreeMap::<(String, bool), BTreeSet<String>>::new();
    let (mut plain, mut foundation) = (0, 0);
    for key in keys {
        let row = units
            .get(key)
            .ok_or_else(|| format!("unknown unit {key}"))?;
        match serde_json::from_str::<Unit>(row.get())? {
            Unit::Compile => compile = true,
            Unit::Audit(audit) if !audit.basis_only && audit.comparisons == ["strict"] => {
                let uses_basis = !audit.basis.is_empty();
                let group = groups.entry((audit.backend, uses_basis)).or_default();
                group.insert(audit.module);
                if uses_basis {
                    foundation = foundation.max(group.len());
                } else {
                    plain = plain.max(group.len());
                }
            }
            _ => (),
        }
    }
    Ok((compile, plain, foundation))
}

fn open_independent_peers(
    wave: &mut [(String, Assignment)],
    all_independent: bool,
    hosted_compiles: &BTreeSet<usize>,
) {
    let occupied = wave
        .iter()
        .any(|(_, a)| !a.deferred && a.audit_stage.is_none());
    let waiting = wave.iter().enumerate().any(|(slot, (_, a))| {
        !a.deferred && a.audit_stage == Some(1) && hosted_compiles.contains(&slot)
    });
    for (slot, (_, a)) in wave.iter_mut().enumerate() {
        let stage = policy::peer_stage(
            a.audit_stage.unwrap_or(0),
            a.deferred,
            all_independent,
            occupied,
            waiting,
            hosted_compiles.contains(&slot),
        );
        a.audit_stage = (stage != 0).then_some(stage);
    }
}

pub(super) fn run(dag: Dag, remaining: &str) -> Result<()> {
    let remaining = remaining.parse::<f64>()?;
    if !policy::admitted_allowance(remaining.to_bits()) {
        return Err("no valid Omega compute allowance remaining".into());
    }
    let waves: Vec<Vec<Vec<String>>> = serde_json::from_reader(io::stdin().lock())?;
    let assignments = allocate(dag, remaining, waves, schedule)?;
    write_assignments(&assignments)
}

fn allocate(
    dag: Dag,
    remaining: f64,
    waves: Vec<Vec<Vec<String>>>,
    schedule: impl FnOnce(&Request) -> Result<BTreeMap<String, Share>>,
) -> Result<Vec<(String, Assignment)>> {
    let mut assignments = Vec::new();
    if waves.iter().all(Vec::is_empty) {
        return Ok(assignments);
    }
    let mut request = Request {
        seconds: remaining.floor() as u32,
        minimum_batch_size: MINIMUM_BATCH_SIZE,
        displaced_stage: DISPLACED_STAGE,
        waves: Vec::new(),
    };
    let mut hosted_compiles = BTreeSet::new();
    for (wave, groups) in waves.iter().enumerate() {
        let mut batches = Vec::with_capacity(groups.len());
        for (slot, keys) in groups.iter().enumerate() {
            let Profile {
                load,
                audit_stage,
                tail_weight,
                compiles_with_hosted,
            } = if wave == AUDIT_WAVE {
                profile(keys, &dag.units)?
            } else {
                Profile {
                    load: 0,
                    audit_stage: 0,
                    tail_weight: 0,
                    compiles_with_hosted: false,
                }
            };
            if compiles_with_hosted {
                hosted_compiles.insert(slot);
            }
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
    let mut unassigned = request.seconds;
    let wave_count = waves.len();
    for (wave, (groups, batches)) in waves.into_iter().zip(request.waves).enumerate() {
        let independent = if wave == AUDIT_WAVE {
            independent_batches(&groups, &dag.units)?
        } else {
            BTreeSet::new()
        };
        // Isolated strict-only batches can reuse verified unused peer allowance.
        let mut strict = BTreeSet::new();
        for &slot in &independent {
            let share = shares.get(&batches[slot].id);
            if share.is_some_and(|share| !share.deferred && matches!(share.stage, 0 | 2))
                && is_strict_audit_batch(&groups[slot], &dag.units)?
            {
                strict.insert(slot);
            }
        }
        let start = assignments.len();
        let mut has_deferred = false;
        for (slot, (keys, batch)) in groups.into_iter().zip(batches).enumerate() {
            let share = shares
                .remove(&batch.id)
                .ok_or_else(|| format!("missing allocation for {}", batch.id))?;
            unassigned = policy::accept_share(
                unassigned,
                share.seconds,
                share.stage,
                share.deferred,
                has_deferred,
                wave == AUDIT_WAVE,
            )
            .ok_or_else(|| format!("invalid allowance or stage for {}", batch.id))?;
            has_deferred |= share.deferred;
            let independent = independent.contains(&slot);
            let mixed = share.stage == 2
                && independent
                && !strict.is_empty()
                && mixed_work(&keys, &dag.units)?;
            let stage = policy::return_order(
                share.stage,
                strict.contains(&slot),
                !strict.is_empty(),
                independent,
                mixed,
            );
            let (compile, plain, foundation) = if independent && stage == 0 && !share.deferred {
                compile_comparisons(&keys, &dag.units)?
            } else {
                (false, 0, 0)
            };
            let stage = policy::compile_stage(
                stage,
                independent,
                share.deferred,
                compile,
                plain,
                foundation,
            );
            assignments.push((
                batch.id,
                Assignment {
                    wave,
                    keys,
                    seconds: share.seconds,
                    audit_stage: (stage != 0).then_some(stage),
                    deferred: share.deferred,
                },
            ));
        }
        if wave == AUDIT_WAVE && wave + 1 == wave_count {
            let current = &mut assignments[start..];
            open_independent_peers(
                current,
                independent.len() == current.len(),
                &hosted_compiles,
            );
        }
    }
    if !shares.is_empty() {
        return Err("unexpected allocation for an unrequested batch".into());
    }
    if unassigned != 0 {
        return Err(format!("allocator left {unassigned} seconds unassigned").into());
    }
    Ok(assignments)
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

#[cfg(test)]
mod mixed;

#[cfg(test)]
mod tests;
