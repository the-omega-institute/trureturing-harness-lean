use crate::{policy, Plan, Result};
use serde::Deserialize;
use serde_json::{json, value::RawValue};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs,
    path::Path,
};

#[derive(Deserialize)]
pub(super) struct Assignment {
    pub(super) keys: BTreeSet<String>,
}

#[derive(Deserialize, PartialEq)]
struct UnitIdentity {
    key: String,
    asset: String,
    fingerprint: String,
    members: Vec<String>,
    artifact_kind: String,
}

#[derive(Deserialize)]
struct WorkerResult<'a> {
    #[serde(flatten)]
    unit: UnitIdentity,
    #[serde(borrow)]
    bytes: &'a RawValue,
    sha256: String,
    version: String,
}

pub(super) fn run(plan_path: &Path, batch: &OsStr, result_path: &Path) -> Result<()> {
    let batch = batch.to_str().ok_or("invalid batch identifier")?;
    let plan_bytes = fs::read(plan_path)?;
    let (origin, attempt) = crate::origin::read_origin_for_bytes(plan_path, &plan_bytes)?;
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let workers: BTreeMap<String, Box<RawValue>> =
        serde_json::from_slice(&fs::read(plan_path.with_file_name("workers.json"))?)?;
    let worker = workers.get(batch).ok_or("unknown Omega batch")?;
    let assignment: Assignment = serde_json::from_str(worker.get())?;
    let result_bytes = fs::read(result_path)?;
    check_rows(&plan, &assignment, &result_bytes)?;
    let record = receipt(&origin, attempt, batch, &result_bytes);
    crate::charge::write_receipt(&result_path.with_file_name("receipt.json"), &record)
}

pub(super) fn check_rows<'a>(
    plan: &Plan,
    assignment: &Assignment,
    result_bytes: &'a [u8],
) -> Result<BTreeMap<String, &'a RawValue>> {
    let rows: BTreeMap<String, &RawValue> = serde_json::from_slice(result_bytes)?;
    let mut remaining = assignment.keys.len();
    for (key, raw) in &rows {
        let row: WorkerResult = serde_json::from_str(raw.get())?;
        let planned = plan
            .compiler_dag
            .units
            .get(key)
            .ok_or("unknown compiler unit")?;
        let unit: UnitIdentity = serde_json::from_str(planned.get())?;
        // The JSON decoder has already checked number grammar. Preserve arbitrarily large integer byte counts.
        let bytes = row.bytes.get().as_bytes();
        let positive_bytes =
            matches!(bytes.first(), Some(b'1'..=b'9')) && bytes.iter().all(u8::is_ascii_digit);
        remaining = policy::accept_worker_result(
            remaining,
            assignment.keys.contains(key),
            row.unit == unit,
            positive_bytes,
            row.sha256.len(),
            row.sha256.bytes().all(policy::lowercase_hex_digit),
            row.version.len(),
        )
        .ok_or_else(|| format!("invalid or unassigned Omega worker result {key}"))?;
    }
    if remaining != 0 {
        return Err("incomplete Omega worker results".into());
    }
    Ok(rows)
}

pub(super) fn receipt(
    origin: &crate::origin::Origin,
    attempt: u64,
    batch: &str,
    result_bytes: &[u8],
) -> serde_json::Value {
    json!({"repository": origin.repository, "sha": origin.sha, "run": origin.run,
        "plan": origin.plan, "plan_attempt": origin.attempt, "attempt": attempt, "batch": batch,
        "result": format!("{:x}", Sha256::digest(result_bytes))})
}
