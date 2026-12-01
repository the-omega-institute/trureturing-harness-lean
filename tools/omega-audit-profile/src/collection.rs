use crate::{origin, policy, seal, Plan, Result};
use serde::{Deserialize, Serialize};
use serde_json::{value::RawValue, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs, io,
    path::Path,
    process::{Command, Stdio},
};

#[derive(Serialize)]
struct Partition<'a> {
    members: Vec<&'a str>,
    groups: &'a BTreeMap<&'a str, BTreeSet<String>>,
}

#[derive(Deserialize)]
struct WorkerInputs {
    inputs: BTreeSet<String>,
}

pub(super) fn run(plan_path: &Path, parts: &Path, worker: Option<&str>) -> Result<()> {
    let bytes = fs::read(plan_path)?;
    let (origin, current_attempt) = origin::read_origin_for_bytes(plan_path, &bytes)?;
    let plan: Plan = serde_json::from_slice(&bytes)?;
    let workers: BTreeMap<String, Box<RawValue>> =
        serde_json::from_slice(&fs::read(plan_path.with_file_name("workers.json"))?)?;

    let expected: BTreeSet<String> = match worker {
        Some(batch) => {
            let record = workers.get(batch).ok_or("unknown Omega worker")?;
            serde_json::from_str::<WorkerInputs>(record.get())?.inputs
        }
        None => workers.keys().cloned().collect(),
    };

    // Look up only names actually supplied by the directory, before using any batch as a path.
    let mut observed = BTreeSet::new();
    if parts.is_dir() {
        for entry in fs::read_dir(parts)? {
            observed.insert(
                entry?
                    .file_name()
                    .into_string()
                    .map_err(|_| "invalid batch name")?,
            );
        }
    }
    if observed != expected {
        return Err("Omega result groups differ from the plan".into());
    }

    let mut groups = BTreeMap::new();
    let mut compiled_rows = BTreeMap::new();
    for batch in &expected {
        let worker_record = workers.get(batch).ok_or("unknown Omega input group")?;
        let assignment: seal::Assignment = serde_json::from_str(worker_record.get())?;
        let folder = parts.join(batch);
        let result = fs::read(folder.join("result.json"))?;
        let record: Value = serde_json::from_slice(&fs::read(folder.join("receipt.json"))?)?;
        let producing = record["attempt"]
            .as_u64()
            .ok_or("invalid producing attempt")?;
        let matching = record == seal::receipt(&origin, producing, batch, &result);
        if !policy::admit_worker_receipt(matching, origin.attempt, producing, current_attempt) {
            return Err(format!(
                "Omega worker receipt does not match the run, plan or result for {batch}"
            )
            .into());
        }
        let rows = seal::check_rows(&plan, &assignment, &result)?;
        if worker.is_some() {
            compiled_rows.extend(rows.into_iter().map(|(key, row)| (key, row.to_owned())));
        }
        // check_rows established exact equality of each result's keys with its assignment.
        groups.insert(batch.as_str(), assignment.keys);
    }

    let partition = Partition {
        members: match worker {
            Some(_) => compiled_rows.keys().map(String::as_str).collect(),
            None => plan.compiler_dag.units.keys().map(String::as_str).collect(),
        },
        groups: &groups,
    };
    let mut child = Command::new("chrono-ci")
        .arg("check-result-partition")
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .spawn()?;
    let sent = serde_json::to_writer(
        child.stdin.take().ok_or("missing chrono-ci stdin")?,
        &partition,
    );
    let status = child.wait()?;
    sent?;
    if !status.success() {
        return Err("Omega worker results do not partition the compiler plan".into());
    }
    if worker.is_some() {
        serde_json::to_writer(io::stdout().lock(), &compiled_rows)?;
    }
    Ok(())
}
