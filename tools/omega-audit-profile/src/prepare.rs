use crate::{origin::read_origin, policy, Result};
use serde::Deserialize;
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs,
    io::ErrorKind,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[derive(Deserialize)]
struct Worker {
    wave: u32,
    #[serde(default)]
    audit_stage: u32,
    #[serde(default)]
    deferred: bool,
    seconds: u32,
}

type Phase = (u32, u32);
type Workers = BTreeMap<String, Worker>;

impl Worker {
    fn phase(&self) -> Phase {
        (
            self.wave,
            policy::worker_stage(self.deferred, self.audit_stage),
        )
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Usage {
    batch: String,
    limit: u32,
    remaining: u32,
    repository: String,
    sha: String,
    run: u64,
    plan: String,
    plan_attempt: u64,
    attempt: u64,
}

fn usage_files(directory: &Path) -> Result<BTreeMap<String, PathBuf>> {
    let entries = match fs::read_dir(directory) {
        Ok(entries) => entries,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(BTreeMap::new()),
        Err(e) => return Err(e.into()),
    };
    let mut files = BTreeMap::new();
    for entry in entries {
        let entry = entry?;
        if !entry.path().is_dir() {
            continue;
        }
        let receipt = entry.path().join("usage.json");
        if receipt.try_exists()? {
            let name = entry
                .file_name()
                .into_string()
                .map_err(|_| "invalid usage directory")?;
            files.insert(name, receipt);
        }
    }
    Ok(files)
}

fn phase_shares(workers: &Workers, phase: Phase, balance: u32) -> Result<BTreeMap<&str, u32>> {
    let reserved: Vec<_> = workers
        .iter()
        .filter(|(_, w)| w.wave == phase.0 && w.phase() >= phase)
        .collect();
    let weights: Vec<_> = reserved.iter().map(|(_, worker)| worker.seconds).collect();
    let mut child = Command::new("chrono-ci")
        .arg("allocate-weighted-seconds")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let sent = serde_json::to_writer(
        child.stdin.take().ok_or("missing chrono-ci stdin")?,
        &json!({"seconds": balance, "weights": weights}),
    );
    let result = child.wait_with_output()?;
    sent?;
    if !result.status.success() {
        return Err("Omega compute allowance exhausted before the next wave".into());
    }
    let shares: Vec<u32> = serde_json::from_slice(&result.stdout)?;
    if shares.len() != reserved.len()
        || shares.contains(&0)
        || shares.iter().try_fold(0u32, |sum, s| sum.checked_add(*s)) != Some(balance)
    {
        return Err("invalid weighted allowance response".into());
    }
    Ok(reserved
        .into_iter()
        .zip(shares)
        .filter(|((_, w), _)| w.phase() == phase)
        .map(|((id, _), share)| (id.as_str(), share))
        .collect())
}

fn replay(
    workers: &Workers,
    origin: &crate::origin::Origin,
    current_attempt: u64,
    directory: &Path,
    before: Option<Phase>,
) -> Result<u32> {
    let mut balance = workers
        .values()
        .try_fold(0u32, |sum, w| sum.checked_add(w.seconds))
        .filter(|total| (1..=7200).contains(total))
        .ok_or("invalid Omega plan compute allowance")?;
    let earlier: BTreeMap<_, _> = workers
        .iter()
        .filter(|(_, w)| before.is_none_or(|phase| w.phase() < phase))
        .collect();
    let receipts = usage_files(directory)?;
    if !receipts.keys().eq(earlier.keys().copied()) {
        return Err("missing or unexpected Omega compute charges".into());
    }
    let phases: BTreeSet<_> = earlier.values().map(|worker| worker.phase()).collect();
    for prior in phases {
        // Every peer receives its share of the same pre-phase balance.
        for (id, limit) in phase_shares(workers, prior, balance)? {
            let usage: Usage = serde_json::from_slice(&fs::read(&receipts[id])?)?;
            if usage.batch != id
                || usage.limit != limit
                || usage.repository != origin.repository
                || usage.sha != origin.sha
                || usage.plan != origin.plan
                || usage.run != origin.run
                || usage.plan_attempt != origin.attempt
                || !(origin.attempt..=current_attempt).contains(&usage.attempt)
            {
                return Err(format!("invalid Omega compute charge for {id}").into());
            }
            balance = policy::deduct_usage(balance, limit, usage.remaining)
                .ok_or_else(|| format!("invalid Omega compute charge for {id}"))?;
        }
    }
    Ok(balance)
}

pub(super) fn run(args: &[OsString]) -> Result<()> {
    let [plan, batch, directory] = args else {
        return Err("expected prepare-allowance PLAN BATCH USAGE_DIRECTORY".into());
    };
    let batch = batch.to_str().ok_or("invalid batch identifier")?;
    let plan = Path::new(plan);
    let (origin, current_attempt) = read_origin(plan)?;
    let workers: Workers = serde_json::from_slice(&fs::read(plan.with_file_name("workers.json"))?)?;
    let phase = workers.get(batch).ok_or("unknown Omega batch")?.phase();
    let balance = replay(
        &workers,
        &origin,
        current_attempt,
        Path::new(directory),
        Some(phase),
    )?;
    let shares = phase_shares(&workers, phase, balance)?;
    println!(
        "{}",
        shares.get(batch).ok_or("missing Omega batch allowance")?
    );
    Ok(())
}

pub(super) fn final_balance(args: &[OsString]) -> Result<()> {
    let [plan, directory] = args else {
        return Err("expected final-balance PLAN PARTS_DIRECTORY".into());
    };
    let plan = Path::new(plan);
    let (origin, attempt) = read_origin(plan)?;
    let workers: Workers = serde_json::from_slice(&fs::read(plan.with_file_name("workers.json"))?)?;
    let balance = replay(&workers, &origin, attempt, Path::new(directory), None)?;
    println!("{balance}");
    Ok(())
}
