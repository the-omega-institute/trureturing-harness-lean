use crate::{policy, Result};
use serde::Deserialize;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{env, ffi::OsString, fmt::Write as _, fs, io::Write, path::Path, process::Command};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Origin {
    repository: String,
    sha: String,
    run: u64,
    attempt: u64,
    plan: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Balance {
    limit: u32,
    remaining: u32,
}

pub(super) fn run(args: &[OsString]) -> Result<()> {
    let [plan, batch, timer, allocation, destination] = args else {
        return Err("expected charge PLAN BATCH TIMER ALLOCATION DESTINATION".into());
    };
    let plan = Path::new(plan);
    let destination = Path::new(destination);
    let origin_file = plan.with_file_name("origin.json");
    let origin: Origin = serde_json::from_slice(&fs::read(origin_file)?)?;
    let digest = format!("{:x}", Sha256::digest(fs::read(plan)?));
    let run = env::var("GITHUB_RUN_ID")?.parse::<u64>()?;
    let attempt = env::var("GITHUB_RUN_ATTEMPT")?.parse::<u64>()?;
    let artifact = format!("omega-consumer-plan-{}", origin.attempt);
    let matching_plan = origin.plan == digest
        && origin.sha == env::var("GITHUB_SHA")?
        && origin.repository == env::var("GITHUB_REPOSITORY")?
        && origin.run == run;
    if !policy::admit_charge_origin(
        matching_plan,
        artifact == env::var("OMEGA_PLAN_ARTIFACT")?,
        origin.attempt,
        attempt,
    ) {
        return Err("selected Omega plan differs from the artifact, run or commit".into());
    }
    let batch = batch.to_str().ok_or("invalid batch identifier")?;
    let result = Command::new("chrono-ci")
        .args(["budget-seconds", "charge"])
        .arg(timer)
        .arg("7200")
        .arg(allocation)
        .output()?;
    if !result.status.success() {
        return Err(format!(
            "invalid remaining Omega compute time: {}",
            String::from_utf8_lossy(&result.stderr).trim()
        )
        .into());
    }
    let balance: Balance = serde_json::from_slice(&result.stdout)?;
    if !policy::admit_usage_balance(balance.remaining, balance.limit) {
        return Err("invalid Omega charge response".into());
    }
    let record = json!({"attempt": attempt, "batch": batch, "limit": balance.limit,
                        "plan": origin.plan, "plan_attempt": origin.attempt,
                        "remaining": balance.remaining, "repository": origin.repository,
                        "run": run, "sha": origin.sha});
    let parent = destination
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut staged = tempfile::NamedTempFile::new_in(parent)?;
    // Existing receipts escape non-printable ASCII and Unicode as UTF-16 code units.
    let mut encoded = String::new();
    for unit in serde_json::to_string(&record)?.encode_utf16() {
        if unit < 0x7f {
            encoded.push(char::from(unit as u8));
        } else {
            write!(encoded, "\\u{unit:04x}")?;
        }
    }
    encoded.push('\n');
    staged.write_all(encoded.as_bytes())?;
    staged.persist(destination)?;
    Ok(())
}
