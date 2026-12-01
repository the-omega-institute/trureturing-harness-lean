use crate::{policy, Result};
use serde::Deserialize;
use serde_json::json;
use std::{ffi::OsString, fmt::Write as _, io::Write, path::Path, process::Command};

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
    let (origin, attempt) = crate::origin::read_origin(plan)?;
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
                        "run": origin.run, "sha": origin.sha});
    write_receipt(destination, &record)
}

pub(super) fn write_receipt(destination: &Path, record: &serde_json::Value) -> Result<()> {
    let parent = destination
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut staged = tempfile::NamedTempFile::new_in(parent)?;
    // Existing receipts escape non-printable ASCII and Unicode as UTF-16 code units.
    let mut encoded = String::new();
    for unit in serde_json::to_string(record)?.encode_utf16() {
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
