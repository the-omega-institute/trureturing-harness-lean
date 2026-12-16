use crate::policy;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fs::File;
use std::io::{self, BufRead, Read, Write};

type Candidate = (String, String, Value, Value, Value);

fn candidates(rows: Vec<Candidate>) -> Value {
    // Preserve Release priority for matching mirrors. Never select a group
    // whose verified sources disagree on the archive address.
    let mut selected = BTreeMap::new();
    let mut conflicts = BTreeSet::new();
    for (group, tag, state, size, digest) in rows {
        let Some(size) = size.as_u64().filter(|n| *n >= 75) else {
            continue;
        };
        let Some(key) = digest.as_str().and_then(|d| d.strip_prefix("sha256:")) else {
            continue;
        };
        if state != "uploaded" || !policy::report_digest(key.as_bytes()) {
            continue;
        }
        let (_, previous_size, previous_key) =
            selected
                .entry(group.clone())
                .or_insert((tag, size, key.to_owned()));
        if *previous_size != size || previous_key != key {
            conflicts.insert(group);
        }
    }
    selected.retain(|group, _| !conflicts.contains(group));
    json!(selected)
}

fn fingerprint(path: &str, key: &str) -> bool {
    let mut header = [0; 75];
    File::open(path)
        .and_then(|mut file| file.read_exact(&mut header))
        .is_ok()
        && policy::report_header(&header, key.as_bytes())
}

pub fn run() -> Result<(), Box<dyn Error>> {
    let mut output = io::stdout().lock();
    let mut inspector = None;
    let mut reader = None;
    for line in io::stdin().lock().lines() {
        let (op, request): (String, Value) = serde_json::from_str(&line?)?;
        let result = match op.as_str() {
            "candidates" => candidates(serde_json::from_value(request)?),
            "report-fingerprint" => {
                crate::inputs::shard_fingerprint(request).unwrap_or(Value::Null)
            }
            "report-traces" => crate::report_trace::inspect(request).unwrap_or(Value::Null),
            "report-row" => crate::inputs::shard_row(request).unwrap_or(Value::Null),
            "report-hash-stream" => {
                crate::report_trace::read(&mut reader, request).unwrap_or(Value::Null)
            }
            "report-source" => {
                json!(crate::report_source::verify(&mut inspector, request).unwrap_or(false))
            }
            "report-readings" => crate::report_trace::verify(request).unwrap_or(Value::Null),
            "report-members" => crate::report_shard::members(request).unwrap_or(Value::Null),
            "report-conflicts" => {
                crate::report_shard::conflicts(request, false).unwrap_or(Value::Null)
            }
            "report-install" => {
                crate::report_shard::conflicts(request, true).unwrap_or(Value::Null)
            }
            "report-shard" => match crate::report_shard::verify(request) {
                Ok(result) => result,
                Err(_) => json!({"error":"invalid report shard"}),
            },
            "fingerprint" => {
                let (path, key): (String, String) = serde_json::from_value(request)?;
                json!(fingerprint(&path, &key))
            }
            _ => return Err("unknown report archive operation".into()),
        };
        writeln!(output, "{result}")?;
        output.flush()?;
    }
    Ok(())
}
