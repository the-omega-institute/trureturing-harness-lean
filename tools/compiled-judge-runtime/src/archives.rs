#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum PublishedReport {
    Restore,
    Candidate,
    Skip,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == PublishedReport::Restore) <==> (current && (separate || reports) && matching),
    (result == PublishedReport::Candidate) <==> (current && separate && !matching && capture),
    (result == PublishedReport::Skip) <==> (!current || (!separate && !reports)
        || (!matching && (!separate || !capture))),
))]
pub fn published_report(
    current: bool,
    separate: bool,
    reports: bool,
    matching: bool,
    capture: bool,
) -> PublishedReport {
    if !current || (!separate && !reports) {
        PublishedReport::Skip
    } else if matching {
        PublishedReport::Restore
    } else if separate && capture {
        PublishedReport::Candidate
    } else {
        PublishedReport::Skip
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::policy;
    use serde_json::{json, Value};
    use std::collections::{BTreeMap, BTreeSet};
    use std::error::Error;
    use std::fs::File;
    use std::io::{self, BufRead, Read, Write};

    type Candidate = (String, String, Value, Value, Value);
    type Indexed = BTreeMap<String, (Option<String>, Option<(String, String, bool)>)>;

    fn published_reports(request: Value) -> Result<Value, Box<dyn Error>> {
        use super::PublishedReport;
        let (separate, capture, rows): (bool, bool, Indexed) = serde_json::from_value(request)?;
        let mut reasons = BTreeMap::new();
        let mut candidates = BTreeSet::new();
        let mut groups = Vec::<(String, Vec<String>)>::new();
        let mut positions = BTreeMap::new();
        // Keep first-member shard order for bounded downloads and partial failures.
        for (name, (current, published)) in rows {
            let Some((key, owner, reports)) = published else {
                reasons.insert(name, "published-target-unavailable");
                continue;
            };
            let available = current.as_ref().is_some_and(|key| !key.is_empty());
            let matching = current.as_ref() == Some(&key);
            if !available || (!separate && !reports) {
                reasons.insert(name.clone(), "missing-key");
            } else if !matching {
                reasons.insert(name.clone(), "report-key-mismatch");
            }
            match super::published_report(available, separate, reports, matching, capture) {
                PublishedReport::Skip => continue,
                PublishedReport::Candidate => {
                    candidates.insert(name.clone());
                }
                PublishedReport::Restore => {}
            }
            let pos = positions.entry(owner.clone()).or_insert_with(|| {
                groups.push((owner, Vec::new()));
                groups.len() - 1
            });
            groups[*pos].1.push(name);
        }
        Ok(json!([groups, candidates, reasons]))
    }

    fn compiler_owners(request: Value) -> Result<Value, Box<dyn Error>> {
        type Groups = BTreeMap<String, Value>;
        type Current = BTreeMap<String, Option<String>>;
        let (mathlib, version, groups, current): (String, String, Groups, Current) =
            serde_json::from_value(request)?;
        let mut keys = BTreeMap::new();
        let mut requested = BTreeSet::new();
        let mut prefixes = BTreeSet::new();
        for (owner, group) in groups {
            if !crate::inputs::report_name(&owner) {
                return Err("invalid report owner".into());
            }
            let members = group["members"]
                .as_object()
                .ok_or("missing owner members")?;
            for (name, value) in members {
                let key = value.as_str().ok_or("invalid owner key")?;
                let matching = current.get(name).and_then(|v| v.as_deref()) == Some(key);
                let selected = policy::owner_member(
                    crate::inputs::report_name(name),
                    !keys.contains_key(name),
                    key.as_bytes(),
                    matching,
                )
                .ok_or("invalid canonical report member inputs")?;
                keys.insert(name.clone(), key.to_owned());
                if selected {
                    requested.insert(name.clone());
                    prefixes.insert(owner.clone());
                    // Physical shards can split the planned owner at any namespace boundary.
                    let mut prefix = name.as_str();
                    loop {
                        prefixes.insert(prefix.to_owned());
                        let Some((parent, _)) = prefix.rsplit_once('.') else {
                            break;
                        };
                        prefix = parent;
                    }
                }
            }
        }
        let mut expected = BTreeSet::new();
        for prefix in prefixes {
            expected.insert(format!("{version}-{prefix}.tar.gz-report"));
            expected.insert(format!("{mathlib}-{prefix}.tar.gz-report"));
            expected.insert(format!("{mathlib}-{prefix}-report"));
        }
        Ok(json!([keys, requested, expected]))
    }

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
                "report-unit-row" => crate::inputs::unit_row(request).unwrap_or(Value::Null),
                "report-index" => published_reports(request).unwrap_or(Value::Null),
                "report-owners" => compiler_owners(request).unwrap_or(Value::Null),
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
                "report-projections" => {
                    crate::report_shard::project(request).unwrap_or(Value::Null)
                }
                "report-shard" | "report-projection-shard" => {
                    match crate::report_shard::verify(request, op == "report-projection-shard") {
                        Ok(result) => result,
                        Err(_) => json!({"error":"invalid report shard"}),
                    }
                }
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
}
