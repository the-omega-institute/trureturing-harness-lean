//! Recover unit and catalog checkpoints across bounded Report cache calls.
#![cfg(not(verus_keep_ghost))]
use super::{receipt, request};
use crate::{child::Managed, policy::report_digest};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    fmt::Write,
    fs,
    io::{self, Seek},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    thread,
    time::Duration,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Batch {
    pub(super) operation: String,
    pub(super) directory: PathBuf,
    pub(super) entries: Value,
    pub(super) source: Option<String>,
}

#[derive(PartialEq, Debug, Clone, Copy)]
pub(super) enum Outcome {
    Complete,
    Interrupted,
    Timeout,
}

// Only the current publisher reads the private request. Managed reaps its
// HTTP workers before the caller inspects any output or starts another read.
pub(super) fn start(args: &[String]) -> io::Result<Managed> {
    let mut input = tempfile::tempfile()?;
    serde_json::to_writer(&mut input, args).map_err(io::Error::other)?;
    input.rewind()?;
    Ok(Managed(
        Command::new(env::current_exe()?)
            .arg("report-cache")
            .stdin(input)
            .stdout(Stdio::from(io::stderr()))
            .spawn()?,
    ))
}

pub(super) fn invoke(args: &[String], seconds: u64) -> Result<Outcome> {
    Ok(match start(args)?.wait_for(seconds)? {
        None => Outcome::Timeout,
        Some(status) if status.success() => Outcome::Complete,
        Some(_) => Outcome::Interrupted,
    })
}

pub(super) fn canonical(value: impl serde::Serialize) -> Result<Vec<u8>> {
    // Preserve sorted compact JSON, ASCII escaping and the final newline.
    let json = serde_json::to_string(&value)?;
    let mut text = String::with_capacity(json.len() + 1);
    for unit in json.encode_utf16() {
        if unit >= 127 {
            write!(text, "\\u{unit:04x}")?;
        } else {
            text.push(unit as u8 as char);
        }
    }
    text.push('\n');
    Ok(text.into_bytes())
}

pub(super) fn prepare(path: &Path, value: impl serde::Serialize, receipt: &Path) -> Result<()> {
    fs::write(path, canonical(value)?)?;
    match fs::remove_file(receipt) {
        Err(e) if e.kind() != io::ErrorKind::NotFound => Err(e.into()),
        _ => Ok(()),
    }
}

fn verified_bytes(family: &str, hits: &serde_json::Map<String, Value>) {
    let sizes = hits
        .values()
        .filter(|row| {
            row["sha256"]
                .as_str()
                .is_some_and(|s| report_digest(s.as_bytes()))
        })
        .filter_map(|row| row["bytes"].as_u64().filter(|&n| n > 0));
    let (count, bytes) = sizes.fold((0usize, 0u128), |(n, sum), size| {
        (n + 1, sum + u128::from(size))
    });
    eprintln!(
        r#"Report cache verified bytes {{"family":"{family}","blobs":{count},"bytes":{bytes}}}"#
    );
}

pub(super) type Attempt<'a> = dyn FnMut(&[String], u64) -> Result<Outcome> + 'a;

impl Batch {
    pub(super) fn execute(
        self,
        attempt: &mut Attempt<'_>,
        wait: impl FnMut(Duration),
        environment: impl Fn(&str) -> String,
    ) -> Result<Value> {
        let op = self.operation.as_str();
        let catalog = matches!(op, "get-catalog" | "get-catalog-base");
        let writing = matches!(op, "put-unit" | "put-catalog");
        if (!catalog && !writing && !matches!(op, "get-unit" | "get-unit-assigned"))
            || (self.source.is_some() && !catalog)
        {
            return Err("Invalid Report batch operation".into());
        }
        let strict = op == "get-catalog-base";
        request::authorize(op, strict && !self.entries.is_array(), &environment)?;
        if writing {
            self.upload(attempt, wait)
        } else {
            self.download(attempt, strict, catalog)
        }
    }

    // The legacy singleton family uses the same bounded read checkpoint.
    // Keep the externally accepted report-cache-batch operations unchanged.
    pub(super) fn facets(
        directory: &Path,
        keys: Vec<&str>,
        attempt: &mut Attempt<'_>,
    ) -> Result<Value> {
        Self {
            operation: "get".into(),
            directory: directory.to_owned(),
            entries: json!(keys),
            source: None,
        }
        .download(attempt, false, false)
    }

    fn download(self, attempt: &mut Attempt<'_>, strict: bool, catalog: bool) -> Result<Value> {
        let requested: BTreeSet<&str> = match &self.entries {
            Value::Array(ids) => ids
                .iter()
                .map(|id| id.as_str().ok_or("Invalid Report key"))
                .collect::<std::result::Result<_, _>>()?,
            Value::Object(map) => map.keys().map(String::as_str).collect(),
            _ => return Err("Invalid Report batch input".into()),
        };
        let request = self.directory.join("requested.json");
        let receipt = self.directory.join("hits.json");
        prepare(&request, &self.entries, &receipt)?;
        let facet = self.operation == "get";
        let mut args = vec![
            self.operation,
            request.to_str().ok_or("Invalid Report batch path")?.into(),
            self.directory
                .to_str()
                .ok_or("Invalid Report batch path")?
                .into(),
        ];
        if let Some(source) = self.source.filter(|s| !s.is_empty()) {
            args.push(source);
        }
        let outcome = attempt(&args, 120)?;
        if !receipt::read_checkpoint(strict, outcome == Outcome::Complete, receipt.is_file()) {
            return Err(match outcome {
                Outcome::Timeout => "Report cache read timed out",
                Outcome::Interrupted => "Report cache read interrupted",
                Outcome::Complete => "Missing Report cache receipt",
            }
            .into());
        }
        let hits: Value = serde_json::from_slice(&fs::read(receipt)?)?;
        let map = hits
            .as_object()
            .filter(|map| map.keys().all(|key| requested.contains(key.as_str())))
            .ok_or("Unexpected Report cache receipt")?;
        verified_bytes(
            if catalog {
                "catalog"
            } else if facet {
                "legacy-facet"
            } else {
                "unit"
            },
            map,
        );
        Ok(hits)
    }

    fn upload(self, attempt: &mut Attempt<'_>, mut wait: impl FnMut(Duration)) -> Result<Value> {
        let rows = self.entries.as_array().ok_or("Invalid Report uploads")?;
        // An updated row retains the first insertion position of its identity.
        let mut pending = BTreeMap::new();
        let mut order = Vec::new();
        for row in rows {
            let id = row["id"].as_str().ok_or("Missing Report upload id")?;
            if pending.insert(id, row).is_none() {
                order.push(id);
            }
        }
        let request = self.directory.join("uploads.json");
        let receipt = self.directory.join("confirmed.json");
        let args = [
            self.operation,
            request.to_str().ok_or("Invalid Report batch path")?.into(),
            receipt.to_str().ok_or("Invalid Report batch path")?.into(),
        ];
        let mut confirmed = BTreeSet::new();
        let mut rounds = 0;
        loop {
            let unresolved: Vec<_> = order.iter().filter_map(|key| pending.get(key)).collect();
            prepare(&request, unresolved, &receipt)?;
            rounds += 1;
            let outcome = attempt(&args, 180)?;
            if receipt.is_file() {
                let saved: Vec<String> = serde_json::from_slice(&fs::read(&receipt)?)?;
                let mut seen = BTreeSet::new();
                for key in &saved {
                    if !receipt::accept_ack(pending.contains_key(key.as_str()), !seen.insert(key)) {
                        return Err("Unexpected Report cache write acknowledgement".into());
                    }
                }
                for key in saved {
                    pending.remove(key.as_str());
                    confirmed.insert(key);
                }
            }
            let delay = receipt::retry_delay(rounds, pending.len());
            eprintln!("Report {} attempt {rounds}/3 {outcome:?}, confirmed {}, pending {}, retry seconds {}",
                args[0], confirmed.len(), pending.len(), delay.unwrap_or(0));
            let Some(seconds) = delay else {
                break;
            };
            wait(Duration::from_secs(seconds));
        }
        Ok(json!(confirmed))
    }
}

pub(crate) fn run() -> Result<()> {
    let batch: Batch =
        serde_json::from_reader(io::stdin().lock()).map_err(|_| "Invalid Report batch request")?;
    let result = batch.execute(&mut invoke, thread::sleep, |key| {
        env::var(key).unwrap_or_default()
    })?;
    println!("{result}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::service_tests::{environment, row, Service};
    use super::*;

    fn batch(dir: &Path, op: &str, entries: Value) -> Batch {
        Batch {
            directory: dir.into(),
            operation: op.into(),
            entries,
            source: None,
        }
    }

    #[test]
    fn only_pending_rows_survive_an_interrupted_write_and_lost_ack() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let service = Service::default();
        let a = "f".repeat(64);
        let b = "1".repeat(64);
        let first = row(root, &a, b"first");
        let last = row(root, &b, b"last");
        let receipt = root.join("confirmed.json");
        fs::write(&receipt, b"stale").unwrap();
        let mut calls = 0;
        let mut delays = vec![];
        let entries = json!([{"id":a}, last, first]);
        let result = batch(root, "put-unit", entries)
            .execute(
                &mut |args, seconds| {
                    assert_eq!(seconds, 180);
                    assert!(!receipt.exists());
                    calls += 1;
                    let input: Value = serde_json::from_slice(&fs::read(&args[1])?)?;
                    if calls == 1 {
                        assert_eq!(input, json!([first, last]));
                        fs::write(&receipt, json!([a]).to_string())?;
                        return Ok(Outcome::Timeout);
                    }
                    assert_eq!(input, json!([last]));
                    if calls == 2 {
                        return Ok(Outcome::Interrupted);
                    }
                    request::dispatch(&service, args, environment)?;
                    Ok(Outcome::Complete)
                },
                |d| delays.push(d.as_secs()),
                environment,
            )
            .unwrap();
        assert_eq!(delays, [1, 2]);
        assert_eq!(calls, 3);
        assert_eq!(result, json!([b, a]));
        let hits = batch(root, "get-unit", json!([b]))
            .execute(
                &mut |args, seconds| {
                    assert_eq!(seconds, 120);
                    request::dispatch(&service, args, environment)?;
                    Ok(Outcome::Interrupted)
                },
                |_| panic!(),
                environment,
            )
            .unwrap();
        assert_eq!(hits[&b]["sha256"], last["sha256"]);
        assert_eq!(fs::read(root.join(format!("{b}.tar.gz"))).unwrap(), b"last");
    }

    #[test]
    fn bad_acknowledgements_never_reach_another_write() {
        let tmp = tempfile::tempdir().unwrap();
        for invalid in [json!(["x", "x"]), json!(["y"]), json!({})] {
            let mut calls = 0;
            let result = batch(tmp.path(), "put-catalog", json!([{"id":"x"}])).execute(
                &mut |args, _| {
                    calls += 1;
                    fs::write(&args[2], invalid.to_string())?;
                    Ok(Outcome::Complete)
                },
                |_| panic!(),
                environment,
            );
            assert!(result.is_err());
            assert_eq!(calls, 1);
        }
    }

    #[test]
    fn source_and_strictness_survive_interruptions_and_reuse_of_scratch_space() {
        let tmp = tempfile::tempdir().unwrap();
        for (op, outcome, hit, ok) in [
            ("get-catalog", Outcome::Timeout, Some("x"), true),
            ("get-catalog-base", Outcome::Timeout, Some("x"), false),
            ("get-catalog-base", Outcome::Complete, Some("x"), true),
            ("get-catalog", Outcome::Interrupted, None, false),
            ("get-catalog", Outcome::Complete, Some("y"), false),
        ] {
            let mut read = batch(tmp.path(), op, json!(["x"]));
            read.source = Some("a".repeat(40));
            let result = read.execute(
                &mut |args, _| {
                    assert_eq!(args[3], "a".repeat(40));
                    let receipt = Path::new(&args[2]).join("hits.json");
                    assert!(!receipt.exists());
                    if let Some(key) = hit {
                        fs::write(receipt, json!({key:{}}).to_string())?;
                    }
                    Ok(outcome)
                },
                |_| panic!(),
                environment,
            );
            assert_eq!(result.is_ok(), ok);
        }
    }
}
