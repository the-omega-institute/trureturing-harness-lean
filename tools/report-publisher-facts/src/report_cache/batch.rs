//! Recover unit and catalog checkpoints across bounded Report cache calls.
#![cfg(not(verus_keep_ghost))]
use super::{receipt, request};
use crate::{child::Managed, policy::report_digest, report_shard::InstallMask};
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
    start_with_mask(args, None)
}

pub(super) fn start_with_mask(args: &[String], mask: Option<&InstallMask>) -> io::Result<Managed> {
    start_with_log(args, mask, Stdio::from(io::stderr()))
}

fn start_with_log(args: &[String], mask: Option<&InstallMask>, log: Stdio) -> io::Result<Managed> {
    let mut input = tempfile::tempfile()?;
    serde_json::to_writer(&mut input, args).map_err(io::Error::other)?;
    input.rewind()?;
    let mut command = Command::new(env::current_exe()?);
    if let Some(mask) = mask {
        mask.restore_in_child(&mut command);
    }
    Ok(Managed(
        command
            .arg("report-cache")
            .stdin(input)
            .stdout(log)
            .spawn()?,
    ))
}

pub(super) fn invoke(args: &[String], seconds: u64) -> Result<Outcome> {
    Ok(outcome(start(args)?.wait_for(seconds)?))
}

// A signal sent only to the final worker must also stop and reap its
// downloader. The lane holds a pending signal until its tempdirs drop.
pub(super) fn final_read(
    args: &[String],
    seconds: u64,
    pending: &mut Option<InstallMask>,
) -> Result<Outcome> {
    guarded_read(seconds, pending, |mask| start_with_mask(args, Some(mask)))
}

// Standalone Report restores and backfill retain the historical singleton
// diagnostics on stdout. A lane reserves stdout for its JSON reply.
pub(super) fn facet_read(
    args: &[String],
    seconds: u64,
    pending: &mut Option<InstallMask>,
) -> Result<Outcome> {
    guarded_read(seconds, pending, |mask| {
        start_with_log(args, Some(mask), Stdio::inherit())
    })
}

pub(super) fn guarded_read(
    seconds: u64,
    pending: &mut Option<InstallMask>,
    start: impl FnOnce(&InstallMask) -> io::Result<Managed>,
) -> Result<Outcome> {
    let mask = InstallMask::block()?;
    let result = start(&mask).and_then(|child| {
        let deadline = std::time::Instant::now() + Duration::from_secs(seconds);
        child.wait_checked(deadline, || mask.check())
    });
    if mask.check().is_err() {
        *pending = Some(mask);
        return Err(super::unit_install::Cancelled.into());
    }
    Ok(outcome(result?))
}

fn outcome(status: Option<std::process::ExitStatus>) -> Outcome {
    match status {
        None => Outcome::Timeout,
        Some(status) if status.success() => Outcome::Complete,
        Some(_) => Outcome::Interrupted,
    }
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

fn verified_bytes(family: &str, hits: &serde_json::Map<String, Value>, standalone: bool) {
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
    let message = format!(
        r#"Report cache verified bytes {{"family":"{family}","blobs":{count},"bytes":{bytes}}}"#
    );
    if standalone {
        println!("{message}");
    } else {
        eprintln!("{message}");
    }
}

pub(super) type Attempt<'a> = dyn FnMut(&[String], u64) -> Result<Outcome> + 'a;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Mirror {
    units: Vec<Value>,
    names: Vec<String>,
    path: PathBuf,
    descriptor: Value,
}

impl Batch {
    pub(super) fn execute(
        self,
        attempt: &mut Attempt<'_>,
        wait: impl FnMut(Duration),
        environment: impl Fn(&str) -> String,
    ) -> Result<Value> {
        if self.operation == "mirror-unit" {
            return self.mirror(attempt, wait, environment);
        }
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
            self.download(attempt, strict, catalog, false)
        }
    }

    // The legacy singleton family uses the same bounded read checkpoint.
    // Keep the externally accepted report-cache-batch operations unchanged.
    pub(super) fn facets(
        directory: &Path,
        keys: Vec<&str>,
        attempt: &mut Attempt<'_>,
        standalone: bool,
    ) -> Result<Value> {
        Self {
            operation: "get".into(),
            directory: directory.to_owned(),
            entries: json!(keys),
            source: None,
        }
        .download(attempt, false, false, standalone)
    }

    fn mirror(
        self,
        attempt: &mut Attempt<'_>,
        wait: impl FnMut(Duration),
        environment: impl Fn(&str) -> String,
    ) -> Result<Value> {
        let source = self
            .source
            .as_deref()
            .filter(|s| crate::policy::report_hex(s.as_bytes(), 40))
            .ok_or("Invalid Report mirror source")?;
        let Mirror {
            units,
            mut names,
            path,
            descriptor,
        } = serde_json::from_value(self.entries)?;
        let mut rows = Vec::with_capacity(units.len());
        for unit in &units {
            let members = unit["members"]
                .as_array()
                .ok_or("Missing Report unit members")?;
            rows.push((serde_json::to_vec(members)?, unit.get("facts").is_some()));
        }
        // The plan uses a sorted tuple. Only the physical coverage check uses sets.
        names.sort_unstable();
        let requested = serde_json::to_vec(&names)?;
        let Some(index) = super::unit_plan::mirror_slot(&rows, &requested) else {
            return Ok(json!([]));
        };
        names.dedup();
        let members: BTreeSet<String> = serde_json::from_value(descriptor["members"].clone())?;
        if !crate::inspector_rows::equal_bytes(
            &serde_json::to_vec(&names)?,
            &serde_json::to_vec(&members)?,
        ) {
            return Ok(json!([]));
        }
        let expected = units[index]["fingerprint"]
            .as_str()
            .ok_or("Missing Report unit fingerprint")?;
        let Some(fingerprint) = descriptor["fingerprint"].as_str() else {
            return Ok(json!([]));
        };
        if !crate::inspector_rows::equal_bytes(expected.as_bytes(), fingerprint.as_bytes()) {
            return Ok(json!([]));
        }
        let sha = descriptor
            .get("sha256")
            .ok_or("Missing Report archive digest")?;
        let bytes = descriptor
            .get("bytes")
            .ok_or("Missing Report archive length")?;
        let id = units[index]["id"]
            .as_str()
            .filter(|id| report_digest(id.as_bytes()))
            .ok_or("Invalid Report mirror identity")?;
        request::authorize("put-unit", false, &environment)?;
        let batch = Batch {
            operation: "put-unit".into(),
            directory: self.directory,
            entries: json!([{"id":id, "path":path, "source":source, "sha256":sha,
                             "bytes":bytes, "verify_existing":true}]),
            source: None,
        };
        let saved: BTreeSet<String> = serde_json::from_value(batch.upload(attempt, wait)?)?;
        let confirmed = super::unit_plan::acknowledged(&saved, &[(index, id.to_owned())]);
        if confirmed.is_empty() {
            return Ok(json!([]));
        }
        Ok(json!(names))
    }

    fn download(
        self,
        attempt: &mut Attempt<'_>,
        strict: bool,
        catalog: bool,
        standalone: bool,
    ) -> Result<Value> {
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
            standalone,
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
    use super::super::service_tests::{environment, row, Service, SOURCE};
    use super::*;

    fn batch(dir: &Path, op: &str, entries: Value) -> Batch {
        Batch {
            directory: dir.into(),
            operation: op.into(),
            entries,
            source: None,
        }
    }

    fn mirror(root: &Path) -> (Batch, Value) {
        let upload = row(root, &"b".repeat(64), b"archive\x00\xff");
        let fingerprint = "e".repeat(64);
        let entries = json!({
            "units": [{"id": upload["id"], "members": ["A", "B"], "fingerprint": fingerprint}],
            "names": ["B", "A"],
            "path": upload["path"],
            "descriptor": {
                "members": ["B", "A", "B"], "fingerprint": fingerprint,
                "sha256": upload["sha256"], "bytes": upload["bytes"]
            }
        });
        let mut request = batch(root, "mirror-unit", entries);
        request.source = Some(SOURCE.into());
        (request, upload)
    }

    #[test]
    fn mirror_confirms_sorted_members_from_the_last_exact_unit_after_interruption() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let service = Service::default();
        let (mut request, mut upload) = mirror(root);
        upload["verify_existing"] = json!(true);
        let selected = request.entries["units"][0].clone();
        let mut earlier = selected.clone();
        earlier["id"] = json!("a".repeat(64));
        let mut reversed = earlier.clone();
        reversed["members"] = json!(["B", "A"]);
        request.entries["units"] = json!([earlier, selected, reversed]);
        let mut calls = 0;
        let result = request
            .execute(
                &mut |args, seconds| {
                    calls += 1;
                    assert_eq!(seconds, 180);
                    assert_eq!(args[0], "put-unit");
                    let rows: Value = serde_json::from_slice(&fs::read(&args[1])?)?;
                    assert_eq!(rows, json!([upload]));
                    request::dispatch(&service, args, environment)?;
                    Ok(Outcome::Interrupted)
                },
                |_| panic!("A confirmed upload must not retry"),
                environment,
            )
            .unwrap();
        assert_eq!(calls, 1);
        assert_eq!(result, json!(["A", "B"]));
        let id = upload["id"].as_str().unwrap();
        let hits = batch(root, "get-unit", json!([id]))
            .execute(
                &mut |args, _| {
                    request::dispatch(&service, args, environment)?;
                    Ok(Outcome::Complete)
                },
                |_| panic!(),
                environment,
            )
            .unwrap();
        assert_eq!(hits[id]["sha256"], upload["sha256"]);
        let data = fs::read(root.join(format!("{id}.tar.gz"))).unwrap();
        assert_eq!(data, b"archive\x00\xff");
    }

    #[test]
    fn mirror_skips_incomplete_or_mismatched_groups_before_upload() {
        let tmp = tempfile::tempdir().unwrap();
        let (request, _) = mirror(tmp.path());
        for (field, value) in [
            ("/units", json!([])),
            ("/names", json!(["A"])),
            ("/names", json!(["A", "B", "A"])),
            ("/units/0/members", json!(["B", "A"])),
            ("/units/0/members", json!(["A", "B", "C"])),
            ("/descriptor/members", json!(["A"])),
            ("/descriptor/members", json!(["A", "B", "C"])),
            ("/descriptor/fingerprint", json!("d".repeat(64))),
        ] {
            let mut candidate = batch(tmp.path(), "mirror-unit", request.entries.clone());
            candidate.source = request.source.clone();
            *candidate.entries.pointer_mut(field).unwrap() = value;
            assert_skipped(candidate);
        }
        let mut missing = request;
        missing.entries["descriptor"]
            .as_object_mut()
            .unwrap()
            .remove("fingerprint");
        assert_skipped(missing);
    }

    fn assert_skipped(request: Batch) {
        let result = request
            .execute(
                &mut |_, _| panic!("Unmatched archive reached put-unit"),
                |_| panic!(),
                environment,
            )
            .unwrap();
        assert_eq!(result, json!([]));
    }

    #[test]
    fn mirror_never_falls_back_when_the_last_exact_unit_has_facts_or_a_new_fingerprint() {
        let tmp = tempfile::tempdir().unwrap();
        for update in [
            json!({"facts": null}),
            json!({"facts": {}}),
            json!({"fingerprint": "c".repeat(64)}),
        ] {
            let (mut request, _) = mirror(tmp.path());
            let mut last = request.entries["units"][0].clone();
            last["id"] = json!("a".repeat(64));
            last.as_object_mut()
                .unwrap()
                .extend(update.as_object().unwrap().clone());
            request.entries["units"].as_array_mut().unwrap().push(last);
            assert_skipped(request);
        }
    }

    #[test]
    fn mirror_requires_fresh_confirmation_and_retries_a_lost_receipt() {
        let tmp = tempfile::tempdir().unwrap();
        for recover in [false, true] {
            let (request, mut upload) = mirror(tmp.path());
            upload["verify_existing"] = json!(true);
            let service = Service::default();
            let mut calls = 0;
            let mut delays = vec![];
            let result = request
                .execute(
                    &mut |args, _| {
                        calls += 1;
                        assert_eq!(args[0], "put-unit");
                        assert!(!Path::new(&args[2]).exists());
                        let rows: Value = serde_json::from_slice(&fs::read(&args[1])?)?;
                        assert_eq!(rows, json!([upload]));
                        if recover {
                            request::dispatch(&service, args, environment)?;
                            if calls == 1 {
                                fs::remove_file(&args[2])?;
                                return Ok(Outcome::Timeout);
                            }
                        } else {
                            fs::write(&args[2], b"[]")?;
                        }
                        Ok(Outcome::Complete)
                    },
                    |delay| delays.push(delay.as_secs()),
                    environment,
                )
                .unwrap();
            if recover {
                assert_eq!(result, json!(["A", "B"]));
                assert_eq!(delays, [1]);
                assert_eq!(calls, 2);
            } else {
                assert_eq!(result, json!([]));
                assert_eq!(delays, [1, 2]);
                assert_eq!(calls, 3);
            }
        }
    }

    #[test]
    fn mirror_propagates_an_unrelated_upload_receipt() {
        let tmp = tempfile::tempdir().unwrap();
        let (request, _) = mirror(tmp.path());
        let error = request
            .execute(
                &mut |args, _| {
                    fs::write(&args[2], json!(["a".repeat(64)]).to_string())?;
                    Ok(Outcome::Complete)
                },
                |_| panic!("Invalid acknowledgements must stop retries"),
                environment,
            )
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            "Unexpected Report cache write acknowledgement"
        );
    }

    #[test]
    fn mirror_reads_only_the_selected_fingerprint_and_requires_archive_metadata() {
        let tmp = tempfile::tempdir().unwrap();
        let (mut request, _) = mirror(tmp.path());
        request.entries["units"]
            .as_array_mut()
            .unwrap()
            .push(json!({"members":["C"]}));
        let service = Service::default();
        let result = request
            .execute(
                &mut |args, _| {
                    request::dispatch(&service, args, environment)?;
                    Ok(Outcome::Complete)
                },
                |_| panic!(),
                environment,
            )
            .unwrap();
        assert_eq!(result, json!(["A", "B"]));
        for (pointer, field) in [
            ("/units/0", "fingerprint"),
            ("/descriptor", "bytes"),
            ("/descriptor", "sha256"),
        ] {
            let (mut request, _) = mirror(tmp.path());
            request
                .entries
                .pointer_mut(pointer)
                .unwrap()
                .as_object_mut()
                .unwrap()
                .remove(field);
            let error = request
                .execute(&mut |_, _| panic!(), |_| panic!(), environment)
                .unwrap_err();
            assert!(error.to_string().starts_with("Missing Report"));
        }
    }

    #[test]
    fn mirror_requires_source_directory_and_publisher_authority() {
        let tmp = tempfile::tempdir().unwrap();
        let (mut missing, _) = mirror(tmp.path());
        missing.source = None;
        assert!(missing
            .execute(&mut |_, _| panic!(), |_| panic!(), environment)
            .is_err());
        let (protected, _) = mirror(tmp.path());
        let invalid =
            json!({"operation":"mirror-unit","source":SOURCE,"entries":protected.entries});
        assert!(serde_json::from_value::<Batch>(invalid).is_err());
        let denied = protected.execute(&mut |_, _| panic!(), |_| panic!(), |_| String::new());
        assert!(denied
            .unwrap_err()
            .to_string()
            .contains("protected report publisher"));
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
