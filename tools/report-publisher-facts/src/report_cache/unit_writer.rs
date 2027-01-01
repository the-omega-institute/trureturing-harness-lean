//! Publish complete Report units without promoting unconfirmed writes.
#![cfg(not(verus_keep_ghost))]

use super::{
    batch::{self, Batch},
    catalog_policy,
    catalog_reader::commit,
    request, unit_packing, unit_plan,
};
use crate::{
    bindings,
    cache::{self, Family},
    policy::report_digest,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, value::RawValue, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::{self, Write},
    path::{Path, PathBuf},
    time::Duration,
};

type Error = Box<dyn std::error::Error>;
type Result<T, E = Error> = std::result::Result<T, E>;

#[derive(Debug)]
enum SaveError {
    Batch(Error),
    Other(Error),
}

impl<E: Into<Error>> From<E> for SaveError {
    fn from(error: E) -> Self {
        Self::Other(error.into())
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    pub(super) source: String,
    pub(super) units: Vec<(String, Value)>,
    pub(super) modules: BTreeMap<String, Value>,
    pub(super) available: BTreeSet<String>,
    pub(super) prepared_facts: BTreeSet<String>,
}

#[derive(Serialize)]
struct Saved {
    confirmed: Vec<String>,
    expected: Option<Vec<String>>,
}

impl Request {
    // An in-process worker needs the confirmed slots only. The expected subset
    // excludes incomplete units and cannot establish a complete assignment.
    pub(super) fn confirmed(
        &self,
        root: &Path,
        environment: &impl Fn(&str) -> String,
        pack: impl FnMut(&Path, &Value) -> Result<Value>,
        attempt: &mut batch::Attempt<'_>,
        wait: impl FnMut(Duration),
    ) -> Result<BTreeSet<String>> {
        match self.save(root, environment, pack, attempt, wait) {
            Ok(saved) => Ok(saved.confirmed.into_iter().collect()),
            Err(SaveError::Batch(error) | SaveError::Other(error)) => Err(error),
        }
    }

    // Read module details only for selected rows. The packer checks the
    // source, reports, projections, traces and facts before replacing output.
    fn pack_input(&self, root: &Path, unit: &Value, output: &Path) -> Result<Value> {
        let fingerprint = unit["fingerprint"]
            .as_str()
            .filter(|s| report_digest(s.as_bytes()))
            .ok_or("invalid module shard fingerprint")?;
        let mut members = Vec::new();
        let mut modules = BTreeMap::new();
        for item in unit["members"]
            .as_array()
            .ok_or("Missing Report unit members")?
        {
            let name = item.as_str().ok_or("Invalid Report unit member")?;
            let module = self
                .modules
                .get(name)
                .ok_or_else(|| format!("Missing Report module {name}"))?;
            if modules.insert(name, module).is_none() {
                members.push(name);
            }
        }
        let facts = match unit.get("facts") {
            None => Vec::new(),
            Some(value) => value
                .as_object()
                .ok_or("Invalid Report unit facts")?
                .keys()
                .collect(),
        };
        Ok(
            json!({"root":root,"modules":modules,"members":members,"output":output,
            "fingerprint":fingerprint,"report_facts":facts}),
        )
    }

    fn save(
        &self,
        root: &Path,
        environment: &impl Fn(&str) -> String,
        mut pack: impl FnMut(&Path, &Value) -> Result<Value>,
        attempt: &mut batch::Attempt<'_>,
        mut wait: impl FnMut(Duration),
    ) -> Result<Saved, SaveError> {
        request::authorize("put-unit", false, environment)?;
        bindings::require_unit_writer(&environment("INPUT_OPERATION"))?;
        commit(&self.source)?;
        let mut slots = BTreeSet::new();
        if self.units.iter().any(|(slot, _)| !slots.insert(slot)) {
            return Err("Duplicate Report write slot".into());
        }
        let plan = unit_plan::plan(&self.units, &self.available, &self.prepared_facts)?;
        let program = PathBuf::from(environment("TRURETURING_REPORT_COMPILER"));
        let mut confirmed = Vec::new();
        for indices in plan.batches {
            if !program.is_absolute() {
                return Err(
                    "Report units require an absolute TRURETURING_REPORT_COMPILER path".into(),
                );
            }
            let dir = tempfile::Builder::new()
                .prefix("report-unit-write-")
                .tempdir()?;
            let mut batch_ids = Vec::with_capacity(indices.len());
            let mut rows = Vec::with_capacity(indices.len());
            for index in indices {
                let unit = &self.units[index].1;
                let id = unit["id"]
                    .as_str()
                    .filter(|s| report_digest(s.as_bytes()))
                    .ok_or("Invalid Report unit ID")?;
                let path = dir.path().join(format!("{id}.tar.gz"));
                let descriptor = pack(&program, &self.pack_input(root, unit, &path)?)?;
                let sha = descriptor["sha256"]
                    .as_str()
                    .ok_or("Missing Report archive digest")?;
                let bytes = descriptor["bytes"]
                    .as_u64()
                    .ok_or("Missing Report archive size")?;
                // Use the same key and length checks as the transport. The
                // upload checks the digest against the bytes it actually sends.
                cache::upload(
                    Family::Unit,
                    id,
                    sha,
                    bytes,
                    &self.source,
                    fs::metadata(&path)?.len(),
                )?;
                rows.push(
                    json!({"id":id,"source":self.source,"path":path,"sha256":sha,
                    "bytes":bytes,"verify_existing":true}),
                );
                batch_ids.push((index, id.to_owned()));
            }
            // A failed pack never exposes a partial group to the service.
            let batch = Batch {
                operation: "put-unit".into(),
                directory: dir.path().into(),
                entries: Value::Array(rows),
                source: None,
            };
            let receipt = batch
                .execute(attempt, &mut wait, environment)
                .map_err(SaveError::Batch)?;
            let saved: BTreeSet<String> = serde_json::from_value(receipt)?;
            for index in unit_plan::acknowledged(&saved, &batch_ids) {
                confirmed.push(self.units[index].0.clone());
            }
        }
        if let Some(index) = plan.error_at {
            return Err(format!("Invalid Report write row at position {index}").into());
        }
        let expected = plan.expected.map(|indices| {
            indices
                .into_iter()
                .map(|i| self.units[i].0.clone())
                .collect()
        });
        Ok(Saved {
            confirmed,
            expected,
        })
    }
}

pub(crate) fn run() -> Result<()> {
    let raw: Box<RawValue> = serde_json::from_reader(io::stdin().lock())
        .map_err(|_| "Invalid Report unit write request")?;
    if !catalog_policy::starts_object(raw.get().as_bytes()) {
        return Err("Expected a Report unit write object".into());
    }
    let request: Request =
        serde_json::from_str(raw.get()).map_err(|_| "Invalid Report unit write request")?;
    drop(raw);
    let result = request.save(
        &env::current_dir()?,
        &|name| env::var(name).unwrap_or_default(),
        unit_packing::pack,
        &mut batch::invoke,
        std::thread::sleep,
    );
    write_reply(result, io::stdout().lock())
}

fn write_reply(result: Result<Saved, SaveError>, mut out: impl Write) -> Result<()> {
    let saved = match result {
        Ok(saved) => saved,
        Err(SaveError::Batch(error)) => {
            // Preserve the batch diagnostic even if stdout is unavailable.
            let _ = out.write_all(b"{\"batch_error\":true}\n");
            return Err(error);
        }
        Err(SaveError::Other(error)) => {
            if let Some(detail) = error
                .downcast_ref::<unit_packing::PackFailure>()
                .and_then(|failure| failure.detail.as_ref())
            {
                writeln!(out, "{detail}")?;
            }
            return Err(error);
        }
    };
    serde_json::to_writer(&mut out, &saved)?;
    writeln!(out)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::{
        batch::Outcome,
        service_tests::{environment, Service, SOURCE},
    };
    use super::*;
    use sha2::{Digest, Sha256};

    fn env(name: &str) -> String {
        match name {
            "TRURETURING_REPORT_COMPILER" => "/fixed/trureturing-compiler-publication".into(),
            "INPUT_OPERATION" => "publish".into(),
            _ => environment(name),
        }
    }

    fn input(count: usize) -> Request {
        let units = (0..count)
            .map(|i| {
                (
                    format!("slot-{i}"),
                    json!({"id":format!("{i:064x}"),"members":["A"],
                "fingerprint":"c".repeat(64),"facts":{"A":"d".repeat(64)}}),
                )
            })
            .collect();
        Request {
            source: SOURCE.into(),
            units,
            modules: BTreeMap::from([
                (
                    "A".into(),
                    json!({"source":"A.lean","build":"build","report":true}),
                ),
                ("unused".into(), Value::Null),
            ]),
            available: BTreeSet::from(["A".into()]),
            prepared_facts: BTreeSet::from(["A".into()]),
        }
    }

    fn pack(program: &Path, req: &Value) -> Result<Value> {
        assert_eq!(program, Path::new(&env("TRURETURING_REPORT_COMPILER")));
        assert_eq!(req["members"], json!(["A"]));
        assert_eq!(req["report_facts"], json!(["A"]));
        assert_eq!(req["modules"].as_object().unwrap().len(), 1);
        let bytes = b"packed reports";
        fs::write(req["output"].as_str().unwrap(), bytes)?;
        Ok(json!({"bytes":bytes.len(),"sha256":format!("{:x}",Sha256::digest(bytes))}))
    }

    #[test]
    fn partial_receipt_retries_only_pending_units_and_does_not_change_expected_slots() -> Result<()>
    {
        let mut req = input(3);
        req.units[2].1 = req.units[0].1.clone();
        let mut calls = 0;
        let mut sleeps = Vec::new();
        let mut dir = PathBuf::new();
        let result = req.save(
            Path::new("/source"),
            &env,
            pack,
            &mut |args, timeout| {
                assert_eq!((&args[0][..], timeout), ("put-unit", 180));
                let rows: Vec<Value> = serde_json::from_slice(&fs::read(&args[1])?)?;
                dir = Path::new(&args[1]).parent().unwrap().to_owned();
                assert!(rows
                    .iter()
                    .all(|row| row["verify_existing"] == true && row["source"] == req.source));
                calls += 1;
                if calls == 1 {
                    assert_eq!(rows.len(), 2);
                    fs::write(&args[2], json!([rows[0]["id"]]).to_string())?;
                    return Ok(Outcome::Timeout);
                }
                assert_eq!(rows.len(), 1);
                assert_eq!(rows[0]["id"], req.units[1].1["id"]);
                Ok(Outcome::Interrupted)
            },
            |delay| sleeps.push(delay),
        );
        let mut out = Vec::new();
        write_reply(result, &mut out)?;
        assert_eq!(calls, 3);
        assert_eq!(sleeps.len(), 2);
        assert!(!dir.exists());
        assert_eq!(
            serde_json::from_slice::<Value>(&out)?,
            json!({
                "confirmed": ["slot-0", "slot-2"],
                "expected": ["slot-0", "slot-1", "slot-2"],
            })
        );
        Ok(())
    }

    #[test]
    fn incomplete_group_cannot_upload_and_retry_can_reuse_prior_acknowledgements() -> Result<()> {
        let req = input(18);
        let service = Service::default();
        let root = Path::new("/source");
        let mut counts = Vec::new();
        let mut directories = Vec::new();
        let mut send = |args: &[String], _| {
            let rows: Vec<Value> = serde_json::from_slice(&fs::read(&args[1])?)?;
            counts.push(rows.len());
            request::dispatch(&service, args, environment)?;
            Ok(Outcome::Complete)
        };
        let mut i = 0;
        let failed = req.save(
            root,
            &env,
            |program, row| {
                directories.push(
                    Path::new(row["output"].as_str().unwrap())
                        .parent()
                        .unwrap()
                        .to_owned(),
                );
                i += 1;
                if i == 18 {
                    return Err("bad trace".into());
                }
                pack(program, row)
            },
            &mut send,
            |_| panic!(),
        );
        let mut out = Vec::new();
        assert_eq!(
            write_reply(failed, &mut out).unwrap_err().to_string(),
            "bad trace"
        );
        assert!(out.is_empty());
        assert_ne!(directories[0], directories[16]);
        assert!(directories.iter().all(|p| !p.exists()));
        let saved = req.save(root, &env, pack, &mut send, |_| panic!());
        write_reply(saved, &mut out)?;
        assert_eq!(counts, [16, 16, 2]);
        let slots: Vec<_> = req.units.iter().map(|(slot, _)| slot).collect();
        assert_eq!(
            serde_json::from_slice::<Value>(&out)?,
            json!({"confirmed": slots, "expected": slots})
        );
        Ok(())
    }

    #[test]
    fn packer_failure_details_reach_the_caller_without_a_batch_marker() {
        use std::os::unix::process::ExitStatusExt;
        for detail in [
            json!({"trace_bytes":[255,0,123]}),
            json!({"errno":13,"filename":"stage","filename2":"out"}),
            json!({"bad_zip_file":"File is not a zip file"}),
        ] {
            let failed = input(1).save(
                Path::new("/source"),
                &env,
                |program, row| {
                    unit_packing::pack_with(program, row, |_, _, mut out, mut err| {
                        writeln!(out, "{detail}")?;
                        writeln!(err, "packing failed")?;
                        Ok(std::process::ExitStatus::from_raw(1 << 8))
                    })
                },
                &mut |_, _| panic!("submitted a failed pack"),
                |_| panic!(),
            );
            let mut out = Vec::new();
            assert_eq!(
                write_reply(failed, &mut out).unwrap_err().to_string(),
                "packing failed"
            );
            assert_eq!(serde_json::from_slice::<Value>(&out).unwrap(), detail);
        }
    }

    #[test]
    fn invalid_batch_receipts_hide_earlier_confirmations() {
        let req = input(17);
        let id = &req.units[16].1["id"];
        let rejected = "Unexpected Report cache write acknowledgement";
        for (receipt, diagnostic) in [
            (json!([req.units[0].1["id"]]).to_string(), rejected.into()),
            (json!([id, id]).to_string(), rejected.into()),
            (
                "[".into(),
                serde_json::from_str::<Vec<String>>("[")
                    .unwrap_err()
                    .to_string(),
            ),
        ] {
            let mut calls = 0;
            let result = req.save(
                Path::new("/source"),
                &env,
                pack,
                &mut |args, timeout| {
                    assert_eq!((&args[0][..], timeout), ("put-unit", 180));
                    let rows: Vec<Value> = serde_json::from_slice(&fs::read(&args[1])?)?;
                    calls += 1;
                    if calls == 1 {
                        assert_eq!(rows.len(), 16);
                        let ids: Vec<_> = rows.iter().map(|row| &row["id"]).collect();
                        fs::write(&args[2], json!(ids).to_string())?;
                    } else {
                        assert_eq!(rows.len(), 1);
                        assert_eq!(&rows[0]["id"], id);
                        fs::write(&args[2], &receipt)?;
                    }
                    Ok(Outcome::Complete)
                },
                |_| panic!("invalid receipts must fail without retrying"),
            );
            let mut out = Vec::new();
            let error = write_reply(result, &mut out).unwrap_err();
            assert_eq!(calls, 2);
            assert_eq!(error.to_string(), diagnostic);
            assert_eq!(out, b"{\"batch_error\":true}\n");
        }
    }

    #[test]
    fn batch_attempt_errors_keep_the_original_io_diagnostic() {
        for kind in [io::ErrorKind::BrokenPipe, io::ErrorKind::PermissionDenied] {
            let result = input(1).save(
                Path::new("/source"),
                &env,
                pack,
                &mut |args, timeout| {
                    assert_eq!((&args[0][..], timeout), ("put-unit", 180));
                    Err(io::Error::new(kind, "upload failed").into())
                },
                |_| panic!("batch errors must fail without retrying"),
            );
            let mut out = Vec::new();
            let error = write_reply(result, &mut out).unwrap_err();
            assert_eq!(error.to_string(), "upload failed");
            assert_eq!(error.downcast_ref::<io::Error>().unwrap().kind(), kind);
            assert_eq!(out, b"{\"batch_error\":true}\n");
        }
    }

    #[test]
    fn publisher_authority_slot_id_and_output_are_checked_before_upload() -> Result<()> {
        let root = Path::new("/source");
        let mut req = input(1);
        for name in [
            "GITHUB_REF_PROTECTED",
            "STRATALINT_CACHE_WRITES",
            "INPUT_OPERATION",
            "TRURETURING_REPORT_COMPILER",
        ] {
            assert!(req
                .save(
                    root,
                    &|k| if k == name { "invalid".into() } else { env(k) },
                    |_, _| panic!(),
                    &mut |_, _| panic!(),
                    |_| panic!()
                )
                .is_err());
        }
        for op in ["reuse", "backfill", "publish"] {
            let e = |k: &str| {
                if k == "INPUT_OPERATION" {
                    op.into()
                } else {
                    env(k)
                }
            };
            let failed = req.save(
                root,
                &e,
                |program, row| {
                    let mut result = pack(program, row)?;
                    result["bytes"] = json!(1);
                    Ok(result)
                },
                &mut |_, _| panic!(),
                |_| panic!(),
            );
            assert_eq!(
                write_reply(failed, io::sink()).unwrap_err().to_string(),
                "Invalid report upload address"
            );
        }
        req.units[0].1["id"] = json!("../other");
        assert!(req
            .save(
                root,
                &env,
                |_, _| panic!(),
                &mut |_, _| panic!(),
                |_| panic!()
            )
            .is_err());
        req.prepared_facts.clear();
        let saved = req.save(
            root,
            &env,
            |_, _| panic!(),
            &mut |_, _| panic!(),
            |_| panic!(),
        );
        let mut out = Vec::new();
        write_reply(saved, &mut out)?;
        assert_eq!(
            serde_json::from_slice::<Value>(&out)?,
            json!({"confirmed": [], "expected": []})
        );
        Ok(())
    }
}
