#![cfg(not(verus_keep_ghost))]
//! Publish each exact Report key once. A receipt survives an interrupted batch.
use super::blob::{download, lookup, upload};
use super::transport::{https, retry, Failure, Remote, Result};
use super::{Phase, Progress};
use crate::cache::{self, Family, Hit, Stage};
use crate::policy::report_digest;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs, io,
    path::Path,
};

enum Confirmation {
    Saved,
    Existing,
}

fn publish(
    remote: &impl Remote,
    entry: &Hit,
    version: &str,
    path: &Path,
    stage: &mut &'static str,
) -> Result<Confirmation> {
    let key = &entry.key;
    let lookup_exact = || lookup(remote, key, version, false);
    *stage = "lookup";
    if let Some(location) =
        retry(remote, Phase::Lookup, lookup_exact)?.filter(|row| entry.exact(Some(&row.key)))
    {
        *stage = "readback";
        download(remote, &location.url, entry, io::sink())?;
        return Ok(Confirmation::Existing);
    }

    let mut phase = Stage::Reserve;
    let mut store = || -> Result<()> {
        *stage = "reserve";
        let reply = retry(remote, Phase::Reserve, || {
            remote.rpc("CreateCacheEntry", json!({"key": key, "version":version}))
        })?;
        if reply["ok"] != true {
            return Err(Failure::invalid("reservation declined"));
        }
        let url = reply["signed_upload_url"]
            .as_str()
            .or_else(|| reply["signedUploadUrl"].as_str())
            .ok_or_else(|| Failure::invalid("missing upload destination"))?;
        https(url)?;
        phase = Stage::Upload;
        *stage = "upload";
        retry(remote, Phase::Upload, || {
            upload(remote, url, entry, fs::File::open(path)?)
        })?;
        phase = Stage::Finalize;
        *stage = "finalize";
        let response = retry(remote, Phase::Finalize, || {
            remote.rpc(
                "FinalizeCacheEntryUpload",
                json!({"key":key,"version":version,"size_bytes":entry.bytes.to_string()}),
            )
        })?;
        if response["ok"] != true {
            return Err(Failure::invalid("Report cache finalization failed"));
        }
        Ok(())
    };
    let Err(failure) = store() else {
        return Ok(Confirmation::Saved);
    };
    if cache::recover(phase, failure.status) {
        let confirm = || -> Result<bool> {
            let Some(hit) = lookup_exact()?.filter(|r| entry.exact(Some(&r.key))) else {
                return Ok(false);
            };
            download(remote, &hit.url, entry, io::sink())?;
            Ok(true)
        };
        match confirm() {
            Ok(true) => {
                println!(
                    "Report Actions Cache {stage} {failure} for input {}, verified existing bytes",
                    entry.id
                );
                return Ok(Confirmation::Existing);
            }
            Err(e) => println!("Report Actions Cache readback {e} for input {}", entry.id),
            Ok(false) => {}
        }
    }
    Err(failure)
}

pub(super) fn put(
    remote: &impl Remote,
    family: Family,
    rows: &[Value],
    receipt: &Path,
    mut progress: Progress,
) -> Result<()> {
    let version = family.domain().version;
    let (mut saved, mut existing, mut unavailable) = (0usize, 0usize, 0usize);
    let mut failures = BTreeMap::<String, usize>::new();
    let mut confirmed = BTreeSet::new();
    let mut path = receipt.as_os_str().to_owned();
    path.push(".pending");
    fs::write(receipt, b"[]")?;
    for row in rows {
        let id = row["id"].as_str().unwrap_or_default();
        let mut stage = "validate";
        let mut attempt = || {
            let invalid = || Failure::invalid("Invalid report upload address");
            let path = Path::new(row["path"].as_str().ok_or_else(invalid)?);
            let entry = cache::upload(
                family,
                id,
                row["sha256"].as_str().ok_or_else(invalid)?,
                row["bytes"].as_u64().ok_or_else(invalid)?,
                row["source"].as_str().ok_or_else(invalid)?,
                fs::metadata(path)?.len(),
            )
            .map_err(Failure::invalid)?;
            publish(remote, &entry, &version, path, &mut stage)
        };
        match attempt() {
            Ok(outcome) => {
                match outcome {
                    Confirmation::Saved => saved += 1,
                    Confirmation::Existing => existing += 1,
                }
                confirmed.insert(id);
                fs::write(&path, json!(confirmed).to_string())?;
                fs::rename(&path, receipt)?;
            }
            Err(e) => {
                let safe = if report_digest(id.as_bytes()) {
                    id
                } else {
                    "invalid"
                };
                println!("Report Actions Cache {stage} {e} for input {safe}");
                *failures.entry(format!("{stage} {e}")).or_default() += 1;
                unavailable += 1;
            }
        }
        progress.log("upload", || {
            json!({"requested":rows.len(), "saved":saved,
            "existing":existing,"unavailable":unavailable})
        });
    }
    println!(
        "Report Actions Cache {}",
        json!({"saved":saved,"existing":existing,
        "unavailable":unavailable,"failures":failures})
    );
    Ok(())
}
