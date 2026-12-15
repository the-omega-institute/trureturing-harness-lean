use crate::{canonical, policy};
use serde::Deserialize;
use serde_json::value::RawValue;
use sha2::{Digest, Sha256};
use std::error::Error;
use std::fs::{self, File};
use std::io;
use std::path::Path;

const SCHEMA: &str = "stratalint-scoped-lean-report-provenance-v1";
const ATTESTATION: &str = "stratalint-scoped-lean-report-input-attestation-v1";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    schema: String,
    report_sha256: String,
    inputs: Box<RawValue>,
    current: Box<RawValue>,
    expected: Option<Box<RawValue>>,
}

fn sidecar(report: &Path, suffix: &str) -> io::Result<String> {
    let mut path = report.as_os_str().to_owned();
    path.push(suffix);
    let text = fs::read_to_string(path)?;
    if !text.is_ascii() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "non-ASCII sidecar",
        ));
    }
    Ok(text.replace("\r\n", "\n").replace('\r', "\n"))
}

pub fn verify(report: &Path, captured: bool) -> Result<(), Box<dyn Error>> {
    let name = report
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or("invalid report name")?;
    let mut digest = Sha256::new();
    io::copy(&mut File::open(report)?, &mut digest)?;
    let sha = format!("{:x}", digest.finalize());
    let checksum = format!("{sha}  {name}\n");
    if !policy::same_bytes(sidecar(report, ".sha256")?.as_bytes(), checksum.as_bytes()) {
        return Err("scoped report SHA mismatch".into());
    }
    let evidence: Evidence = serde_json::from_reader(io::stdin().lock())?;
    let encode = |value: &RawValue| {
        if captured {
            canonical::input(value)
        } else {
            Ok(value.get().as_bytes().to_vec())
        }
    };
    let recorded = encode(&evidence.inputs)?;
    let current = encode(&evidence.current)?;
    let expected = evidence.expected.as_deref().map(encode).transpose()?;
    if !policy::matches_provenance(
        evidence.schema.as_bytes(),
        SCHEMA.as_bytes(),
        evidence.report_sha256.as_bytes(),
        sha.as_bytes(),
        &recorded,
        &current,
        expected.as_deref(),
    ) {
        return Err("stale scoped input/provenance".into());
    }
    // The canonical writer terminates each standalone value with a newline.
    let input = Sha256::new()
        .chain_update(current)
        .chain_update(b"\n")
        .finalize();
    let attestation =
        format!("schema={ATTESTATION}\ninput_sha256={input:x}\nreport_sha256={sha}\n");
    if !policy::same_bytes(
        sidecar(report, ".input.attestation")?.as_bytes(),
        attestation.as_bytes(),
    ) {
        return Err("invalid scoped input attestation".into());
    }
    println!("accepted");
    Ok(())
}
