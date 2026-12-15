use crate::{canonical, policy};
use serde::{Deserialize, Serialize};
use serde_json::value::{RawValue, to_raw_value};
use sha2::{Digest, Sha256};
use std::error::Error;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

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

fn member(report: &Path, suffix: &str) -> PathBuf {
    let mut path = report.as_os_str().to_owned();
    path.push(suffix);
    path.into()
}

fn sidecar(report: &Path, suffix: &str) -> io::Result<String> {
    let text = fs::read_to_string(member(report, suffix))?;
    if !text.is_ascii() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "non-ASCII sidecar",
        ));
    }
    Ok(text.replace("\r\n", "\n").replace('\r', "\n"))
}

fn report_checksum(report: &Path) -> Result<(String, String), Box<dyn Error>> {
    let name = report
        .file_name()
        .and_then(|n| n.to_str())
        .filter(|name| name.is_ascii() && !name.contains(['\r', '\n']))
        .ok_or("invalid report name")?;
    let mut digest = Sha256::new();
    io::copy(&mut File::open(report)?, &mut digest)?;
    let sha = format!("{:x}", digest.finalize());
    let checksum = format!("{sha}  {name}\n");
    Ok((sha, checksum))
}

fn attestation(inputs: &[u8], sha: &str) -> String {
    // A standalone canonical value ends in LF, including the input hash preimage.
    let input = Sha256::new()
        .chain_update(inputs)
        .chain_update(b"\n")
        .finalize();
    format!("schema={ATTESTATION}\ninput_sha256={input:x}\nreport_sha256={sha}\n")
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Capture {
    inputs: Box<RawValue>,
    module_origins: Box<RawValue>,
}

#[derive(Serialize)]
struct Provenance<'a> {
    schema: &'static str,
    report_sha256: &'a str,
    inputs: &'a RawValue,
    module_origins: &'a RawValue,
}

// The aggregate owns this private directory. Publication still checks the
// complete bundle before replacing any public files.
pub fn write(report: &Path) -> Result<(), Box<dyn Error>> {
    let capture: Capture = serde_json::from_reader(io::stdin().lock())?;
    let (sha, checksum) = report_checksum(report)?;
    let proof = attestation(&canonical::input(&capture.inputs)?, &sha);
    let record = to_raw_value(&Provenance {
        schema: SCHEMA,
        report_sha256: &sha,
        inputs: &capture.inputs,
        module_origins: &capture.module_origins,
    })?;
    let mut provenance = canonical::input(&record)?;
    provenance.push(b'\n');
    for (suffix, bytes) in [
        (".sha256", checksum.as_bytes()),
        (".input.attestation", proof.as_bytes()),
        (".provenance.json", provenance.as_slice()),
    ] {
        let mut file = tempfile::NamedTempFile::new_in(report.parent().unwrap_or(Path::new(".")))?;
        file.write_all(bytes)?;
        file.persist(member(report, suffix))?;
    }
    println!("written");
    Ok(())
}

pub fn verify(report: &Path, captured: bool) -> Result<(), Box<dyn Error>> {
    let (sha, checksum) = report_checksum(report)?;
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
    if !policy::same_bytes(
        sidecar(report, ".input.attestation")?.as_bytes(),
        attestation(&current, &sha).as_bytes(),
    ) {
        return Err("invalid scoped input attestation".into());
    }
    println!("accepted");
    Ok(())
}
