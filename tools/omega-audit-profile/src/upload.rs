//! Publish the current protected worker's freshly produced Omega audit records.
use crate::{policy, Result};
use serde::{Deserialize, Serialize};
use std::{
    env, fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[derive(Serialize)]
struct Record {
    path: PathBuf,
    #[serde(skip_serializing_if = "Option::is_none")]
    sha256: Option<String>,
}

#[derive(Deserialize)]
struct Stage {
    path: Option<PathBuf>,
}

fn record(relative: PathBuf) -> Result<Record> {
    let name = relative
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or("invalid produced Omega record")?;
    let overlay = name.strip_prefix("compiler-");
    let digest = overlay
        .unwrap_or(name)
        .strip_suffix(".json")
        .filter(|s| s.len() == 64 && s.bytes().all(policy::lowercase_hex_digit))
        .ok_or("invalid produced Omega record")?;
    let sha256 = overlay.map(|_| digest.to_owned());
    Ok(Record {
        path: relative,
        sha256,
    })
}

fn records(directory: &Path) -> Result<Vec<Record>> {
    let mut entries = Vec::new();
    let produced = directory.join("produced");
    if produced.is_dir() {
        for item in fs::read_dir(produced)? {
            entries.push(record(Path::new("produced").join(item?.file_name()))?);
        }
    }
    match fs::read_dir(directory) {
        Ok(children) => {
            for child in children {
                let name = child?.file_name();
                let raw = name.as_encoded_bytes();
                if raw.starts_with(b"compiler-") && raw.ends_with(b".json") {
                    entries.push(record(PathBuf::from(name))?);
                }
            }
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => (),
        Err(e) => return Err(e.into()),
    }
    Ok(entries)
}

fn json_string(value: &str) -> Result<String> {
    // Match the existing producer document's Python JSON string encoding.
    use std::fmt::Write;
    let mut text = String::new();
    for ch in serde_json::to_string(value)?.chars() {
        if ch <= '~' {
            text.push(ch);
        } else {
            for unit in ch.encode_utf16(&mut [0; 2]) {
                write!(text, "\\u{unit:04x}")?;
            }
        }
    }
    Ok(text)
}

fn producer(branch: &str) -> Result<String> {
    let integer = |key| -> Result<i128> { Ok(env::var(key)?.trim().parse()?) };
    Ok(format!(
        "{{\"repository_id\": {}, \"run_id\": {}, \"attempt\": {}, \"sha\": {}, \"branch\": {}}}",
        integer("GITHUB_REPOSITORY_ID")?,
        integer("GITHUB_RUN_ID")?,
        integer("GITHUB_RUN_ATTEMPT")?,
        json_string(&env::var("GITHUB_SHA")?)?,
        json_string(branch)?
    ))
}

pub(super) fn prepare() -> Result<()> {
    let directory =
        PathBuf::from(env::var_os("OMEGA_AUDIT_CACHE").ok_or("missing OMEGA_AUDIT_CACHE")?);
    let branch = env::var("GITHUB_REF_NAME").unwrap_or_default();
    if !policy::publish_audit(
        env::var("GITHUB_EVENT_NAME").as_deref() == Ok("push"),
        env::var("GITHUB_REF_PROTECTED").as_deref() == Ok("true"),
        env::var("GITHUB_REF_TYPE").as_deref() == Ok("branch"),
        branch == "dev" || branch.starts_with("integration-"),
    ) {
        return Ok(());
    }
    let details = producer(&branch)?;
    let records = records(&directory)?;
    if records.is_empty() {
        return Ok(());
    }
    let mut child = Command::new("chrono-cache")
        .arg("stage-records")
        .arg("--host-root")
        .arg(&directory)
        .arg("--stage-parent")
        .arg(&directory)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let sent = serde_json::to_writer(
        child.stdin.take().ok_or("missing chrono-cache stdin")?,
        &serde_json::json!({"records":records,"max_records":2048,"max_bytes":128*1024*1024,
                            "max_record_bytes":32*1024*1024}),
    );
    let result = child.wait_with_output()?;
    if !result.status.success() {
        return Err(format!("chrono-cache stage-records returned {}", result.status).into());
    }
    sent?;
    let stage: Stage = serde_json::from_slice(&result.stdout)?;
    if let Some(path) = stage.path {
        if path.parent() != Some(directory.as_path())
            || !path
                .file_name()
                .is_some_and(|n| n.as_encoded_bytes().starts_with(b"upload-"))
        {
            return Err("unexpected Omega upload directory".into());
        }
        let publish = || -> Result<()> {
            fs::write(path.join("producer.json"), details)?;
            let mut output = fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open(env::var_os("GITHUB_OUTPUT").ok_or("missing GITHUB_OUTPUT")?)?;
            writeln!(output, "path={}", path.display())?;
            Ok(())
        };
        if let Err(error) = publish() {
            fs::remove_dir_all(&path)?;
            return Err(error);
        }
    }
    Ok(())
}
