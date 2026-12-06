#![cfg(not(verus_keep_ghost))]

use serde::Deserialize;
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{ChildStdin, ChildStdout, Command, Stdio};
use std::time::Instant;

#[derive(Deserialize)]
struct Inputs {
    lake: Vec<String>,
    common: Vec<String>,
    programs: BTreeSet<String>,
    targets: Vec<String>,
    reader: PathBuf,
    environment: BTreeMap<String, String>,
}

fn line(output: &mut BufReader<ChildStdout>) -> io::Result<String> {
    let mut text = String::new();
    if output.read_line(&mut text)? == 0 {
        return Err(io::Error::other(
            "Inspector did not supply the requested preparation inputs",
        ));
    }
    Ok(text)
}

fn stamp(path: &Path) -> io::Result<Option<(u64, i64, i64, u64)>> {
    match fs::metadata(path) {
        Ok(m) if m.is_file() => Ok(Some((m.ino(), m.ctime(), m.ctime_nsec(), m.len()))),
        Ok(_) => Ok(None),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

fn lake(
    inputs: &Inputs,
    level: &str,
    targets: impl IntoIterator<Item = impl AsRef<OsStr>>,
) -> io::Result<()> {
    let (exe, args) = inputs
        .lake
        .split_first()
        .ok_or_else(|| io::Error::other("missing Lake workspace command"))?;
    let status = Command::new(exe)
        .args(args)
        .args([level, "build"])
        .args(targets)
        .envs(&inputs.environment)
        .status()?;
    if !status.success() {
        return Err(io::Error::other(format!(
            "Lake preparation failed: {status}"
        )));
    }
    Ok(())
}

fn measure(
    output: &mut BufReader<ChildStdout>,
    input: &mut ChildStdin,
) -> io::Result<serde_json::Value> {
    if line(output)?.trim_end() != "discovered" {
        return Err(io::Error::other("missing discovered scope"));
    }
    let common_start = Instant::now();
    input.write_all(b"targets\n")?;
    let inputs: Inputs = serde_json::from_str(&line(output)?)?;
    let mut extra = inputs.programs.clone();
    for name in &inputs.common {
        extra.remove(name);
    }
    if !crate::policy::workspace_target(
        extra.len(),
        extra.contains("leanInspector/reportWorkspace"),
    ) {
        return Err(io::Error::other("report preparation targets changed"));
    }
    lake(
        &inputs,
        "--log-level=error",
        inputs.common.iter().chain(&inputs.targets),
    )?;
    let common_seconds = common_start.elapsed().as_secs_f64();
    let before = stamp(&inputs.reader)?;
    let reader_start = Instant::now();
    lake(&inputs, "--log-level=info", &extra)?;
    let built = Instant::now();
    let after = stamp(&inputs.reader)?;
    let rebuilt = crate::policy::reader_rebuilt(after.is_some(), before != after)
        .ok_or_else(|| io::Error::other("preparation did not produce reportWorkspace"))?;
    input.write_all(b"verify\n")?;
    if line(output)?.trim_end() != "verified" {
        return Err(io::Error::other(
            "Inspector did not verify the prepared programs",
        ));
    }
    let verified = built.elapsed().as_secs_f64();
    Ok(json!({
        "common_target_seconds": common_seconds,
        "extra_targets": extra,
        "extra_build_seconds": built.duration_since(reader_start).as_secs_f64(),
        "workspace_readers_rebuilt": u8::from(rebuilt),
        "program_verifications": 1,
        "program_verification_seconds": verified,
    }))
}

pub(super) fn run(area: &Path, requested: &OsStr) -> io::Result<()> {
    // Keep the original provisioned Inspector alive through verification. It owns the
    // discovery workspace and the environment used by both Lake phases and the verifier.
    let mut inspector = Command::new("python3")
        .args(["-I", "-B", "-c", crate::measurement_inputs()])
        .arg(area)
        .arg(requested)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()?;
    let mut input = inspector.stdin.take().unwrap();
    let mut output = BufReader::new(inspector.stdout.take().unwrap());
    let result = measure(&mut output, &mut input);
    drop(input);
    drop(output);
    let status = inspector.wait()?;
    let result = result?;
    if !status.success() {
        return Err(io::Error::other(format!(
            "Inspector preparation failed: {status}"
        )));
    }
    let mut file = tempfile::NamedTempFile::new_in(area)?;
    serde_json::to_writer(&mut file, &result)?;
    file.write_all(b"\n")?;
    file.persist(area.join("report-prepare.json"))?;
    Ok(())
}
