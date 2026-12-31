//! Run the pinned compiler publisher once for a Report unit.
#![cfg(not(verus_keep_ghost))]
use crate::child::Managed;
use serde_json::Value;
use std::{
    collections::BTreeMap,
    error::Error,
    fmt,
    fs::File,
    io::{self, Read, Seek},
    path::Path,
    process::{Command, ExitStatus},
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

/// Exit status 1 can carry a worker exception on stdout alongside the diagnostic.
#[derive(Debug)]
pub(super) struct PackFailure {
    pub(super) detail: Option<Value>,
    stderr: String,
}

impl fmt::Display for PackFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.stderr.strip_suffix('\n').unwrap_or(&self.stderr))
    }
}

impl Error for PackFailure {}

pub(super) fn pack(program: &Path, input: &Value) -> Result<Value> {
    pack_with(program, input, |command, stdin, stdout, stderr| {
        let mut child = Managed(
            command
                .stdin(stdin)
                .stdout(stdout.try_clone()?)
                .stderr(stderr.try_clone()?)
                .spawn()?,
        );
        child.0.wait()
    })
}

pub(super) fn pack_with(
    program: &Path,
    input: &Value,
    run: impl FnOnce(&mut Command, File, &File, &File) -> io::Result<ExitStatus>,
) -> Result<Value> {
    if !program.is_absolute() {
        return Err("Report packer must be an absolute path".into());
    }
    let mut request: BTreeMap<_, _> = input
        .as_object()
        .ok_or("expected a Report packing request")?
        .iter()
        .map(|(key, value)| (key.as_str(), value))
        .collect();
    let enabled = Value::Bool(true);
    for flag in [
        "worker_os_errors",
        "worker_trace_errors",
        "worker_zip_errors",
    ] {
        request.insert(flag, &enabled);
    }

    // Independent streams let the worker finish even with a large failed trace.
    let mut stdin = io::BufWriter::new(tempfile::tempfile()?);
    serde_json::to_writer(&mut stdin, &request)?;
    let mut stdin = stdin.into_inner()?;
    stdin.rewind()?;
    let mut stdout = tempfile::tempfile()?;
    let mut stderr = tempfile::tempfile()?;
    let status = run(
        Command::new(program).arg("pack-report-shard"),
        stdin,
        &stdout,
        &stderr,
    )?;
    stdout.rewind()?;
    if status.success() {
        return Ok(serde_json::from_reader(io::BufReader::new(stdout))?);
    }

    stderr.rewind()?;
    let mut failure = PackFailure {
        detail: None,
        stderr: String::new(),
    };
    stderr.read_to_string(&mut failure.stderr)?;
    if status.code() == Some(1) && stdout.metadata()?.len() != 0 {
        let record = serde_json::from_reader(io::BufReader::new(stdout)).map_err(|error| {
            format!("{failure} (invalid pack-report-shard failure record: {error})")
        })?;
        failure.detail = Some(record);
    }
    Err(Box::new(failure))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::{ffi::OsStr, io::Write, os::unix::process::ExitStatusExt};

    const PROGRAM: &str = "/worker/trureturing-compiler-publication";

    #[test]
    fn sends_one_worker_request_and_returns_the_complete_descriptor() -> Result<()> {
        let input = json!({
            "root":"/checkout","modules":{"A":{"source":"A.lean","build":".","report":true}},
            "members":["A"],"output":"/tmp/unit.tar.gz","fingerprint":"f".repeat(64),
            "report_facts":["A"],"worker_os_errors":false
        });
        let descriptor = json!({"artifact_kind":"report","members":["A"],"module_sizes":{"A":10},
            "bytes":128,"sha256":"a".repeat(64)});
        let result = pack_with(
            Path::new(PROGRAM),
            &input,
            |cmd, stdin, mut out, mut err| {
                assert_eq!(cmd.get_program(), OsStr::new(PROGRAM));
                assert!(cmd.get_args().eq([OsStr::new("pack-report-shard")]));
                assert_eq!(cmd.get_current_dir(), None);
                let mut expected = input.clone();
                expected["worker_os_errors"] = json!(true);
                expected["worker_trace_errors"] = json!(true);
                expected["worker_zip_errors"] = json!(true);
                assert_eq!(serde_json::from_reader::<_, Value>(stdin)?, expected);
                writeln!(err, "separate diagnostic")?;
                writeln!(out, "{descriptor}")?;
                Ok(ExitStatus::from_raw(0))
            },
        )?;
        assert_eq!(result, descriptor);
        Ok(())
    }

    #[test]
    fn keeps_worker_causes_separate_from_stderr() {
        for (code, detail) in [
            (
                1,
                Some(json!({"errno":13,"filename":"stage","filename2":"out"})),
            ),
            (1, Some(json!({"trace_bytes":[255,0,123]}))),
            (1, Some(json!({"bad_zip_file":"File is not a zip file"}))),
            (1, None),
            (2, None),
        ] {
            let error = pack_with(Path::new(PROGRAM), &json!({}), |_, _, mut out, mut err| {
                if let Some(record) = &detail {
                    writeln!(out, "{record}")?;
                } else if code == 2 {
                    writeln!(out, "not a worker record")?;
                }
                err.write_all(b"packing failed\n\n")?;
                Ok(ExitStatus::from_raw(code << 8))
            })
            .unwrap_err();
            assert_eq!(error.to_string(), "packing failed\n");
            assert_eq!(error.downcast_ref::<PackFailure>().unwrap().detail, detail);
        }
    }

    #[test]
    fn refuses_path_lookup_launch_errors_and_multiple_results() {
        let input = json!({});
        assert!(
            pack_with(Path::new("publisher"), &input, |_, _, _, _| panic!(
                "unexpected launch"
            ))
            .is_err()
        );
        let program = Path::new(PROGRAM);
        let error = pack_with(program, &input, |_, _, _, _| {
            Err(io::ErrorKind::NotFound.into())
        })
        .unwrap_err();
        assert_eq!(
            error.downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::NotFound
        );
        assert!(pack_with(program, &input, |_, _, mut out, _| {
            out.write_all(b"{} {}")?;
            Ok(ExitStatus::from_raw(0))
        })
        .is_err());
        let error = pack_with(program, &input, |_, _, mut out, mut err| {
            out.write_all(b"{")?;
            err.write_all(b"invalid report ZIP for A\n")?;
            Ok(ExitStatus::from_raw(1 << 8))
        })
        .unwrap_err();
        assert!(error.to_string().starts_with("invalid report ZIP for A"));
    }
}
