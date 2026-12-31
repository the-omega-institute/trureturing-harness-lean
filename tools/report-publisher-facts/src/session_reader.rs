//! Read the installed compiler's Report session observation.
#![cfg(not(verus_keep_ghost))]

use crate::report_submit;
use serde::Serialize;
use serde_json::Value;
use std::{
    error::Error,
    io::{self, Write},
    os::unix::process::ExitStatusExt,
    path::Path,
    process::{Command, Output, Stdio},
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[derive(Serialize)]
struct Request<'a> {
    preferred_run: Option<u64>,
    session: Option<&'a Value>,
}

pub(crate) fn read(
    compiler: &Path,
    source: &str,
    preferred: Option<u64>,
    session: Option<&Value>,
) -> Result<Value> {
    read_with(compiler, source, preferred, session, execute)
}

fn read_with(
    compiler: &Path,
    source: &str,
    preferred: Option<u64>,
    session: Option<&Value>,
    mut execute: impl FnMut(&mut Command, &[u8]) -> io::Result<Output>,
) -> Result<Value> {
    if !compiler.is_absolute() {
        return Err("Report session reads require an absolute compiler path".into());
    }
    let request = serde_json::to_vec(&Request {
        preferred_run: preferred,
        session,
    })?;
    let mut stdout = Vec::new();
    // The retry policy classifies transport diagnostics. Parse the reply after it succeeds.
    report_submit::read_report(|| {
        let mut command = Command::new(compiler);
        command.args(["follow-compiler-plan", source]);
        stdout = checked_stdout(source, execute(&mut command, &request)?)?;
        Ok(Value::Null)
    })?;
    Ok(serde_json::from_slice(&stdout)?)
}

fn execute(command: &mut Command, request: &[u8]) -> io::Result<Output> {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    // Only the selected run, attempt, artifact id and digest go to stdin.
    let sent = child
        .stdin
        .take()
        .expect("piped compiler request")
        .write_all(request);
    let result = child.wait_with_output()?;
    if result.status.success() {
        sent?;
    }
    Ok(result)
}

fn checked_stdout(source: &str, output: Output) -> Result<Vec<u8>> {
    if !output.status.success() {
        let code = output
            .status
            .code()
            .or_else(|| output.status.signal().map(|signal| -signal))
            .ok_or("missing follow-compiler-plan exit status")?;
        return Err(format!(
            "follow-compiler-plan failed at {source} (exit {code}): {}",
            String::from_utf8_lossy(&output.stderr).trim(),
        )
        .into());
    }
    Ok(output.stdout)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::{ffi::OsStr, process::ExitStatus};

    const COMPILER: &str = "/protected/compiler publication";
    const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

    fn output(status: i32, stdout: &[u8], stderr: &[u8]) -> Output {
        Output {
            status: ExitStatus::from_raw(status),
            stdout: stdout.to_vec(),
            stderr: stderr.to_vec(),
        }
    }

    #[test]
    fn sends_the_source_and_both_request_fields() {
        let session = json!({
            "run": 72, "attempt": 1, "artifact_id": 5,
            "digest": format!("sha256:{}", "1".repeat(64)),
        });
        for (preferred, saved, response) in [
            (None, None, json!({"state":"wait"})),
            (
                Some(71),
                None,
                json!({"state":"replace", "session":session, "plan":{"first":1}}),
            ),
            (Some(72), Some(&session), json!({"state":"reuse"})),
        ] {
            let mut calls = 0;
            let response_bytes = serde_json::to_vec(&response).unwrap();
            let reply = read_with(
                Path::new(COMPILER),
                SOURCE,
                preferred,
                saved,
                |command, request| {
                    calls += 1;
                    assert_eq!(command.get_program(), OsStr::new(COMPILER));
                    assert!(command
                        .get_args()
                        .eq([OsStr::new("follow-compiler-plan"), OsStr::new(SOURCE)]));
                    assert_eq!(
                        serde_json::from_slice::<Value>(request).unwrap(),
                        json!({"preferred_run":preferred, "session":saved}),
                    );
                    Ok(output(0, &response_bytes, b""))
                },
            )
            .unwrap();
            assert_eq!(reply, response);
            assert_eq!(calls, 1);
        }
    }

    #[test]
    fn rejects_a_relative_compiler_before_execution() {
        assert!(
            read_with(Path::new("bin/compiler"), SOURCE, None, None, |_, _| {
                panic!("unexpected compiler execution");
            })
            .is_err()
        );
    }

    #[test]
    fn preserves_a_nonzero_exit_and_a_signal_with_their_diagnostics() {
        for (status, code) in [(7 << 8, 7), (libc::SIGTERM, -libc::SIGTERM)] {
            let mut calls = 0;
            let diagnostic = "Resource not accessible by integration (HTTP 403)";
            let stderr = format!(" {diagnostic}\n");
            let error = read_with(Path::new(COMPILER), SOURCE, None, None, |_, _| {
                calls += 1;
                Ok(output(status, br#"{"state":"wait"}"#, stderr.as_bytes()))
            })
            .unwrap_err();
            assert_eq!(
                error.to_string(),
                format!("follow-compiler-plan failed at {SOURCE} (exit {code}): {diagnostic}"),
            );
            assert_eq!(calls, 1);
        }
    }

    #[test]
    fn retains_the_diagnostic_used_to_classify_quota_errors() {
        let error = checked_stdout(
            SOURCE,
            output(1 << 8, b"", b"Too Many Requests (HTTP 429)\n"),
        )
        .unwrap_err();
        let diagnostic = error.to_string();
        assert_eq!(
            diagnostic,
            format!(
                "follow-compiler-plan failed at {SOURCE} (exit 1): Too Many Requests (HTTP 429)"
            ),
        );
        assert_eq!(
            crate::observation::response(&json!(["read", diagnostic, "", 0])),
            Some(json!("quota")),
        );
    }

    #[test]
    fn forwards_process_io_errors() {
        let error = read_with(Path::new(COMPILER), SOURCE, None, None, |_, _| {
            Err(io::Error::from(io::ErrorKind::PermissionDenied))
        })
        .unwrap_err();
        assert_eq!(
            error.downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::PermissionDenied,
        );
    }

    #[test]
    fn reports_malformed_stdout_after_one_execution() {
        let mut calls = 0;
        let error = read_with(Path::new(COMPILER), SOURCE, None, None, |_, _| {
            calls += 1;
            Ok(output(0, br#"{"state":"wait"} {"state":"reuse"}"#, b""))
        })
        .unwrap_err();
        assert!(error.is::<serde_json::Error>());
        assert_eq!(calls, 1);
    }

    #[test]
    fn leaves_response_semantics_to_the_caller() {
        let reply = read_with(Path::new(COMPILER), SOURCE, None, None, |_, _| {
            Ok(output(0, br#"{"state":"unknown (HTTP 429)"}"#, b""))
        })
        .unwrap();
        assert_eq!(reply, json!({"state":"unknown (HTTP 429)"}));
    }
}
