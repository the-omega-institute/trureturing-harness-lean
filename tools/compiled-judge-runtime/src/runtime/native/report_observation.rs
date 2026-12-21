//! Optional inspector diagnostics for the Report cache reader and its children.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Phase {
    Reader,
    Child,
}

#[cfg_attr(verus_keep_ghost, verus_spec(p => ensures
    (p == Phase::Child) <==> command,
    (p == Phase::Reader) <==> !command,
))]
fn phase(command: bool) -> Phase {
    if command {
        Phase::Child
    } else {
        Phase::Reader
    }
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use serde::Serialize;
#[cfg(not(verus_keep_ghost))]
use std::borrow::Cow;
#[cfg(not(verus_keep_ghost))]
use std::io::Write;

#[derive(Default, Clone)]
#[cfg(not(verus_keep_ghost))]
pub(super) struct Observation {
    phases: Option<PathBuf>,
    stdout: Option<PathBuf>,
    stderr: Option<PathBuf>,
}

// A reader and its synchronous runner calls share the paths captured on entry.
// Only the individual stream adapters cross into writer threads.
#[cfg(not(verus_keep_ghost))]
thread_local! {
    static READER: std::cell::RefCell<Option<Observation>> = const { std::cell::RefCell::new(None) };
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn reader_start() {
    let observation = Observation::from_environment();
    observation.boundary(None, "start", None, None);
    READER.set(Some(observation));
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn reader_finish(code: u8) {
    if let Some(observation) = READER.take() {
        observation.boundary(None, "finish", Some(code), None);
    }
}

#[derive(Serialize)]
#[cfg(not(verus_keep_ghost))]
struct Event<'a> {
    phase: &'static str,
    boundary: &'static str,
    monotonic_ms: i64,
    command: Option<Cow<'a, str>>,
    arguments: Option<Vec<Cow<'a, str>>>,
    cwd: Option<Cow<'a, str>>,
    raw_exit: Option<u8>,
    error: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
impl Observation {
    fn from_environment() -> Self {
        let var = |name| env::var_os(name).filter(|s| !s.is_empty());
        let Some(phases) = var("STRATALINT_INSPECTOR_PHASES") else {
            return Self::default();
        };
        let copy = |name| {
            let mut path = var(name)?;
            path.push(".cache");
            Some(PathBuf::from(path))
        };
        Self {
            phases: Some(phases.into()),
            stdout: copy("STRATALINT_INSPECTOR_CHILD_STDOUT"),
            stderr: copy("STRATALINT_INSPECTOR_CHILD_STDERR"),
        }
    }

    pub(super) fn current() -> Self {
        READER.with_borrow(|reader| reader.clone().unwrap_or_else(Self::from_environment))
    }

    pub(super) fn streams<O, E>(&mut self, out: O, err: E) -> (Tee<O>, Tee<E>) {
        (
            Tee {
                stream: out,
                copy: self.stdout.take(),
            },
            Tee {
                stream: err,
                copy: self.stderr.take(),
            },
        )
    }

    pub(super) fn start(&self, cmd: &Command) {
        self.boundary(Some(cmd), "start", None, None);
    }

    pub(super) fn finish(&self, cmd: &Command, result: std::result::Result<u8, &io::Error>) {
        match result {
            Ok(code) => self.boundary(Some(cmd), "finish", Some(code), None),
            Err(error) => self.boundary(Some(cmd), "finish", None, Some(error)),
        }
    }

    fn boundary(
        &self,
        cmd: Option<&Command>,
        boundary: &'static str,
        raw_exit: Option<u8>,
        error: Option<&io::Error>,
    ) {
        let Some(path) = &self.phases else { return };
        let mut now = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // TimeProvider.System uses mach_absolute_time on Darwin.
        #[cfg(target_os = "macos")]
        let clock = libc::CLOCK_UPTIME_RAW;
        #[cfg(not(target_os = "macos"))]
        let clock = libc::CLOCK_MONOTONIC;
        // SAFETY: clock_gettime writes a single timespec to this live value.
        if unsafe { libc::clock_gettime(clock, &mut now) } != 0 {
            unavailable(io::Error::last_os_error());
            return;
        }
        let event = Event {
            phase: if matches!(phase(cmd.is_some()), Phase::Child) {
                "cache-child"
            } else {
                "cache-reader"
            },
            boundary,
            monotonic_ms: now.tv_sec * 1000 + now.tv_nsec / 1_000_000,
            command: cmd.map(|c| c.get_program().to_string_lossy()),
            arguments: cmd.map(|c| c.get_args().map(OsStr::to_string_lossy).collect()),
            cwd: cmd
                .and_then(Command::get_current_dir)
                .map(Path::to_string_lossy),
            raw_exit,
            error: cmd.zip(error).map(|(cmd, e)| exception(cmd, e)),
        };
        let mut bytes = Vec::new();
        if let Err(e) = event.serialize(&mut serde_json::Serializer::with_formatter(
            &mut bytes,
            report_admission::ReceiptFormat,
        )) {
            unavailable(e);
            return;
        }
        bytes.push(b'\n');
        append(path, &bytes);
    }
}

#[cfg(not(verus_keep_ghost))]
fn exception(cmd: &Command, e: &io::Error) -> String {
    match e.kind() {
        io::ErrorKind::Interrupted => {
            "System.Threading.Tasks.TaskCanceledException: A task was canceled.".to_owned()
        }
        io::ErrorKind::TimedOut => format!("System.TimeoutException: {e}"),
        io::ErrorKind::Other => {
            let message = e.to_string();
            let detail = if message == "Reg workspace output exceeds 64 MiB" {
                "process output exceeded 67108864 bytes"
            } else {
                &message
            };
            format!("System.InvalidOperationException: {detail}")
        }
        _ => format!(
            "System.ComponentModel.Win32Exception: {}",
            launch_message(cmd, e)
        ),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn launch_message(cmd: &Command, error: &io::Error) -> String {
    let message = error.to_string();
    if error.raw_os_error().is_none() {
        return message;
    }
    let detail = message.split(" (os error ").next().unwrap_or(&message);
    let root = cmd.get_current_dir().unwrap_or(Path::new(""));
    format!(
        "An error occurred trying to start process '{}' with working directory '{}'. {detail}",
        cmd.get_program().to_string_lossy(),
        root.display()
    )
}

#[cfg(not(verus_keep_ghost))]
fn unavailable(error: impl std::fmt::Display) {
    let _ = writeln!(io::stderr(), "LEAN_CACHE_DIAGNOSTIC_UNAVAILABLE {error}");
}

#[cfg(not(verus_keep_ghost))]
fn append(path: &Path, bytes: &[u8]) -> bool {
    let result = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .and_then(|mut file| file.write_all(bytes));
    if let Err(error) = result {
        let full = std::path::absolute(path).unwrap_or_else(|_| path.to_owned());
        match error.kind() {
            io::ErrorKind::NotFound => unavailable(format_args!(
                "Could not find a part of the path '{}'.",
                full.display()
            )),
            io::ErrorKind::IsADirectory | io::ErrorKind::PermissionDenied => unavailable(
                format_args!("Access to the path '{}' is denied.", full.display()),
            ),
            _ => unavailable(error),
        }
        return false;
    }
    true
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Tee<W> {
    pub(super) stream: W,
    copy: Option<PathBuf>,
}

#[cfg(not(verus_keep_ghost))]
impl<W: Write> Write for Tee<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        // Console.OpenStandardOutput/Error tolerate a closed consumer.
        if let Err(error) = self.stream.write_all(bytes) {
            if error.kind() != io::ErrorKind::BrokenPipe {
                return Err(error);
            }
        }
        if let Some(path) = &self.copy {
            if !append(path, bytes) {
                self.copy = None;
            }
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        match self.stream.flush() {
            Err(e) if e.kind() == io::ErrorKind::BrokenPipe => Ok(()),
            result => result,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{json, Value};
    use std::time::Duration;

    fn probe(name: &str, phases: &str, out: &str, err: &str) -> Result<tempfile::TempDir> {
        let tmp = tempfile::tempdir()?;
        let name = format!("{}::{name}", module_path!());
        let result = Command::new(env::current_exe()?)
            .args(["--exact", name.split_once("::").unwrap().1, "--nocapture"])
            .current_dir(tmp.path())
            .env_clear()
            .env("REPORT_OBSERVATION_PROBE", "1")
            .env("STRATALINT_INSPECTOR_PHASES", phases)
            .env("STRATALINT_INSPECTOR_CHILD_STDOUT", out)
            .env("STRATALINT_INSPECTOR_CHILD_STDERR", err)
            .output()?;
        assert!(result.status.success(), "{result:?}");
        assert!(String::from_utf8_lossy(&result.stdout).contains("1 passed"));
        if out == "missing/out" {
            let stderr = String::from_utf8(result.stderr)?;
            assert_eq!(
                stderr.matches("LEAN_CACHE_DIAGNOSTIC_UNAVAILABLE ").count(),
                1,
                "{stderr}"
            );
        }
        Ok(tmp)
    }

    fn events(path: &Path) -> Result<Vec<Value>> {
        Ok(fs::read_to_string(path.join("phases"))?
            .lines()
            .map(serde_json::from_str)
            .collect::<serde_json::Result<_>>()?)
    }

    #[test]
    fn captured_output_is_tee_only_and_manifest_checks_are_not_children() -> Result<()> {
        if env::var_os("REPORT_OBSERVATION_PROBE").is_some() {
            reader_start();
            let mut manifest = Command::new("/bin/sh");
            manifest.args(["-c", "printf hidden"]);
            let result = report_process::run(&mut manifest, report_process::Check::Manifest(b""))?;
            assert_eq!(result.stdout, b"hidden");
            let dir = env::current_dir()?;
            let output = report_dependencies::run(
                &dir,
                "/bin/sh",
                &["-c", "printf '\\377abc'; printf def >&2; exit 21"],
                Duration::from_secs(3),
            )?;
            assert_eq!(output.status.code(), Some(21));
            assert_eq!(output.stdout, b"\xffabc");
            assert_eq!(output.stderr, b"def");
            let err = report_dependencies::run(&dir, "./not-present", &[], Duration::from_secs(3))
                .unwrap_err();
            assert_eq!(
                err.downcast_ref::<io::Error>().unwrap().kind(),
                io::ErrorKind::NotFound
            );
            reader_finish(143);
            return Ok(());
        }
        let name = "captured_output_is_tee_only_and_manifest_checks_are_not_children";
        let tmp = probe(name, "phases", "out", "err")?;
        let root = tmp.path().canonicalize()?;
        let rows = events(&root)?;
        assert_eq!(rows.len(), 6);
        let mut previous = 0;
        for (index, row) in rows.iter().enumerate() {
            assert_eq!(row.as_object().unwrap().len(), 8);
            let reader = index == 0 || index == 5;
            assert_eq!(
                row["phase"],
                if reader {
                    "cache-reader"
                } else {
                    "cache-child"
                }
            );
            let now = row["monotonic_ms"].as_u64().unwrap();
            assert!(now >= previous);
            previous = now;
            if reader {
                for field in ["command", "cwd", "arguments", "error"] {
                    assert_eq!(row.get(field), Some(&Value::Null));
                }
            }
        }
        assert_eq!(rows[0]["boundary"], "start");
        assert_eq!(rows[1]["command"], "/bin/sh");
        assert_eq!(rows[1]["cwd"], json!(root));
        assert_eq!(
            rows[2]["arguments"],
            json!(["-c", "printf '\\377abc'; printf def >&2; exit 21"])
        );
        assert_eq!(rows[2]["raw_exit"], 21);
        assert_eq!(rows[2]["error"], Value::Null);
        assert_eq!(rows[3]["arguments"], json!([]));
        assert_eq!(rows[4]["raw_exit"], Value::Null);
        assert!(rows[4]["error"].as_str().unwrap().starts_with("System.ComponentModel.Win32Exception: An error occurred trying to start process './not-present'"));
        assert_eq!(rows[5]["boundary"], "finish");
        assert_eq!(rows[5]["raw_exit"], 143);
        assert_eq!(fs::read(root.join("out.cache"))?, b"\xffabc");
        assert_eq!(fs::read(root.join("err.cache"))?, b"def");
        let off = probe(name, "", "out", "err")?;
        assert_eq!(fs::read_dir(off.path())?.count(), 0);
        Ok(())
    }

    #[test]
    fn archive_tee_is_visible_before_exit_and_keeps_signal_status() -> Result<()> {
        let name = "archive_tee_is_visible_before_exit_and_keeps_signal_status";
        if env::var_os("REPORT_OBSERVATION_PROBE").is_none() {
            let tmp = probe(name, "phases", "out", "err")?;
            assert_eq!(fs::read(tmp.path().join("out.cache"))?, b"one\ntwo\n");
            let events = events(tmp.path())?;
            assert_eq!(events.len(), 4);
            assert_eq!(events[1]["command"], "/bin/bash");
            assert_eq!(events[2]["raw_exit"], 143);
            assert_eq!(events[2]["error"], Value::Null);
            return Ok(());
        }
        reader_start();
        let mut cmd = Command::new("/bin/bash");
        cmd.current_dir(env::current_dir()?).args([
            "-c",
            r#"
            echo one
            for ((i=0;i<100;i++)); do
                if [[ -s out.cache ]]; then echo two; kill -TERM $$; fi
                /bin/sleep 0.01
            done
            exit 9
        "#,
        ]);
        let output = report_process::run(&mut cmd, report_process::Check::Archive)?;
        assert_eq!(output.stdout, b"one\ntwo\n");
        assert_eq!(exit_status(output.status), 143);
        reader_finish(2);
        Ok(())
    }

    #[test]
    fn writer_and_receipt_share_one_copy_and_failures_are_stream_local() -> Result<()> {
        if env::var_os("REPORT_OBSERVATION_PROBE").is_some() {
            reader_start();
            let args =
                ["/bin/sh", "-c", "printf child; printf err >&2; exit 37"].map(OsString::from);
            let code = report_command::run(
                &env::current_dir()?,
                &args,
                b"receipt\n",
                Duration::from_secs(3),
            );
            assert_eq!(code, 37);
            reader_finish(code);
            return Ok(());
        }
        let name = "writer_and_receipt_share_one_copy_and_failures_are_stream_local";
        let tmp = probe(name, "phases", "out", "err")?;
        assert_eq!(fs::read(tmp.path().join("out.cache"))?, b"receipt\nchild");
        assert_eq!(fs::read(tmp.path().join("err.cache"))?, b"err");
        let failure = probe(name, "phases", "missing/out", "err")?;
        assert_eq!(fs::read(failure.path().join("err.cache"))?, b"err");
        assert_eq!(events(failure.path())?[3]["raw_exit"], 37);
        let disabled = probe(name, "missing/phases", "out", "")?;
        assert_eq!(
            fs::read(disabled.path().join("out.cache"))?,
            b"receipt\nchild"
        );
        assert!(!disabled.path().join(".cache").exists());
        Ok(())
    }
}
