//! Native Inspector subprocess and optional request / child diagnostics.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(accepted => ensures accepted == (code == Some(0i32))))]
fn accepted(code: Option<i32>) -> bool {
    matches!(code, Some(0))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::*;
#[cfg(not(verus_keep_ghost))]
mod runtime {
    use crate::observer_io::close_file;
    use crate::report_shard_verify::runtime::{digest, io_message};
    use serde_json::{Value, json};
    use std::env;
    use std::{
        fs::{self, File, OpenOptions},
        io::{self, Seek, SeekFrom, Write},
        os::unix::{fs::OpenOptionsExt, process::ExitStatusExt},
        path::{Path, PathBuf},
        process::Command,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    pub(crate) fn optional(name: &str) -> Option<PathBuf> {
        env::var_os(name)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    }

    fn emit(path: &Path, name: &str, context: &str, success: Option<bool>) -> io::Result<()> {
        use io::Write;
        let mut file = fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(path)?;
        // Match Python's time.monotonic_ns on each report worker platform.
        #[cfg(target_os = "macos")]
        let clock = libc::CLOCK_UPTIME_RAW;
        #[cfg(not(target_os = "macos"))]
        let clock = libc::CLOCK_MONOTONIC;
        let mut now = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: now is writable for the duration of the call.
        if unsafe { libc::clock_gettime(clock, &mut now) } != 0 {
            return Err(io::Error::last_os_error());
        }
        let ms = now.tv_sec * 1000 + now.tv_nsec / 1_000_000;
        let boundary = if success.is_some() { "finish" } else { "start" };
        let result = success
            .map(|ok| format!(", \"success\": {ok}"))
            .unwrap_or_default();
        let event = format!(
            "{{\"phase\": \"{name}\", \"boundary\": \"{boundary}\", \"monotonic_ms\": {ms}{context}{result}}}\n"
        );
        file.write_all(event.as_bytes())
    }

    pub(crate) fn phase_with<T>(
        path: Option<&Path>,
        name: &str,
        context: &str,
        work: impl FnOnce() -> Result<T>,
    ) -> Result<T> {
        use io::Write;
        let record = |success| {
            let Some(path) = path else { return };
            if let Err(error) = emit(path, name, context, success) {
                let _ = writeln!(
                    io::stderr(),
                    "LEAN_INSPECTOR_DIAGNOSTIC_UNAVAILABLE native phases: {}",
                    io_message(&error, path)
                );
            }
        };
        record(None);
        let result = work();
        record(Some(result.is_ok()));
        result
    }

    fn diagnostic(label: &str, error: impl std::fmt::Display) {
        let _ = writeln!(
            io::stderr(),
            "LEAN_INSPECTOR_DIAGNOSTIC_UNAVAILABLE native {label}: {error}"
        );
    }

    fn retain(
        path: &Path,
        root: &Path,
        executable: &Path,
        arguments: &[String],
        utilities: &Value,
        origin: &Value,
    ) -> Result<PathBuf> {
        let source = digest(&root.join("tools/lean-inspector/Inspector.lean"))?;
        let inspector = &origin["inspector_executable_sha256"];
        let toolchain = root.join("lean-toolchain");
        let pin = fs::read_to_string(&toolchain).map_err(|e| io_message(&e, &toolchain))?;
        let payload = json!({
            "cwd":root, "executable":executable, "arguments":arguments,
            "utilities": utilities, "origin":origin, "inspector_source_sha256":source,
            "inspector_executable_sha256":inspector,
            "lean_toolchain":pin.replace("\r\n","\n").replace('\r',"\n")
        });
        let parent = std::path::absolute(path)?
            .parent()
            .ok_or("missing capture directory")?
            .to_owned();
        let tmp = parent.join(format!("native-request-{}.json.tmp", uuid::Uuid::new_v4()));
        let mut file = OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .open(&tmp)?;
        let capture = tmp.with_extension("");
        let result = (|| -> Result<()> {
            serde_json::to_writer(&mut file, &payload)?;
            file.write_all(b"\n")?;
            close_file(file)?;
            fs::rename(&tmp, &capture)?;
            Ok(())
        })();
        if let Err(error) = fs::remove_file(&tmp) {
            if error.kind() != io::ErrorKind::NotFound {
                diagnostic("request temporary cleanup", error);
            }
        }
        result?;
        Ok(capture)
    }

    struct Capture {
        file: File,
        start: u64,
        channel: &'static str,
    }
    impl Capture {
        fn open(command: &mut Command, channel: &'static str) -> Option<Self> {
            let path = optional(&format!(
                "STRATALINT_INSPECTOR_CHILD_{}",
                channel.to_uppercase()
            ))?;
            let result = (|| -> io::Result<Self> {
                let mut file = OpenOptions::new()
                    .read(true)
                    .append(true)
                    .create(true)
                    .open(&path)?;
                let start = file.seek(SeekFrom::End(0))?;
                if channel == "stdout" {
                    command.stdout(file.try_clone()?);
                } else {
                    command.stderr(file.try_clone()?);
                }
                Ok(Self {
                    file,
                    start,
                    channel,
                })
            })();
            match result {
                Ok(capture) => Some(capture),
                Err(error) => {
                    diagnostic(&format!("child {channel}"), io_message(&error, &path));
                    None
                }
            }
        }
        fn forward(mut self, mut output: impl Write) {
            let result = (|| -> io::Result<()> {
                self.file.seek(SeekFrom::Start(self.start))?;
                io::copy(&mut self.file, &mut output)?;
                output.flush()
            })();
            if let Err(error) = result {
                diagnostic(&format!("child forwarding {}", self.channel), error);
            }
            if let Err(error) = close_file(self.file) {
                diagnostic(&format!("child close {}", self.channel), error);
            }
        }
    }

    pub(crate) struct Request<'a> {
        pub root: &'a Path,
        pub executable: &'a Path,
        pub arguments: &'a [String],
        pub utilities: &'a Value,
        pub origin: &'a Value,
        pub request_file: &'a Path,
    }

    impl Request<'_> {
        pub fn run(&self, phases: Option<&Path>, phase: &str) -> Result<()> {
            let capture = phases.and_then(|path| {
                match retain(
                    path,
                    self.root,
                    self.executable,
                    self.arguments,
                    self.utilities,
                    self.origin,
                ) {
                    Ok(value) => Some(value),
                    Err(error) => {
                        diagnostic("request capture", error);
                        None
                    }
                }
            });
            let context = format!(
                ", \"request_capture\": {}",
                serde_json::to_string(&capture)?
            );
            phase_with(phases, phase, &context, || {
                let mut command = Command::new(self.executable);
                command.current_dir(self.root);
                command.arg("--request-file").arg(self.request_file);
                let stdout = Capture::open(&mut command, "stdout");
                let stderr = Capture::open(&mut command, "stderr");
                let result = command.status();
                drop(command);
                if let Some(stream) = stdout {
                    stream.forward(io::stdout().lock());
                }
                if let Some(stream) = stderr {
                    stream.forward(io::stderr().lock());
                }
                let status = result.map_err(|e| io_message(&e, self.executable))?;
                if !super::accepted(status.code()) {
                    let code = status
                        .code()
                        .unwrap_or_else(|| -status.signal().unwrap_or(1));
                    return Err(format!("raw.reader_failed:exit={code}").into());
                }
                Ok(())
            })
        }
    }
}
