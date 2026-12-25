//! Native Inspector subprocess and optional request / child diagnostics.
#![cfg(not(verus_keep_ghost))]
use crate::inspector_materials::runtime::close_file;
use crate::inspector_prepare::runtime::{FileError, io_message, optional, phase_with};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File, OpenOptions},
    io::{self, Seek, SeekFrom, Write},
    os::unix::{fs::OpenOptionsExt, process::ExitStatusExt},
    path::{Path, PathBuf},
    process::Command,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub(crate) fn digest(path: &Path) -> Result<String> {
    let mut source = File::open(path).map_err(|e| FileError::reading(e, path))?;
    let mut hash = Sha256::new();
    io::copy(&mut source, &mut hash)?;
    Ok(format!("{:x}", hash.finalize()))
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
    origin: Option<&Value>,
) -> Result<PathBuf> {
    let source = digest(&root.join("tools/lean-inspector/Inspector.lean"))?;
    let inspector = match origin {
        Some(record) => record["inspector_executable_sha256"].clone(),
        None => json!(digest(executable)?),
    };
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
    pub origin: Option<&'a Value>,
    pub request_file: Option<&'a Path>,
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
            if let Some(path) = self.request_file {
                command.arg("--request-file").arg(path);
            } else {
                command.args(self.arguments);
            }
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
            if !status.success() {
                let code = status
                    .code()
                    .unwrap_or_else(|| -status.signal().unwrap_or(1));
                return Err(format!("raw.reader_failed:exit={code}").into());
            }
            Ok(())
        })
    }
}
