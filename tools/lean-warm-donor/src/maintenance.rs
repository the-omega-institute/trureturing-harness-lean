#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Each undecodable filesystem byte retains its low eight bits. Valid UTF-8
// goes through the ordinary JSON string encoder.
#[cfg_attr(verus_keep_ghost, verus_spec(unit => ensures
    unit as int == 0xdc00 + byte as int,
    byte >= 128 ==> 0xdc80 <= unit <= 0xdcff,
))]
fn surrogate_escape(byte: u8) -> u16 {
    0xdc00 + byte as u16
}

#[cfg(not(verus_keep_ghost))]
pub use native::{MaintenanceLog, RUN_ID};

#[cfg(not(verus_keep_ghost))]
mod native {
    use std::env;
    use std::ffi::{CStr, CString, OsStr, OsString};
    use std::fmt::Write as _;
    use std::fs::{self, DirBuilder, OpenOptions};
    use std::io::{self, Write};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::Instant;
    use time::{macros::format_description, OffsetDateTime};
    use uuid::Uuid;

    pub const RUN_ID: &str = "TRURETURING_MAINTENANCE_RUN_ID";
    const PARENT_RUN_ID: &str = "TRURETURING_MAINTENANCE_PARENT_RUN_ID";
    const LOG_DIR: &str = "TRURETURING_MAINTENANCE_LOG_DIR";

    // Match Python's ensure_ascii and filesystem surrogateescape. A path can mix
    // UTF-8 characters with individual undecodable bytes on the same checkout.
    fn json_string(input: &OsStr) -> String {
        let mut out = String::from("\"");
        for chunk in input.as_bytes().utf8_chunks() {
            for c in chunk.valid().chars() {
                match c {
                    '"' => out.push_str("\\\""),
                    '\\' => out.push_str("\\\\"),
                    '\u{8}' => out.push_str("\\b"),
                    '\u{c}' => out.push_str("\\f"),
                    '\n' => out.push_str("\\n"),
                    '\r' => out.push_str("\\r"),
                    '\t' => out.push_str("\\t"),
                    ' '..='~' => out.push(c),
                    _ => {
                        for unit in c.encode_utf16(&mut [0; 2]) {
                            write!(out, "\\u{unit:04x}").unwrap();
                        }
                    }
                }
            }
            for byte in chunk.invalid() {
                write!(out, "\\u{:04x}", super::surrogate_escape(*byte)).unwrap();
            }
        }
        out.push('"');
        out
    }

    fn setting(name: &str) -> Option<OsString> {
        env::var_os(name).filter(|value| !value.is_empty())
    }

    fn user_home(name: &[u8]) -> Option<PathBuf> {
        let account = CString::new(name).ok()?;
        // The donor runs single-threaded. Copy the result before the next libc lookup.
        let entry = unsafe {
            if name.is_empty() {
                libc::getpwuid(libc::getuid())
            } else {
                libc::getpwnam(account.as_ptr())
            }
        };
        if entry.is_null() {
            return None;
        }
        let dir = unsafe { CStr::from_ptr((*entry).pw_dir) };
        Some(PathBuf::from(OsStr::from_bytes(dir.to_bytes())))
    }

    fn configured_directory(value: &OsStr) -> PathBuf {
        // The previous observer resolved relative settings in its own working directory (/).
        let bytes = value.as_bytes();
        if let Some(tail) = bytes.strip_prefix(b"~") {
            let end = tail.iter().position(|b| *b == b'/').unwrap_or(tail.len());
            let name = &tail[..end];
            let home = if name.is_empty() {
                env::var_os("HOME").map(PathBuf::from)
            } else {
                None
            };
            if let Some(home) = home.or_else(|| user_home(name)) {
                let remainder = tail[end..]
                    .iter()
                    .position(|b| *b != b'/')
                    .map(|start| &tail[end + start..])
                    .unwrap_or_default();
                return Path::new("/").join(home).join(OsStr::from_bytes(remainder));
            }
        }
        Path::new("/").join(value)
    }

    fn log_file(repository: &Path) -> Option<PathBuf> {
        let directory = if let Some(configured) = setting(LOG_DIR) {
            configured_directory(&configured)
        } else {
            let output = Command::new("git")
                .arg("-C")
                .arg(repository)
                .args(["rev-parse", "--path-format=absolute", "--git-common-dir"])
                .output()
                .ok()?;
            let common = Path::new(OsStr::from_bytes(output.stdout.strip_suffix(b"\n")?));
            if !output.status.success() || !common.is_absolute() {
                return None;
            }
            common.join("maintenance-logs")
        };
        DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&directory)
            .ok()?;
        Some(directory.join("warm-donor.jsonl"))
    }

    pub struct MaintenanceLog {
        pub run_id: String,
        path: Option<PathBuf>,
        context: String,
        started: Instant,
    }

    impl MaintenanceLog {
        pub fn begin(repository: &Path) -> Self {
            let started = Instant::now();
            let run_id = Uuid::new_v4().simple().to_string();
            let parent = setting(RUN_ID)
                .filter(|id| id != OsStr::new(&run_id))
                .or_else(|| env::var_os(PARENT_RUN_ID));
            let parent = parent
                .as_deref()
                .map(json_string)
                .unwrap_or_else(|| "null".into());
            // SAFETY: getppid has no parameters or memory effects.
            let parent_pid = unsafe { libc::getppid() };
            let context = format!(
                r#""parent_pid":{parent_pid},"parent_run_id":{parent},"pid":{},"repository":{},"run_id":"{run_id}","schema":1,"script":"warm-donor""#,
                std::process::id(),
                json_string(repository.as_os_str())
            );
            let log = Self {
                run_id,
                path: log_file(repository),
                context,
                started,
            };
            let _ = log.append(r#""event":"run_started""#);
            log
        }

        fn append(&self, fields: &str) -> io::Result<()> {
            let Some(path) = &self.path else {
                return Ok(());
            };
            let format = format_description!(
                "[year]-[month]-[day]T[hour]:[minute]:[second].[subsecond digits:3]+00:00"
            );
            let now = OffsetDateTime::now_utc()
                .format(format)
                .map_err(io::Error::other)?;
            let row = format!("{{{fields},{},\"time\":\"{now}\"}}\n", self.context);
            let mut file = OpenOptions::new()
                .create(true)
                .append(true)
                .mode(0o600)
                .open(path)?;
            file.set_permissions(fs::Permissions::from_mode(0o600))?;
            file.lock()?;
            file.write_all(row.as_bytes())
        }

        pub fn finish(self, code: i32) {
            let seconds = self.started.elapsed().as_secs_f64();
            let _ = self.append(&format!(
                r#""duration_seconds":{seconds:.3},"event":"run_finished","exit_code":{code}"#
            ));
        }
    }
}
