//! Journal failures must not change preflight or sparse selection decisions.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The journal, stdout receipt and process share the first signal's exit code.
#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    (code == 130) == interrupt,
    (code == 143) == (!interrupt && terminate),
    (code == 2) == (!interrupt && !terminate),
    code != 0,
))]
pub(super) fn exit_code(interrupt: bool, terminate: bool) -> u8 {
    if interrupt {
        130
    } else if terminate {
        143
    } else {
        2
    }
}

// ASCII letters, digits, underscore, dot and hyphen.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (97 <= byte <= 122 || 65 <= byte <= 90 || 48 <= byte <= 57
        || byte == 95 || byte == 46 || byte == 45),
))]
fn script_byte(byte: u8) -> bool {
    matches!(byte, 97..=122 | 65..=90 | 48..=57 | 95 | 46 | 45)
}

#[cfg(not(verus_keep_ghost))]
pub(super) mod runtime {
    use serde_json::{Value, json};
    use std::env;
    use std::fs::{DirBuilder, OpenOptions, Permissions};
    use std::io::{self, Write};
    use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::time::Instant;
    use time::OffsetDateTime;

    pub fn error_kind(e: &io::Error) -> &'static str {
        match e.kind() {
            io::ErrorKind::NotFound => "FileNotFoundError",
            io::ErrorKind::AlreadyExists => "FileExistsError",
            io::ErrorKind::PermissionDenied => "PermissionError",
            io::ErrorKind::IsADirectory => "IsADirectoryError",
            io::ErrorKind::NotADirectory => "NotADirectoryError",
            _ => "OSError",
        }
    }

    fn diagnostic(event: &str, kind: &str) {
        if env::var("TRURETURING_MAINTENANCE_LOG_DIAGNOSTICS").as_deref() == Ok("1") {
            let _ = writeln!(
                io::stderr(),
                "MAINTENANCE_LOG_WARNING event={event} error_type={kind}"
            );
        }
    }

    fn setting(key: &str) -> Option<String> {
        env::var(format!("TRURETURING_MAINTENANCE_{key}"))
            .ok()
            .filter(|s| !s.is_empty())
    }

    fn log_path(root: &Path, script: &str) -> io::Result<PathBuf> {
        let directory = if let Some(value) = setting("LOG_DIR") {
            let path = PathBuf::from(value);
            match (path.strip_prefix("~"), env::var_os("HOME")) {
                (Ok(rest), Some(home)) => PathBuf::from(home).join(rest),
                _ => path,
            }
        } else {
            let common = Command::new("git")
                .arg("-C")
                .arg(root)
                .args(["rev-parse", "--path-format=absolute", "--git-common-dir"])
                .output()?;
            let path = PathBuf::from(String::from_utf8_lossy(&common.stdout).trim());
            if !common.status.success() || !path.is_absolute() {
                return Err(io::Error::other("git common directory is unavailable"));
            }
            path.join("maintenance-logs")
        };
        DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&directory)?;
        Ok(directory.join(format!("{script}.jsonl")))
    }

    pub struct Journal {
        path: Option<PathBuf>,
        start: Instant,
        context: Value,
        operation: &'static str,
        mode: String,
    }

    impl Journal {
        pub fn start() -> Self {
            let root = env::current_dir().unwrap_or_default();
            let parent = setting("RUN_ID").or_else(|| setting("PARENT_RUN_ID"));
            Self::begin(
                "lean-cache-publish",
                &root,
                "publish",
                "production",
                None,
                parent,
            )
        }

        pub fn start_selection(mode: &str) -> Option<Self> {
            let script = setting("SCRIPT")?;
            if !script.bytes().all(super::script_byte) {
                diagnostic("initialize", "ValueError");
                return None;
            }
            let root = setting("REPOSITORY")
                .map_or_else(env::current_dir, std::path::absolute)
                .map_err(|e| diagnostic("initialize", error_kind(&e)))
                .ok()?;
            // The observer continues the maintenance run supplied by its launcher.
            Some(Self::begin(
                &script,
                &root,
                "select-base",
                mode,
                setting("RUN_ID"),
                setting("PARENT_RUN_ID"),
            ))
        }

        fn begin(
            script: &str,
            root: &Path,
            operation: &'static str,
            mode: &str,
            run_id: Option<String>,
            parent: Option<String>,
        ) -> Self {
            let start = Instant::now();
            let pid = |name| setting(name).map(|s| s.parse::<i64>()).transpose();
            let (owner, parent_pid) = match (pid("OWNER_PID"), pid("PARENT_PID")) {
                (Ok(o), Ok(p)) => (o, p),
                _ => (None, None),
            };
            let context = json!({
                "schema":1,"script":script,"repository":root.to_string_lossy(),
                "pid":owner.filter(|id|*id!=0).unwrap_or_else(||std::process::id().into()),
                "parent_pid":parent_pid.or_else(||if owner.is_none(){rustix::process::getppid().map(|id|i64::from(id.as_raw_nonzero().get()))}else{None}),
                "run_id":run_id.unwrap_or_else(|| uuid::Uuid::new_v4().simple().to_string()),
                "parent_run_id":parent
            });
            let path = log_path(root, script)
                .map_err(|e| diagnostic("initialize", error_kind(&e)))
                .ok();
            let log = Self {
                path,
                start,
                context,
                operation,
                mode: mode.to_owned(),
            };
            log.emit("run_started", json!({"action":script,"operation":null}));
            log.emit(
                "operation_started",
                json!({"mode":mode,"action":operation,"operation":operation}),
            );
            log
        }

        fn emit(&self, event: &str, mut fields: Value) {
            let Some(path) = &self.path else { return };
            let now = OffsetDateTime::now_utc();
            fields["time"] = json!(format!(
                "{}T{:02}:{:02}:{:02}.{:03}+00:00",
                now.date(),
                now.hour(),
                now.minute(),
                now.second(),
                now.millisecond()
            ));
            fields["event"] = json!(event);
            fields
                .as_object_mut()
                .unwrap()
                .extend(self.context.as_object().unwrap().clone());
            let write = || -> io::Result<()> {
                let mut stream = OpenOptions::new()
                    .create(true)
                    .append(true)
                    .mode(0o600)
                    .custom_flags(
                        (rustix::fs::OFlags::NOFOLLOW | rustix::fs::OFlags::NONBLOCK).bits() as i32,
                    )
                    .open(path)?;
                if !stream.metadata()?.is_file() {
                    return Err(io::Error::other("expected a regular maintenance log"));
                }
                stream.try_lock()?;
                stream.set_permissions(Permissions::from_mode(0o600))?;
                writeln!(stream, "{fields}")
            };
            if let Err(error) = write() {
                diagnostic(event, error_kind(&error));
            }
        }

        pub fn finish(&self, status: &str, kind: &str, code: u8) {
            let category = if status == "interrupted" {
                "cancellation"
            } else {
                kind
            };
            self.complete(status, Some(kind), category, code);
        }

        pub fn finish_selection(&self, status: &str, kind: Option<&str>, code: u8) {
            // The Release observer uses the fallback category even for hit and miss.
            let category = match kind {
                Some("TimeoutError" | "TimeoutExpired") => "timeout",
                Some("KeyboardInterrupt" | "ReleaseInterrupted") => "cancellation",
                Some(name) => name,
                None => "failure",
            };
            self.complete(status, kind, category, code);
        }

        fn complete(&self, status: &str, kind: Option<&str>, category: &str, code: u8) {
            let mut fields = json!({
                "status":status,"outcome":status,"error_type":category,
                "mode":self.mode,"action":self.operation,"operation":self.operation
            });
            let mut operation = fields.clone();
            if let Some(reason) = kind {
                operation["reason_code"] = json!(reason);
            }
            operation["transport"] = json!(self.operation);
            operation["phase"] = json!("preflight");
            self.emit("operation_finished", operation);
            fields["reason_code"] = json!(kind);
            fields["exit_code"] = json!(code);
            fields["stage"] = json!("preflight");
            fields["duration_seconds"] =
                json!((self.start.elapsed().as_secs_f64() * 1000.).round() / 1000.);
            self.emit("run_finished", fields);
        }
    }
}
