//! Shared JSONL transport. Each operation owns its event names and fields.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// ASCII letters, digits, underscore, dot and hyphen.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (97 <= byte <= 122 || 65 <= byte <= 90 || 48 <= byte <= 57
        || byte == 95 || byte == 46 || byte == 45),
))]
pub(crate) fn script_byte(byte: u8) -> bool {
    matches!(byte, 97..=122 | 65..=90 | 48..=57 | 95 | 46 | 45)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use serde_json::Value;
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

    pub(crate) fn diagnostic(event: &str, kind: &str) {
        if env::var("TRURETURING_MAINTENANCE_LOG_DIAGNOSTICS").as_deref() == Ok("1") {
            let _ = writeln!(
                io::stderr(),
                "MAINTENANCE_LOG_WARNING event={event} error_type={kind}"
            );
        }
    }

    pub(crate) fn setting(key: &str) -> Option<String> {
        env::var(format!("TRURETURING_MAINTENANCE_{key}"))
            .ok()
            .filter(|s| !s.is_empty())
    }

    fn log_path(
        root: &Path,
        script: &str,
        allowed: impl FnOnce(&Path) -> bool,
    ) -> io::Result<Option<PathBuf>> {
        if !script.bytes().all(super::script_byte) {
            return Err(io::Error::other("invalid maintenance script name"));
        }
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
        if !allowed(&directory) {
            return Ok(None);
        }
        DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&directory)?;
        Ok(Some(directory.join(format!("{script}.jsonl"))))
    }

    pub(crate) struct Sink {
        path: Option<PathBuf>,
        context: Value,
        start: Instant,
    }
    impl Sink {
        pub(crate) fn new(
            root: &Path,
            script: &str,
            context: Value,
            start: Instant,
            allowed: impl FnOnce(&Path) -> bool,
        ) -> Self {
            let path = log_path(root, script, allowed)
                .map_err(|e| diagnostic("initialize", error_kind(&e)))
                .ok()
                .flatten();
            Self {
                path,
                context,
                start,
            }
        }

        pub(crate) fn duration(&self) -> f64 {
            (self.start.elapsed().as_secs_f64() * 1000.).round() / 1000.
        }

        pub(crate) fn emit(&self, event: &str, mut fields: Value) {
            let Some(path) = &self.path else { return };
            let now = OffsetDateTime::now_utc();
            fields["time"] = serde_json::json!(format!(
                "{}T{:02}:{:02}:{:02}.{:03}+00:00",
                now.date(),
                now.hour(),
                now.minute(),
                now.second(),
                now.millisecond()
            ));
            fields["event"] = serde_json::json!(event);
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
    }
}
