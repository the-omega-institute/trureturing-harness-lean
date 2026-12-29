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

#[cfg(not(verus_keep_ghost))]
pub(super) mod runtime {
    pub use crate::maintenance::runtime::error_kind;
    use crate::maintenance::{
        runtime::{Sink, diagnostic, setting},
        script_byte,
    };
    use serde_json::json;
    use std::env;
    use std::path::Path;
    use std::time::Instant;

    pub struct Journal {
        sink: Sink,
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
            if !script.bytes().all(script_byte) {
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
            let log = Self {
                sink: Sink::new(root, script, context, start, |_| true),
                operation,
                mode: mode.to_owned(),
            };
            log.sink
                .emit("run_started", json!({"action":script,"operation":null}));
            log.sink.emit(
                "operation_started",
                json!({"mode":mode,"action":operation,"operation":operation}),
            );
            log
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
            self.sink.emit("operation_finished", operation);
            fields["reason_code"] = json!(kind);
            fields["exit_code"] = json!(code);
            fields["stage"] = json!("preflight");
            fields["duration_seconds"] = json!(self.sink.duration());
            self.sink.emit("run_finished", fields);
        }
    }
}
