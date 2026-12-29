//! Maintenance observations never choose a build or cache outcome.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(label => ensures
    !archive_failed ==> label == "none",
    archive_failed && warm ==> label == "warm",
    archive_failed && !warm && cold ==> label == "build_required",
    archive_failed && !warm && !cold ==> label == "unknown",
))]
fn fallback(archive_failed: bool, warm: bool, cold: bool) -> &'static str {
    if !archive_failed {
        "none"
    } else if warm {
        "warm"
    } else if cold {
        "build_required"
    } else {
        "unknown"
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::{outside_lake, Journal};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::maintenance::runtime::{setting, Sink};
    use serde_json::{json, Value};
    use std::{path::Path, process::Command, time::Instant};

    const SCRIPT: &str = "lean-cache-ensure";
    pub(in crate::lake::cache) struct Journal {
        sink: Sink,
        last: Value,
        id: String,
        parent: Option<String>,
    }

    // Creating a configured log directory must never create a Lake tree,
    // change its probe, or write through an alias while another producer owns it.
    pub(in crate::lake::cache) fn outside_lake(root: &Path, directory: &Path) -> bool {
        let Ok(path) = std::path::absolute(directory) else {
            return false;
        };
        let touches_lake = |p: &Path| p.iter().any(|name| name.eq_ignore_ascii_case(".lake"));
        if touches_lake(&path) {
            return false;
        }
        for base in path.ancestors() {
            let resolved = match base.canonicalize() {
                Ok(dir) => dir,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(_) => return false,
            };
            let tail = path.strip_prefix(base).expect("path ancestor");
            if tail
                .components()
                .any(|part| matches!(part, std::path::Component::ParentDir))
            {
                return false;
            }
            let target = resolved.join(tail);
            if touches_lake(&target) {
                return false;
            }
            // A second alias can hide a link from this checkout into
            // another tree, even when that target has an unrelated name.
            let lake = root.join(".lake");
            return !lake.is_symlink()
                || match lake.canonicalize() {
                    Ok(other) => !target.starts_with(other),
                    // An existing runner directory cannot be inside a missing
                    // tree. Never create directories through a dangling alias.
                    Err(e) => e.kind() == std::io::ErrorKind::NotFound && target.is_dir(),
                };
        }
        false
    }

    impl Journal {
        pub(in crate::lake::cache) fn start(root: &Path) -> Self {
            let start = Instant::now();
            let id = uuid::Uuid::new_v4().simple().to_string();
            let parent = setting("RUN_ID").or_else(|| setting("PARENT_RUN_ID"));
            let context = json!({"schema":1,"script":SCRIPT,"repository":root.to_string_lossy(),
                "pid":std::process::id(),"parent_pid":null,"run_id":id,"parent_run_id":parent});
            let sink = Sink::new(root, SCRIPT, context, start, |directory| {
                outside_lake(root, directory)
            });
            sink.emit("run_started", json!({}));
            Self {
                sink,
                id,
                parent,
                last: json!({}),
            }
        }

        pub(in crate::lake::cache) fn child(&self, cmd: &mut Command, root: &Path) {
            cmd.env("TRURETURING_MAINTENANCE_RUN_ID", &self.id)
                .env("TRURETURING_MAINTENANCE_SCRIPT", SCRIPT)
                .env("TRURETURING_MAINTENANCE_REPOSITORY", root);
            if let Some(parent) = &self.parent {
                cmd.env("TRURETURING_MAINTENANCE_PARENT_RUN_ID", parent);
            }
        }

        fn record(&mut self, fields: Value) {
            self.sink.emit("operation_finished", fields.clone());
            self.last = fields;
        }

        pub(in crate::lake::cache) fn receipt(&mut self, line: &[u8], success: bool) {
            let Some(row) = line
                .strip_prefix(b"LEAN_CACHE ")
                .and_then(|payload| serde_json::from_slice::<Value>(payload).ok())
            else {
                return;
            };
            let failed = matches!(
                row["archive_status"].as_str(),
                Some("miss" | "rejected" | "failed")
            );
            let warm = row["project_olean_state"] == "warm" && row["mathlib_olean_state"] == "warm";
            let cold = row["project_olean_state"] == "cold" || row["mathlib_olean_state"] == "cold";
            let method = row["method"].as_str().unwrap_or("none");
            let stage = if success {
                "complete"
            } else if method == "none" {
                "preflight"
            } else {
                method
            };
            let reason = if failed {
                Some("optional_archive_unsuccessful")
            } else if success {
                None
            } else {
                Some("ensure_failed")
            };
            let mut fields = json!({"action":"ensure-cache","operation":"ensure-cache",
                "status":row["status"],"outcome":row["status"],"stage":stage,"reason_code":reason,
                "error_type":(!success).then_some("CommandResult"),
                "degraded":failed,"cache_fallback":super::fallback(failed,warm,cold)});
            for key in [
                "method",
                "archive_status",
                "archive_mode",
                "project_olean_state",
                "mathlib_olean_state",
                "stamp_miss",
            ] {
                if row[key].is_string() {
                    fields[key] = row[key].clone();
                }
            }
            self.record(fields);
        }

        pub(in crate::lake::cache) fn finish(mut self, code: u8, interrupted: bool) {
            if interrupted {
                self.record(json!({"action":"ensure-cache","operation":"ensure-cache",
                    "stage":"cache-ensure","status":"interrupted","outcome":"interrupted",
                    "reason_code":"signal","error_type":null}));
            }
            self.last["exit_code"] = json!(code);
            self.last["duration_seconds"] = json!(self.sink.duration());
            self.sink.emit("run_finished", self.last);
        }
    }
}
