#![cfg(not(verus_keep_ghost))]
use super::{
    can_publish, read,
    transport::{Failure, Http, Remote, Result},
    write,
};
use crate::cache::Family;
use serde_json::Value;
use std::{
    env, fs, io,
    path::Path,
    time::{Duration, Instant},
};

pub(super) struct Progress(Option<Instant>);
impl Progress {
    pub(super) fn log(&mut self, verb: &str, summary: impl FnOnce() -> Value) {
        if let Some(t) = self.0.as_mut() {
            if t.elapsed() >= Duration::from_secs(30) {
                println!("Report Actions Cache {verb} progress {}", summary());
                *t = Instant::now();
            }
        }
    }
}

fn publisher(env: &impl Fn(&str) -> String, event: &str) -> bool {
    can_publish(super::Publisher {
        repository: env("GITHUB_REPOSITORY") == "the-omega-institute/trureturing",
        dev: env("GITHUB_REF") == "refs/heads/dev",
        protected: env("GITHUB_REF_PROTECTED") == "true",
        writes: env("STRATALINT_CACHE_WRITES") == "true",
        workflow: env("GITHUB_WORKFLOW_REF")
            == concat!(
                "the-omega-institute/trureturing/",
                ".github/workflows/report-release-publish.yml@refs/heads/dev"
            ),
        scheduled: event == "schedule",
        workflow_run: event == "workflow_run",
        dispatch: event == "workflow_dispatch",
    })
}

// The caller owns the request and output paths. Service URLs never enter JSON
// on stdin, the checkpoint or the public diagnostics.
pub(super) fn dispatch(
    remote: &impl Remote,
    args: &[String],
    env: impl Fn(&str) -> String,
) -> Result<()> {
    let invalid = || Failure::invalid("Invalid Report cache request");
    let [op, input, output, tail @ ..] = args else {
        return Err(invalid());
    };
    let op = op.as_str();
    let family = match op {
        "get" | "get-assigned" => Family::Facet,
        "get-unit" | "get-unit-assigned" | "put-unit" => Family::Unit,
        "list-catalog-sources" | "put-catalog" | "get-catalog" | "get-catalog-base" => {
            Family::Catalog
        }
        _ => return Err(invalid()),
    };
    let source = match tail {
        [] => None,
        [s] if matches!(op, "get-catalog" | "get-catalog-base") => Some(s.as_str()),
        _ => return Err(invalid()),
    };
    let event = env("GITHUB_EVENT_NAME");
    let lane = env("INPUT_OPERATION");
    let progress =
        Progress(matches!(lane.as_str(), "publish" | "finalize-lane").then(Instant::now));
    let require_publisher = || {
        if publisher(&env, &event) {
            Ok(())
        } else {
            Err(Failure::invalid(
                "Report cache writes require the protected report publisher",
            ))
        }
    };
    if matches!(
        op,
        "put-unit" | "put-catalog" | "list-catalog-sources" | "get-assigned" | "get-unit-assigned"
    ) {
        require_publisher()?;
    }
    let request: Value = serde_json::from_slice(&fs::read(input)?).map_err(|_| invalid())?;
    let output = Path::new(output);
    match op {
        "list-catalog-sources" => read::sources(remote, &request, output),
        "put-unit" | "put-catalog" => write::put(
            remote,
            family,
            request.as_array().ok_or_else(invalid)?,
            output,
            progress,
        ),
        _ => {
            let strict = op == "get-catalog-base";
            let assigned_catalog = strict && !request.is_array();
            if assigned_catalog {
                require_publisher()?;
            }
            read::Query {
                family,
                source,
                strict,
                assigned: assigned_catalog || op.ends_with("-assigned"),
                pull: event == "pull_request",
                final_lane: lane == "finalize-lane",
            }
            .get(remote, &request, output, progress)
        }
    }
}

pub(crate) fn run() -> std::result::Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = serde_json::from_reader(io::stdin().lock())
        .map_err(|_| "Invalid Report cache arguments")?;
    let remote = Http::new();
    let outcome = dispatch(&remote, &args, |key| env::var(key).unwrap_or_default());
    remote.summary();
    Ok(outcome?)
}
