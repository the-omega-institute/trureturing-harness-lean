#![cfg(not(verus_keep_ghost))]
use super::{
    blob, can_publish, compiler_exit, read, sdk,
    transport::{retry, Failure, Http, Remote, Result},
    write, Phase,
};
use crate::cache::Family;
use lean_build_cache::transport::{compiler_lookup, matches_key};
use serde_json::Value;
use std::{
    env, fs, io,
    path::Path,
    process::ExitCode,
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

pub(crate) fn publisher(env: &impl Fn(&str) -> String, event: &str) -> bool {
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

pub(super) fn authorize(
    op: &str,
    assigned_catalog: bool,
    env: &impl Fn(&str) -> String,
) -> Result<()> {
    if (assigned_catalog
        || matches!(
            op,
            "put-unit"
                | "put-catalog"
                | "list-catalog-sources"
                | "get-assigned"
                | "get-unit-assigned"
        ))
        && !publisher(env, &env("GITHUB_EVENT_NAME"))
    {
        return Err(Failure::invalid(
            "Report cache writes require the protected report publisher",
        ));
    }
    Ok(())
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
    authorize(op, false, &env)?;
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
                authorize(op, true, &env)?;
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

// Compiler checkpoints use the SDK archive version and an alternate
// reservation prefix. Report units use a different key and raw payload.
fn compiler_unit(
    remote: &impl Remote,
    args: &[String],
    env: &impl Fn(&str) -> String,
) -> Result<bool> {
    if !publisher(env, &env("GITHUB_EVENT_NAME")) {
        return Err(Failure::invalid(
            "Compiler unit reads require the protected report publisher",
        ));
    }
    let invalid = || Failure::invalid("Invalid compiler unit address");
    let [id, sha, size, destination] = args else {
        return Err(invalid());
    };
    let key = format!("lean-compiler-unit-v1-{id}-{sha}-{size}");
    let (digest, bytes) = compiler_lookup(id.as_bytes(), key.as_bytes()).ok_or_else(invalid)?;
    // The shared parser also accepts keys with a retry suffix. The assignment
    // itself requires the canonical decimal length and the exact supplied digest.
    if digest != sha.as_bytes() || bytes.to_string() != *size {
        return Err(invalid());
    }
    let prefix = format!("{key}-retry-");
    let location = retry(remote, Phase::Lookup, || {
        blob::lookup(remote, &key, sdk::version(), Some(&prefix))
    })?;
    let Some(hit) = location.filter(|row| matches_key(key.as_bytes(), row.key.as_bytes(), true))
    else {
        return Ok(false);
    };
    retry(remote, Phase::Download, || {
        sdk::install(remote.get(&hit.url)?, sha, bytes, Path::new(destination))
    })?;
    Ok(true)
}

pub(super) fn execute(
    remote: &impl Remote,
    args: &[String],
    env: impl Fn(&str) -> String,
) -> (u8, Option<Failure>) {
    if let [op, rest @ ..] = args {
        if op == "compiler-unit" {
            let result = compiler_unit(remote, rest, &env);
            let status = compiler_exit(
                result.as_ref().ok().copied(),
                result.as_ref().is_err_and(|e| e.corrupt),
            );
            return (status, result.err());
        }
    }
    let error = dispatch(remote, args, env).err();
    (u8::from(error.is_some()), error)
}

pub(crate) fn run() -> ExitCode {
    let Ok(args) = serde_json::from_reader::<_, Vec<String>>(io::stdin().lock()) else {
        eprintln!("report-cache: Invalid Report cache arguments");
        return ExitCode::FAILURE;
    };
    let remote = Http::new();
    let (status, error) = execute(&remote, &args, |key| env::var(key).unwrap_or_default());
    if let Some(failure) = error {
        eprintln!("report-cache: {failure}");
    }
    remote.summary();
    ExitCode::from(status)
}
