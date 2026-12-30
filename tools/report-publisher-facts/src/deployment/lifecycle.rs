//! Reconcile one protected Report publisher attempt with its deployment.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

use crate::inspector_rows::equal_bytes;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (dev && protected),
))]
fn protected_dev(dev: bool, protected: bool) -> bool {
    dev && protected
}

struct Publisher {
    run: u64,
    attempt: u64,
    name: bool,
    workflow: bool,
    dev: bool,
    repository: bool,
    head_repository: bool,
    scheduled: bool,
    workflow_run: bool,
    manual: bool,
    actor: bool,
    triggering_actor: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (0 < run == row.run && 0 < attempt == row.attempt
        && row.name && row.workflow && row.dev && row.repository && row.head_repository
        && (row.scheduled || row.workflow_run || (row.manual && row.actor && row.triggering_actor))),
))]
fn publisher(run: u64, attempt: u64, row: Publisher) -> bool {
    crate::archives::same_session(run, attempt, row.run, row.attempt)
        && row.name
        && row.workflow
        && row.dev
        && row.repository
        && row.head_repository
        && (row.scheduled || row.workflow_run || (row.manual && row.actor && row.triggering_actor))
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (sha.len() == 40 && forall|i: int| 0 <= i < sha.len() ==>
        (48 <= #[trigger] sha@[i] <= 57 || 97 <= sha@[i] <= 102)),
))]
pub(super) fn revision(sha: &[u8]) -> bool {
    crate::policy::report_hex(sha, 40)
}

// Only these final status markers permit the run-level jobs listing.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (message.len() >= 10 && {
        let tail = message@.subrange(message.len() - 10, message.len() as int);
        tail == "(HTTP 500)".spec_bytes() || tail == "(HTTP 502)".spec_bytes()
            || tail == "(HTTP 503)".spec_bytes() || tail == "(HTTP 504)".spec_bytes()
    }),
))]
fn gateway(message: &[u8]) -> bool {
    let end = message.len();
    if end < 10 {
        return false;
    }
    let tail = &message[end - 10..end];
    equal_bytes(tail, "(HTTP 500)".as_bytes())
        || equal_bytes(tail, "(HTTP 502)".as_bytes())
        || equal_bytes(tail, "(HTTP 503)".as_bytes())
        || equal_bytes(tail, "(HTTP 504)".as_bytes())
}

enum Inspection {
    Ignore,
    MissingStatus,
    Once,
    Poll,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action == Inspection::Ignore) <==> (!allowed || skipped || (present && !completed && !running)),
    (action == Inspection::MissingStatus) <==> (allowed && !skipped && !present),
    (action == Inspection::Once) <==> (allowed && !skipped && present && completed),
    (action == Inspection::Poll) <==> (allowed && !skipped && present && !completed && running),
))]
fn inspection(
    allowed: bool,
    skipped: bool,
    present: bool,
    completed: bool,
    running: bool,
) -> Inspection {
    if !allowed || skipped {
        Inspection::Ignore
    } else if !present {
        Inspection::MissingStatus
    } else if completed {
        Inspection::Once
    } else if running {
        Inspection::Poll
    } else {
        Inspection::Ignore
    }
}

// A skipped job needs no fields. Only an expanded child requires a status.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_none() <==> (!skipped && (child.is_none() || (child == Some(true) && active.is_none()))),
    (result == Some(true)) <==> (!skipped && child.is_some()
        && (child != Some(true) || active.is_some())
        && (runner || (child == Some(true) && active == Some(true)))),
    (result == Some(false)) <==> (skipped || (!runner && (child == Some(false)
        || (child == Some(true) && active == Some(false))))),
))]
fn scheduled(
    skipped: bool,
    child: Option<bool>,
    active: Option<bool>,
    runner: bool,
) -> Option<bool> {
    if skipped {
        return Some(false);
    }
    match child {
        None => None,
        Some(false) => Some(runner),
        Some(true) => {
            let live = active?;
            Some(live || runner)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(select => ensures
    select.is_none() <==> (found && matching),
    (select == Some(true)) <==> (!found && matching),
    (select == Some(false)) <==> !matching,
))]
fn candidate(found: bool, matching: bool) -> Option<bool> {
    if found && matching {
        None
    } else {
        Some(matching)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() <==> (sha && task && environment && payload && id.is_some()),
    result.is_some() ==> result == id,
))]
fn deployment_id(
    sha: bool,
    task: bool,
    environment: bool,
    payload: bool,
    id: Option<u64>,
) -> Option<u64> {
    if sha && task && environment && payload {
        id
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(sample => ensures
    sample.is_none() <==> (requested && running.is_none()),
    (sample == Some(true)) <==> (requested && running == Some(true)),
    (sample == Some(false)) <==> (!requested || running == Some(false)),
))]
fn sample_progress(requested: bool, running: Option<bool>) -> Option<bool> {
    if requested {
        running
    } else {
        Some(false)
    }
}

// GitHub's 140-character limit includes the ellipsis.
#[cfg_attr(verus_keep_ghost, verus_spec(prefix => ensures
    prefix.is_none() <==> (characters <= 140),
    (prefix == Some(139usize)) <==> (characters > 140),
))]
fn shorten(characters: usize) -> Option<usize> {
    if characters > 140 {
        Some(139)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(state => ensures
    state.is_none() <==> (completed && conclusion.len() == 0),
    state.is_some() ==> state.unwrap().spec_bytes() == (
        if !completed { "in_progress".spec_bytes() }
        else if conclusion@ == "success".spec_bytes() { "success".spec_bytes() }
        else if conclusion@ == "failure".spec_bytes() { "failure".spec_bytes() }
        else if conclusion@ == "cancelled".spec_bytes() || conclusion@ == "skipped".spec_bytes() {
            "inactive".spec_bytes()
        } else { "error".spec_bytes() }
    ),
))]
fn outcome(completed: bool, conclusion: &[u8]) -> Option<&'static str> {
    if !completed {
        Some("in_progress")
    } else if conclusion.is_empty() {
        None
    } else if equal_bytes(conclusion, "success".as_bytes()) {
        Some("success")
    } else if equal_bytes(conclusion, "failure".as_bytes()) {
        Some("failure")
    } else if equal_bytes(conclusion, "cancelled".as_bytes())
        || equal_bytes(conclusion, "skipped".as_bytes())
    {
        Some("inactive")
    } else {
        Some("error")
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (allowed && observed.is_some() && observed.unwrap()@ == expected@),
))]
fn confirmed(allowed: bool, expected: &[u8], observed: Option<&[u8]>) -> bool {
    match observed {
        Some(sha) => allowed && equal_bytes(sha, expected),
        None => false,
    }
}

// A newer native deployment can mark an older attempt inactive before it finishes.
#[cfg_attr(verus_keep_ghost, verus_spec(write => ensures
    write <==> ((prior@ != state@ || (state@ == "in_progress".spec_bytes()
        && sampled && (!same_description || !same_url)))
        && ((prior@ != "success".spec_bytes() && prior@ != "failure".spec_bytes()
            && prior@ != "error".spec_bytes() && prior@ != "inactive".spec_bytes())
            || (prior@ == "inactive".spec_bytes() && completed))),
))]
fn status_change(
    prior: &[u8],
    state: &[u8],
    completed: bool,
    sampled: bool,
    same_description: bool,
    same_url: bool,
) -> bool {
    let changed = !equal_bytes(prior, state)
        || (sampled
            && equal_bytes(state, "in_progress".as_bytes())
            && (!same_description || !same_url));
    let inactive = equal_bytes(prior, "inactive".as_bytes());
    let terminal = inactive
        || equal_bytes(prior, "success".as_bytes())
        || equal_bytes(prior, "failure".as_bytes())
        || equal_bytes(prior, "error".as_bytes());
    changed && (!terminal || (inactive && completed))
}

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::super::{progress, Api, ApiFailure, Result, REPO};
    use super::Inspection;
    use serde_json::{json, Value};

    const NAME: &str = "Report Release Publish";
    const WORKFLOW: &str = ".github/workflows/report-release-publish.yml";
    const ENVIRONMENT: &str = "report-release";
    const TASK: &str = "lean-report-publish";

    pub(crate) fn authorized(row: &Value, run: u64, attempt: u64) -> bool {
        let (Some(id), Some(current)) = (row["id"].as_u64(), row["run_attempt"].as_u64()) else {
            return false;
        };
        let event = &row["event"];
        super::publisher(
            run,
            attempt,
            super::Publisher {
                run: id,
                attempt: current,
                name: row["name"] == NAME,
                workflow: row["path"] == WORKFLOW,
                dev: row["head_branch"] == "dev",
                repository: row["repository"]["full_name"] == REPO,
                head_repository: row["head_repository"]["full_name"] == REPO,
                scheduled: event == "schedule",
                workflow_run: event == "workflow_run",
                manual: event == "workflow_dispatch",
                actor: row["actor"]["login"] == "loning",
                triggering_actor: row["triggering_actor"]["login"] == "loning",
            },
        )
    }

    pub(crate) fn attempt_jobs(api: &mut dyn Api, run: u64, attempt: u64) -> Result<Vec<Value>> {
        let path = format!("actions/runs/{run}");
        let jobs = format!("{path}/attempts/{attempt}/jobs?per_page=100");
        let mut pages = match api.api(&jobs, None, true) {
            Ok(pages) => pages,
            Err(error) => {
                let Some(failure) = error.downcast_ref::<ApiFailure>() else {
                    return Err(error);
                };
                let message = failure.stderr.trim_end_matches(|c: char| {
                    c.is_whitespace() || matches!(c, '\u{1c}'..='\u{1f}')
                });
                if !super::gateway(message.as_bytes()) {
                    return Err(error);
                }
                api.api(&format!("{path}/jobs?filter=all&per_page=20"), None, true)?
            }
        };
        let mut selected = Vec::new();
        for page in pages.as_array_mut().ok_or("invalid publisher job pages")? {
            let jobs = page
                .get_mut("jobs")
                .and_then(Value::as_array_mut)
                .ok_or("missing publisher jobs")?;
            for job in jobs {
                let id = job.get("run_id").ok_or("missing job run")?.as_u64();
                let current = job.get("run_attempt");
                if id == Some(run) && current.is_none() {
                    return Err("missing job attempt".into());
                }
                if let (Some(observed), Some(number)) = (id, current.and_then(Value::as_u64)) {
                    if crate::archives::same_session(run, attempt, observed, number) {
                        selected.push(job.take());
                    }
                }
            }
        }
        Ok(selected)
    }

    // Preserve the truth test on runner_id independently of the job name.
    fn has_runner(value: &Value) -> bool {
        match value {
            Value::Null => false,
            Value::Bool(b) => *b,
            Value::Number(n) => n.as_f64().is_some_and(|v| v != 0.0),
            Value::String(s) => !s.is_empty(),
            Value::Array(items) => !items.is_empty(),
            Value::Object(fields) => !fields.is_empty(),
        }
    }

    fn activation(
        api: &mut dyn Api,
        run: u64,
        attempt: u64,
        path: &str,
        initial: &Value,
    ) -> Result<bool> {
        let mut refreshed;
        let mut row = initial;
        loop {
            let inspect = super::inspection(
                authorized(row, run, attempt),
                row["conclusion"] == "skipped",
                row.get("status").is_some(),
                row["status"] == "completed",
                row["status"] == "in_progress",
            );
            let poll = match inspect {
                Inspection::Ignore => return Ok(false),
                Inspection::MissingStatus => return Err("missing publisher status".into()),
                Inspection::Once => false,
                Inspection::Poll => true,
            };
            for job in attempt_jobs(api, run, attempt)? {
                let child = job["name"].as_str().map(|name| {
                    let name = name.strip_prefix("writer / ").unwrap_or(name);
                    name.starts_with("backlog / ") || name.starts_with("current / ")
                });
                let active = job
                    .get("status")
                    .map(|s| s == "queued" || s == "in_progress");
                let runner = has_runner(&job["runner_id"]);
                if super::scheduled(job["conclusion"] == "skipped", child, active, runner)
                    .ok_or("incomplete publisher job")?
                {
                    return Ok(true);
                }
            }
            if !poll {
                return Ok(false);
            }
            api.sleep(5);
            refreshed = api.api(path, None, false)?;
            row = &refreshed;
        }
    }

    fn existing<'a>(pages: &'a Value, payload: &Value) -> Result<Option<&'a Value>> {
        let mut found = None;
        for page in pages.as_array().ok_or("invalid deployment pages")? {
            for row in page.as_array().ok_or("invalid deployment page")? {
                let observed = row.get("payload").ok_or("missing deployment payload")?;
                if super::candidate(found.is_some(), observed == payload)
                    .ok_or("multiple deployments for publisher attempt")?
                {
                    found = Some(row);
                }
            }
        }
        Ok(found)
    }

    pub(crate) fn reconcile_once(
        api: &mut dyn Api,
        run: u64,
        attempt: u64,
        sample: bool,
    ) -> Result<Option<u64>> {
        let branch = api.api("branches/dev", None, false)?;
        if !super::protected_dev(
            branch["name"] == "dev",
            branch["protected"].as_bool() == Some(true),
        ) {
            return Err("report deployments require protected dev".into());
        }
        let path = format!("actions/runs/{run}/attempts/{attempt}");
        let initial = api.api(&path, None, false)?;
        if !authorized(&initial, run, attempt) {
            return Ok(None);
        }
        let sha = initial["head_sha"]
            .as_str()
            .filter(|s| super::revision(s.as_bytes()))
            .ok_or("invalid activation revision")?;
        let payload = json!({"workflow_run_id": run, "run_attempt": attempt});
        let listing =
            format!("deployments?environment={ENVIRONMENT}&task={TASK}&sha={sha}&per_page=100");
        let pages = api.api(&listing, None, true)?;
        let created;
        let deployment = match existing(&pages, &payload)? {
            Some(row) => row,
            None => {
                if !activation(api, run, attempt, &path, &initial)? {
                    return Ok(None);
                }
                let body = json!({
                    "ref": sha, "task": TASK, "environment": ENVIRONMENT, "description": NAME,
                    "auto_merge": false, "required_contexts": [], "payload": payload,
                    "production_environment": false, "transient_environment": true,
                });
                created = api.api("deployments", Some(body), false)?;
                &created
            }
        };
        let id = super::deployment_id(
            deployment["sha"] == sha,
            deployment["task"] == TASK,
            deployment["environment"] == ENVIRONMENT,
            deployment["payload"] == payload,
            deployment["id"].as_u64(),
        )
        .ok_or("unexpected report deployment identity")?;

        let statuses = format!("deployments/{id}/statuses");
        let latest = api.api(&format!("{statuses}?per_page=1"), None, false)?;
        let running = initial.get("status").map(|s| s == "in_progress");
        let snapshot = if super::sample_progress(sample, running)
            .ok_or("missing publisher status")?
        {
            match progress::snapshot(api, run, attempt) {
                Ok(snapshot) => snapshot,
                Err(error) => {
                    eprintln!("Report progress snapshot unavailable for run {run}, attempt {attempt}: {error}");
                    None
                }
            }
        } else {
            None
        };

        // The attempt can finish while registration or sampling is in flight.
        let row = api.api(&path, None, false)?;
        if !super::confirmed(
            authorized(&row, run, attempt),
            sha.as_bytes(),
            row["head_sha"].as_str().map(str::as_bytes),
        ) {
            return Err("publisher attempt changed identity".into());
        }
        let completed = row.get("status").ok_or("missing publisher status")? == "completed";
        let conclusion = row["conclusion"].as_str().unwrap_or_default();
        let state = super::outcome(completed, conclusion.as_bytes())
            .ok_or("completed publisher has no conclusion")?;
        let latest = latest
            .as_array()
            .ok_or("invalid deployment statuses")?
            .first();
        let prior = match latest {
            Some(status) => status
                .get("state")
                .ok_or("missing deployment state")?
                .as_str()
                .unwrap_or_default(),
            None => "",
        };
        let url = format!("https://github.com/{REPO}/{path}");
        let sampled = snapshot.is_some();
        let (description, environment_url) = if completed {
            (format!("{NAME} finished ({conclusion})"), &url)
        } else if let Some((detail, link)) = &snapshot {
            let summary = match super::shorten(detail.chars().count()) {
                Some(n) => detail.chars().take(n).chain(['…']).collect(),
                None => detail.clone(),
            };
            (summary, link)
        } else {
            (format!("{NAME} in progress"), &url)
        };
        if super::status_change(
            prior.as_bytes(),
            state.as_bytes(),
            completed,
            sampled,
            latest.is_some_and(|s| s["description"] == description.as_str()),
            latest.is_some_and(|s| s["environment_url"] == environment_url.as_str()),
        ) {
            let body = json!({
                "state": state, "description": description, "log_url": url,
                "environment_url": environment_url, "auto_inactive": false,
            });
            api.api(&statuses, Some(body), false)?;
        }
        Ok(Some(id))
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use runtime::{attempt_jobs, authorized, reconcile_once};
