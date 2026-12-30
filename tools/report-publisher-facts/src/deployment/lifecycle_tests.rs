#![cfg(not(verus_keep_ghost))]
//! Exercise the publisher lifecycle against ordered, in-memory GitHub replies.
use super::lifecycle::{attempt_jobs, authorized, reconcile_once};
use super::runtime::{retry, Api, ApiFailure, Result};
use serde_json::{json, Value};
use std::collections::VecDeque;
use std::io::Read;

const SHA: &str = "0123456789abcdef0123456789abcdef01234567";
const RUN: u64 = 123;
const ATTEMPT: u64 = 2;
const BRANCH: &str = "branches/dev";
const ROW: &str = "actions/runs/123/attempts/2";
const JOBS: &str = "actions/runs/123/attempts/2/jobs?per_page=100";
const HISTORY: &str = "actions/runs/123/jobs?filter=all&per_page=20";
const PINS: &str = "actions/runs/123/artifacts?name=report-pin-current-123&per_page=100";
const LIST: &str = concat!(
    "deployments?environment=report-release&task=lean-report-publish",
    "&sha=0123456789abcdef0123456789abcdef01234567&per_page=100"
);
const ACTIVE: &str =
    "actions/workflows/report-release-publish.yml/runs?branch=dev&status=in_progress&per_page=100";
const LATEST: &str = "deployments/7/statuses?per_page=1";
const STATUSES: &str = "deployments/7/statuses";
const URL: &str = "https://github.com/the-omega-institute/trureturing/actions/runs/123/attempts/2";

#[derive(Debug)]
enum Step {
    Request(&'static str, Option<Value>, bool, Result<Value>),
    Download(&'static str, bool, Vec<u8>),
    Quota(Result<Value>),
    Sleep(u64),
}

use Step::{Download, Quota, Request, Sleep};

struct Script(VecDeque<Step>);

impl Script {
    fn new<const N: usize>(steps: [Step; N]) -> Self {
        Self(steps.into())
    }

    fn then(mut self, steps: impl IntoIterator<Item = Step>) -> Self {
        self.0.extend(steps);
        self
    }

    fn done(&self) {
        assert!(self.0.is_empty(), "unconsumed requests: {:?}", self.0);
    }

    fn reconcile(mut self, sample: bool) -> Result<Option<u64>> {
        let result = reconcile_once(&mut self, RUN, ATTEMPT, sample);
        self.done();
        result
    }
}

impl Api for Script {
    fn api(&mut self, path: &str, body: Option<Value>, pages: bool) -> Result<Value> {
        let Some(Request(expected, payload, paginated, reply)) = self.0.pop_front() else {
            panic!("unexpected request for {path}");
        };
        assert_eq!((path, body, pages), (expected, payload, paginated));
        reply
    }

    fn download(&mut self, path: &str, release_asset: bool) -> Result<Vec<u8>> {
        let Some(Download(expected, asset, bytes)) = self.0.pop_front() else {
            panic!("unexpected download for {path}");
        };
        assert_eq!((path, release_asset), (expected, asset));
        Ok(bytes)
    }

    fn prefix(&mut self, _: &str) -> Result<Box<dyn Read>> {
        panic!("unexpected cache read")
    }

    fn sleep(&mut self, seconds: u64) {
        let Some(Sleep(expected)) = self.0.pop_front() else {
            panic!("unexpected sleep of {seconds}s");
        };
        assert_eq!(seconds, expected);
    }

    fn quota(&mut self) -> Result<Value> {
        let Some(Quota(reply)) = self.0.pop_front() else {
            panic!("unexpected quota read");
        };
        reply
    }

    fn now(&self) -> Result<u64> {
        Ok(100)
    }
}

fn get(path: &'static str, reply: Value) -> Step {
    Request(path, None, false, Ok(reply))
}

fn pages(path: &'static str, reply: Value) -> Step {
    Request(path, None, true, Ok(reply))
}

fn rejected(path: &'static str, body: Option<Value>, pages: bool, stderr: &str) -> Step {
    let failure = ApiFailure {
        stderr: stderr.into(),
        operation: path.into(),
    };
    Request(path, body, pages, Err(Box::new(failure)))
}

fn publisher() -> Value {
    json!({
        "name": "Report Release Publish", "path": ".github/workflows/report-release-publish.yml",
        "id": 123, "run_attempt": 2, "head_branch": "dev", "head_sha": SHA,
        "repository": {"full_name": "the-omega-institute/trureturing"},
        "head_repository": {"full_name": "the-omega-institute/trureturing"},
        "event": "workflow_run", "status": "in_progress", "conclusion": null
    })
}

fn finished(conclusion: &str) -> Value {
    let mut row = publisher();
    row["status"] = json!("completed");
    row["conclusion"] = json!(conclusion);
    row
}

fn child() -> Value {
    json!({
        "run_id": 123, "run_attempt": 2, "name": "writer / current / coordinate",
        "status": "queued", "conclusion": null, "runner_id": null, "steps": []
    })
}

fn deployment() -> Value {
    json!({
        "id": 7, "sha": SHA, "task": "lean-report-publish", "environment": "report-release",
        "payload": {"workflow_run_id": 123, "run_attempt": 2}
    })
}

fn creation() -> Value {
    json!({
        "ref": SHA, "task": "lean-report-publish", "environment": "report-release",
        "description": "Report Release Publish", "auto_merge": false, "required_contexts": [],
        "payload": {"workflow_run_id": 123, "run_attempt": 2},
        "production_environment": false, "transient_environment": true
    })
}

fn status(state: &str, description: &str) -> Value {
    json!({
        "state": state, "description": description, "log_url": URL,
        "environment_url": URL, "auto_inactive": false
    })
}

fn running() -> Value {
    status("in_progress", "Report Release Publish in progress")
}

fn write(body: Value) -> Step {
    Request(STATUSES, Some(body), false, Ok(json!({"id": 99})))
}

fn opening(row: Value, history: Value) -> [Step; 3] {
    [
        get(BRANCH, json!({"name": "dev", "protected": true})),
        get(ROW, row),
        pages(LIST, history),
    ]
}

fn existing() -> [Step; 3] {
    opening(publisher(), json!([[deployment()]]))
}

#[test]
fn authorization_binds_both_repositories_and_both_manual_actors() {
    let mut row = publisher();
    assert!(authorized(&row, RUN, ATTEMPT));
    assert!(!authorized(&row, RUN + 1, ATTEMPT));
    assert!(!authorized(&row, RUN, ATTEMPT + 1));
    for (key, wrong) in [
        ("name", json!("Report worker")),
        ("path", json!(".github/workflows/cache-release-publish.yml")),
        ("head_branch", json!("feature")),
        ("repository", json!({"full_name": "fork/project"})),
        ("head_repository", json!({"full_name": "fork/project"})),
        ("event", json!("pull_request")),
    ] {
        let mut other = row.clone();
        other[key] = wrong;
        assert!(!authorized(&other, RUN, ATTEMPT), "{key}");
    }
    row["event"] = json!("schedule");
    assert!(authorized(&row, RUN, ATTEMPT));
    row["event"] = json!("workflow_dispatch");
    assert!(!authorized(&row, RUN, ATTEMPT));
    row["actor"] = json!({"login":"loning"});
    row["triggering_actor"] = json!({"login":"loning"});
    assert!(authorized(&row, RUN, ATTEMPT));
    for key in ["actor", "triggering_actor"] {
        let mut other = row.clone();
        other[key]["login"] = json!("someone-else");
        assert!(!authorized(&other, RUN, ATTEMPT));
    }
}

#[test]
fn direct_and_gateway_listings_keep_every_matching_job_in_page_order() -> Result<()> {
    let first = child();
    let mut second = child();
    second["runner_id"] = json!(19);
    let replies = json!([
        {"jobs": [{"run_id": 123, "run_attempt": 1}, first]},
        {"jobs": [{"run_id": 124, "run_attempt": 2}, second]}
    ]);
    let mut direct = Script::new([pages(JOBS, replies.clone())]);
    assert_eq!(
        attempt_jobs(&mut direct, RUN, ATTEMPT)?,
        [first.clone(), second.clone()]
    );
    direct.done();
    for code in [500, 502, 503, 504] {
        let mut api = Script::new([
            rejected(
                JOBS,
                None,
                true,
                &format!("gh: unavailable (HTTP {code}) \r\n"),
            ),
            pages(HISTORY, replies.clone()),
        ]);
        assert_eq!(
            attempt_jobs(&mut api, RUN, ATTEMPT)?,
            [first.clone(), second.clone()]
        );
        api.done();
    }
    Ok(())
}

#[test]
fn job_fallback_requires_a_final_gateway_marker_and_preserves_failures() {
    for stderr in [
        "(HTTP 403)",
        "(HTTP 429)",
        "(HTTP 501)",
        "HTTP 502",
        "(http 503)",
        "(HTTP 504) more",
    ] {
        let mut api = Script::new([rejected(JOBS, None, true, stderr)]);
        let error = attempt_jobs(&mut api, RUN, ATTEMPT).expect_err("job failure");
        assert_eq!(
            error
                .downcast_ref::<ApiFailure>()
                .map(|e| e.stderr.as_str()),
            Some(stderr)
        );
        api.done();
    }
    let mut api = Script::new([
        rejected(JOBS, None, true, "(HTTP 502)"),
        rejected(HISTORY, None, true, "(HTTP 503)"),
    ]);
    let error = attempt_jobs(&mut api, RUN, ATTEMPT).expect_err("history failure");
    assert_eq!(
        error
            .downcast_ref::<ApiFailure>()
            .map(|e| e.operation.as_str()),
        Some(HISTORY)
    );
    api.done();
    let mut api = Script::new([Request(
        JOBS,
        None,
        true,
        Err("local error (HTTP 502)".into()),
    )]);
    assert!(attempt_jobs(&mut api, RUN, ATTEMPT).is_err());
    api.done();
}

#[test]
fn incomplete_job_pages_cannot_authorize_creation_or_polling() {
    for reply in [
        json!([{"jobs":[child()]}, {}]),
        json!([{"jobs":[{"run_id":123}]}]),
        json!([{"jobs":[{"run_id":123, "run_attempt":2, "runner_id":7}]}]),
        json!([{"jobs":[{"run_id":123, "run_attempt":2, "name":"current / pin"}]}]),
    ] {
        let api = Script::new(opening(publisher(), json!([]))).then([pages(JOBS, reply)]);
        assert!(api.reconcile(false).is_err());
    }
}

#[test]
fn invalid_branch_attempt_and_revision_stop_before_deployment_lookup() -> Result<()> {
    for branch in [
        json!({"name": "dev", "protected": false}),
        json!({"name": "main", "protected": true}),
        json!({"name": "dev", "protected": 1}),
    ] {
        assert!(Script::new([get(BRANCH, branch)]).reconcile(false).is_err());
    }
    let initial = |row| {
        Script::new([
            get(BRANCH, json!({"name": "dev", "protected": true})),
            get(ROW, row),
        ])
    };
    let mut other = publisher();
    other["run_attempt"] = json!(3);
    assert_eq!(initial(other).reconcile(false)?, None);
    for sha in [
        "0".repeat(39),
        "a".repeat(41),
        SHA.to_uppercase(),
        "g".repeat(40),
    ] {
        let mut invalid = publisher();
        invalid["head_sha"] = json!(sha);
        assert!(initial(invalid).reconcile(false).is_err());
    }
    Ok(())
}

#[test]
fn pending_and_skipped_attempts_never_register_without_activation() -> Result<()> {
    let mut pending = publisher();
    pending["status"] = json!("waiting");
    for row in [pending, finished("skipped")] {
        assert_eq!(
            Script::new(opening(row, json!([[]]))).reconcile(false)?,
            None
        );
    }
    let mut skipped = child();
    skipped["conclusion"] = json!("skipped");
    skipped["runner_id"] = json!(12);
    let mut stopped = child();
    stopped["status"] = json!("completed");
    stopped["runner_id"] = json!(0);
    let mut unrelated = child();
    unrelated["name"] = json!("writer / writer / current / coordinate");
    let api = Script::new(opening(finished("cancelled"), json!([[]]))).then([pages(
        JOBS,
        json!([{"jobs": [skipped, stopped, unrelated]}]),
    )]);
    assert_eq!(api.reconcile(false)?, None);
    let mut replaced = publisher();
    replaced["head_branch"] = json!("feature");
    let api = Script::new(opening(publisher(), json!([]))).then([
        pages(JOBS, json!([{"jobs": []}])),
        Sleep(5),
        get(ROW, replaced),
    ]);
    assert_eq!(api.reconcile(false)?, None);
    Ok(())
}

#[test]
fn polling_finds_an_admitted_namesake_and_registers_the_exact_payload_once() -> Result<()> {
    let mut old = deployment();
    old["payload"]["run_attempt"] = json!(1);
    let mut extra = deployment();
    extra["payload"]["other"] = json!(true);
    let mut skipped = child();
    skipped["conclusion"] = json!("skipped");
    let mut api = Script::new(opening(publisher(), json!([[old], [extra]])))
        .then([
            pages(JOBS, json!([{"jobs": [skipped]}])),
            Sleep(5),
            get(ROW, publisher()),
            pages(JOBS, json!([{"jobs": [skipped, child()]}])),
            Request("deployments", Some(creation()), false, Ok(deployment())),
            get(LATEST, json!([])),
            get(ROW, publisher()),
            write(running()),
        ])
        .then(existing())
        .then([get(LATEST, json!([running()])), get(ROW, publisher())]);
    for _ in 0..2 {
        assert_eq!(reconcile_once(&mut api, RUN, ATTEMPT, false)?, Some(7));
    }
    api.done();

    for state in ["queued", "in_progress"] {
        let mut backlog = child();
        backlog["name"] = json!("backlog / pin");
        backlog["status"] = json!(state);
        let api = Script::new(opening(publisher(), json!([[]]))).then([
            pages(JOBS, json!([{"jobs": [backlog]}])),
            Request("deployments", Some(creation()), false, Ok(deployment())),
            get(LATEST, json!([])),
            get(ROW, finished("failure")),
            write(status(
                "failure",
                "Report Release Publish finished (failure)",
            )),
        ]);
        assert_eq!(api.reconcile(false)?, Some(7));
    }
    Ok(())
}

#[test]
fn completion_checks_jobs_once_and_accepts_independent_runner_evidence() -> Result<()> {
    let mut job = child();
    job["name"] = json!("setup");
    job["status"] = json!("completed");
    job["runner_id"] = json!(42);
    let api = Script::new(opening(finished("success"), json!([[]]))).then([
        rejected(JOBS, None, true, "gh: Server Error (HTTP 502)"),
        pages(
            HISTORY,
            json!([{"jobs": [{"run_id":123,"run_attempt":1}]}, {"jobs": [job]}]),
        ),
        Request("deployments", Some(creation()), false, Ok(deployment())),
        get(LATEST, json!([])),
        get(ROW, finished("success")),
        write(status(
            "success",
            "Report Release Publish finished (success)",
        )),
    ]);
    assert_eq!(api.reconcile(true)?, Some(7));
    Ok(())
}

#[test]
fn conflicting_matches_and_mismatched_deployment_receipts_block_status_writes() {
    let duplicate = json!([[deployment()], [deployment()]]);
    assert!(Script::new(opening(publisher(), duplicate))
        .reconcile(false)
        .is_err());
    assert!(Script::new(opening(publisher(), json!([[{}]])))
        .reconcile(false)
        .is_err());
    for (field, value) in [
        ("sha", json!("b".repeat(40))),
        ("task", json!("other")),
        ("environment", json!("other")),
        ("id", json!(true)),
        ("id", json!("7")),
        ("payload", json!({"workflow_run_id": 123, "run_attempt": 1})),
    ] {
        let mut wrong = deployment();
        wrong[field] = value;
        let api = Script::new(opening(publisher(), json!([[]]))).then([
            pages(JOBS, json!([{"jobs": [child()]}])),
            Request("deployments", Some(creation()), false, Ok(wrong.clone())),
        ]);
        assert!(api.reconcile(false).is_err(), "created {field}");
        if field != "payload" {
            let api = Script::new(opening(publisher(), json!([[wrong]])));
            assert!(api.reconcile(false).is_err(), "existing {field}");
        }
    }
}

#[test]
fn authoritative_reread_rejects_changed_identity_and_missing_conclusion() {
    for (key, value) in [
        ("head_sha", json!("b".repeat(40))),
        ("run_attempt", json!(1)),
        ("event", json!("pull_request")),
        ("conclusion", Value::Null),
        ("conclusion", json!("")),
    ] {
        let mut row = finished("success");
        row[key] = value;
        let api = Script::new(existing()).then([get(LATEST, json!([])), get(ROW, row)]);
        assert!(api.reconcile(false).is_err(), "{key}");
    }
}

#[test]
fn fresh_conclusions_own_the_terminal_status_and_attempt_url() -> Result<()> {
    for (conclusion, state) in [
        ("success", "success"),
        ("failure", "failure"),
        ("timed_out", "error"),
        ("cancelled", "inactive"),
        ("skipped", "inactive"),
    ] {
        let description = format!("Report Release Publish finished ({conclusion})");
        let api = Script::new(existing()).then([
            get(LATEST, json!([running()])),
            get(ROW, finished(conclusion)),
            write(status(state, &description)),
        ]);
        assert_eq!(api.reconcile(false)?, Some(7));
    }
    Ok(())
}

#[test]
fn terminal_status_never_regresses_and_only_completed_attempts_can_replace_inactive() -> Result<()>
{
    for prior in ["success", "failure", "error", "inactive"] {
        let api = Script::new(existing())
            .then([get(LATEST, json!([{"state":prior}])), get(ROW, publisher())]);
        assert_eq!(api.reconcile(false)?, Some(7));
    }
    for (prior, conclusion) in [
        ("success", "failure"),
        ("failure", "success"),
        ("error", "success"),
        ("inactive", "cancelled"),
    ] {
        let api = Script::new(existing()).then([
            get(LATEST, json!([{"state":prior}])),
            get(ROW, finished(conclusion)),
        ]);
        assert_eq!(api.reconcile(false)?, Some(7));
    }
    let api = Script::new(existing()).then([
        get(LATEST, json!([{"state":"inactive"}])),
        get(ROW, finished("success")),
        write(status(
            "success",
            "Report Release Publish finished (success)",
        )),
    ]);
    assert_eq!(api.reconcile(false)?, Some(7));
    Ok(())
}

fn sample_steps(prior: Value, current: Value) -> [Step; 4] {
    [
        get(LATEST, json!([prior])),
        pages(JOBS, json!([{"jobs": [child()]}])),
        get(PINS, json!({"artifacts": []})),
        get(ROW, current),
    ]
}

#[test]
fn progress_changes_are_written_once_and_an_inflight_completion_wins() -> Result<()> {
    let progress = status("in_progress", "current/coordinate");
    let mut stale_link = progress.clone();
    stale_link["environment_url"] = json!("https://github.com/example/releases/tag/old");
    let success = status("success", "Report Release Publish finished (success)");
    let mut api = Script::new(existing())
        .then(sample_steps(running(), publisher()))
        .then([write(progress.clone())])
        .then(existing())
        .then(sample_steps(progress.clone(), publisher()))
        .then(existing())
        .then(sample_steps(stale_link, publisher()))
        .then([write(progress.clone())])
        .then(existing())
        .then(sample_steps(progress, finished("success")))
        .then([write(success.clone())])
        .then(existing())
        .then(sample_steps(success, publisher()));
    for _ in 0..5 {
        assert_eq!(reconcile_once(&mut api, RUN, ATTEMPT, true)?, Some(7));
    }
    api.done();
    Ok(())
}

#[test]
fn release_progress_is_deduplicated_after_unicode_truncation() -> Result<()> {
    use sha2::{Digest, Sha256};
    use std::io::{Cursor, Write};
    use zip::{write::SimpleFileOptions, ZipWriter};

    const TAG: &str = "lean-modules-0123456789abcdef0123456789abcdef01234567-report";
    const REFS: &str =
        "git/matching-refs/tags/lean-modules-0123456789abcdef0123456789abcdef01234567-report";
    const RELEASE: &str =
        "releases/tags/lean-modules-0123456789abcdef0123456789abcdef01234567-report";
    let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
    zip.start_file(
        "selection.json",
        SimpleFileOptions::default().compression_method(zip::CompressionMethod::Stored),
    )?;
    zip.write_all(&serde_json::to_vec(&json!({"source": SHA}))?)?;
    let pin = zip.finish()?.into_inner();
    let layout = serde_json::to_vec(&json!({
        "schema":"report-progress-v1", "source":SHA,
        "groups":{"A":{"asset":"group.tar.gz","members":{"A":"key"}}}
    }))?;
    let digest = format!("sha256:{:x}", Sha256::digest(&layout));
    // The legacy summary includes created_at verbatim. Supply multibyte text at the cut.
    let sample = |prior: Value, label: String| {
        [
            get(LATEST, json!([prior])),
            pages(JOBS, json!([{"jobs":[child()]}])),
            get(
                PINS,
                json!({"artifacts": [{
                    "id": 11, "name": "report-pin-current-123", "expired": false,
                    "workflow_run": {"id": 123}
                }]}),
            ),
            Download("actions/artifacts/11/zip", false, pin.clone()),
            get(
                REFS,
                json!([{"ref":format!("refs/tags/{TAG}"),"object":{"type":"commit","sha":SHA}}]),
            ),
            get(
                RELEASE,
                json!({"draft":false,"tag_name":TAG,"assets":[
                    {"name":"report-progress-v1.json","state":"uploaded","id":12,"digest":digest},
                    {"name":"group.tar.gz","state":"uploaded","created_at":label,"size":12,
                     "digest":format!("sha256:{}", "f".repeat(64))}
                ]}),
            ),
            Download("releases/assets/12", true, layout.clone()),
            get(ROW, publisher()),
        ]
    };
    let prefix = "current/coordinate 0123456 | 1/1 early groups | 1/1 modules | last upload ";
    let expected = |suffix: String| {
        let mut body = status("in_progress", &format!("{prefix}{suffix}"));
        body["environment_url"] = json!(format!(
            "https://github.com/the-omega-institute/trureturing/releases/tag/{TAG}"
        ));
        body
    };
    let full = expected("é".repeat(66));
    let short = expected(format!("{}…", "é".repeat(65)));
    let mut api = Script::new(existing())
        .then(sample(running(), "é".repeat(66)))
        .then([write(full.clone())])
        .then(existing())
        .then(sample(full, "é".repeat(67)))
        .then([write(short.clone())])
        .then(existing())
        .then(sample(short, "é".repeat(80)));
    for _ in 0..3 {
        assert_eq!(reconcile_once(&mut api, RUN, ATTEMPT, true)?, Some(7));
    }
    api.done();
    Ok(())
}

#[test]
fn failed_or_empty_sample_does_not_erase_progress() -> Result<()> {
    for jobs in [
        rejected(JOBS, None, true, "gh: Forbidden (HTTP 403)"),
        pages(JOBS, json!([{"jobs": []}])),
    ] {
        let api = Script::new(existing()).then([
            get(LATEST, json!([status("in_progress", "current/pin")])),
            jobs,
            get(ROW, publisher()),
        ]);
        assert_eq!(api.reconcile(true)?, Some(7));
    }
    Ok(())
}

#[test]
fn limited_status_write_resamples_the_attempt_instead_of_replaying_the_post() -> Result<()> {
    let mut api = Script::new(existing())
        .then(sample_steps(running(), publisher()))
        .then([
            rejected(
                STATUSES,
                Some(status("in_progress", "current/coordinate")),
                false,
                "gh: API rate limit exceeded for installation. (HTTP 403)\n",
            ),
            Quota(Ok(json!({"remaining": 0, "reset": " 150 "}))),
            Sleep(51),
        ])
        .then(opening(finished("success"), json!([[deployment()]])))
        .then([
            get(LATEST, json!([running()])),
            get(ROW, finished("success")),
            write(status(
                "success",
                "Report Release Publish finished (success)",
            )),
        ]);
    let result = retry(&mut api, false, |client| {
        reconcile_once(client, RUN, ATTEMPT, true)
    })?;
    assert_eq!(result, Some(7));
    api.done();
    Ok(())
}

#[test]
fn limited_creation_discovers_the_existing_deployment_after_quota_read_failure() -> Result<()> {
    let mut api = Script::new(opening(publisher(), json!([[]])))
        .then([
            pages(JOBS, json!([{"jobs": [child()]}])),
            rejected(
                "deployments",
                Some(creation()),
                false,
                "Too many requests (HTTP 429)",
            ),
            Quota(Err("quota unavailable".into())),
            Sleep(60),
        ])
        .then(existing())
        .then([get(LATEST, json!([running()])), get(ROW, publisher())]);
    assert_eq!(
        retry(&mut api, false, |client| reconcile_once(
            client, RUN, ATTEMPT, false
        ))?,
        Some(7)
    );
    api.done();
    Ok(())
}

#[test]
fn only_reads_retry_transient_errors_and_quota_does_not_consume_their_budget() -> Result<()> {
    let rows = json!([{"workflow_runs":[publisher()]}]);
    let mut recovered = Script::new([
        rejected(ACTIVE, None, true, "gh: Bad Gateway (HTTP 502)\n"),
        Sleep(5),
        pages(ACTIVE, rows.clone()),
    ]);
    assert_eq!(
        retry(&mut recovered, true, |api| api.api(ACTIVE, None, true))?,
        rows
    );
    recovered.done();

    let unavailable = || rejected(ACTIVE, None, true, "HTTP 618:");
    let mut api = Script::new([
        unavailable(),
        Sleep(5),
        rejected(ACTIVE, None, true, "HTTP 429"),
        Quota(Ok(json!({"remaining": 1}))),
        Sleep(60),
        unavailable(),
        Sleep(10),
        rejected(ACTIVE, None, true, "secondary rate limit"),
        Quota(Ok(Value::Null)),
        Sleep(120),
        unavailable(),
        Sleep(20),
        unavailable(),
        Sleep(40),
        unavailable(),
        Sleep(80),
        unavailable(),
    ]);
    let error =
        retry(&mut api, true, |client| client.api(ACTIVE, None, true)).expect_err("read limit");
    assert_eq!(
        error
            .downcast_ref::<ApiFailure>()
            .map(|e| e.stderr.as_str()),
        Some("HTTP 618:")
    );
    api.done();
    Ok(())
}

#[test]
fn ambiguous_creation_and_status_failures_propagate_without_another_request() {
    let mut create = Script::new(opening(publisher(), json!([[]]))).then([
        pages(JOBS, json!([{"jobs": [child()]}])),
        rejected(
            "deployments",
            Some(creation()),
            false,
            "GitHub connection interrupted",
        ),
    ]);
    let error = retry(&mut create, false, |api| {
        reconcile_once(api, RUN, ATTEMPT, false)
    })
    .expect_err("unconfirmed creation");
    assert_eq!(
        error
            .downcast_ref::<ApiFailure>()
            .map(|e| e.operation.as_str()),
        Some("deployments")
    );
    create.done();

    for stderr in [
        "gh: upstream API rate limit exceeded (HTTP 502)",
        "gh: Forbidden (HTTP 403)",
        "gh: HTTP 429",
        "(HTTP 429) trailing text",
        "GitHub connection interrupted",
    ] {
        let mut api = Script::new(existing()).then([
            get(LATEST, json!([])),
            get(ROW, publisher()),
            rejected(STATUSES, Some(running()), false, stderr),
        ]);
        let error = retry(&mut api, false, |client| {
            reconcile_once(client, RUN, ATTEMPT, false)
        })
        .expect_err("unconfirmed status");
        assert_eq!(
            error
                .downcast_ref::<ApiFailure>()
                .map(|e| e.stderr.as_str()),
            Some(stderr)
        );
        api.done();
    }
}
