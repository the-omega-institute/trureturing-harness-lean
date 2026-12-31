//! Exercise both dispatch commands from the published single executable.
#![cfg(not(verus_keep_ghost))]

use super::cases::{invoke, NAME};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    env, fs,
    io::{self, Write},
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    process::{self, Command},
};

pub(super) const MOCK: &str = "REPORT_DISPATCH_TEST_FIXTURE";

const REPO: &str = "the-omega-institute/trureturing";
const HEAD: &str = "cccccccccccccccccccccccccccccccccccccccc";
const SOURCE: &str = "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee";
const WORKFLOW_SHA: &str = "ffffffffffffffffffffffffffffffffffffffff";
const PUBLISHER: &str = ".github/workflows/report-release-publish.yml";
const PLAIN: &str = "report-work-backlog-2-3";
const PARENT: &str = "actions/runs/700";
const ARTIFACT: &str = "actions/artifacts/9";
const JOBS: &str = "actions/runs/700/attempts/2/jobs?per_page=100";
const CREATED: &str = "2026-11-29T22:00:10.123456Z";
const PREVIOUS: &str = "prior_output=keep me\n";
const OUTPUT: &str = "workflow outputs";

#[derive(Serialize, Deserialize)]
struct Reply {
    code: i32,
    stdout: String,
    stderr: String,
}

fn included(body: &Value) -> Reply {
    Reply {
        code: 0,
        stdout: format!("HTTP/2.0 200 OK\r\nContent-Type: application/json\r\n\r\n{body}"),
        stderr: String::new(),
    }
}

fn slurped(body: &Value) -> Reply {
    Reply {
        code: 0,
        stdout: body.to_string(),
        stderr: String::new(),
    }
}

pub(super) fn gh(args: &[String]) {
    let dir = PathBuf::from(env::var_os(MOCK).unwrap());
    let index = fs::read_to_string(dir.join("calls"))
        .unwrap()
        .lines()
        .count();
    // Record even unexpected reads and check for writes before admission.
    let output = fs::read_to_string(dir.join(OUTPUT)).ok();
    let call = json!([args, env::var("GH_TOKEN").ok(), output]);
    let mut calls = fs::OpenOptions::new()
        .append(true)
        .open(dir.join("calls"))
        .unwrap();
    writeln!(calls, "{call}").unwrap();

    let data = fs::read(dir.join("replies.json")).unwrap();
    let replies: Vec<Reply> = serde_json::from_slice(&data).unwrap();
    let reply = &replies[index];
    io::stdout().write_all(reply.stdout.as_bytes()).unwrap();
    io::stdout().flush().unwrap();
    io::stderr().write_all(reply.stderr.as_bytes()).unwrap();
    process::exit(reply.code);
}

fn verify(
    program: &Path,
    dir: &Path,
    overrides: &[(&str, &str)],
    exchanges: &[(&str, Reply)],
    sha: Option<&str>,
) {
    if !dir.exists() {
        fs::create_dir(dir).unwrap();
        fs::write(dir.join(OUTPUT), PREVIOUS).unwrap();
    }
    let before = fs::read_to_string(dir.join(OUTPUT)).unwrap();
    fs::write(dir.join("calls"), []).unwrap();
    let replies: Vec<_> = exchanges.iter().map(|(_, reply)| reply).collect();
    fs::write(
        dir.join("replies.json"),
        serde_json::to_vec(&replies).unwrap(),
    )
    .unwrap();

    let out = Command::new(program)
        .arg("report-verify-worker")
        .current_dir(dir)
        .env_clear()
        .env("PATH", dir.parent().unwrap())
        .env(MOCK, dir)
        .env("GH_TOKEN", "mock")
        .env("GITHUB_REPOSITORY", REPO)
        .env("GITHUB_REF", "refs/heads/dev")
        .env("GITHUB_REF_PROTECTED", "true")
        .env("GITHUB_EVENT_NAME", "workflow_dispatch")
        .env("GITHUB_ACTOR", "github-actions[bot]")
        .env("GITHUB_TRIGGERING_ACTOR", "github-actions[bot]")
        .env(
            "GITHUB_WORKFLOW_REF",
            format!("{REPO}/{PUBLISHER}@refs/heads/dev"),
        )
        .env("OWNER_RUN", "700")
        .env("OWNER_ATTEMPT", "2")
        .env("PHASE", "backlog")
        .env("BATCH", "3")
        .env("LANE", "1")
        .env("ARTIFACT", "9")
        .env("GITHUB_OUTPUT", dir.join(OUTPUT))
        .envs(overrides.iter().copied())
        .output()
        .unwrap();

    let expected_calls: Vec<_> = exchanges
        .iter()
        .map(|(endpoint, _)| {
            let url = format!("repos/{REPO}/{endpoint}");
            let mut args = vec!["api", "--allow-escape-sequences"];
            if *endpoint == JOBS {
                args.extend(["--paginate", "--slurp"]);
            } else {
                args.push("--include");
            }
            args.push(&url);
            json!([args, "mock", before])
        })
        .collect();
    let calls: Vec<Value> = fs::read_to_string(dir.join("calls"))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(calls, expected_calls, "{dir:?}");
    assert!(out.stdout.is_empty(), "{dir:?}");
    assert!(out.status.code().is_some(), "{dir:?}: {out:?}");
    assert_eq!(out.status.success(), sha.is_some(), "{dir:?}: {out:?}");
    if let Some((endpoint, _)) = exchanges.last().filter(|(_, reply)| reply.code != 0) {
        let message = String::from_utf8(out.stderr).unwrap();
        let path = endpoint.split('?').next().unwrap();
        assert!(
            message.contains(&format!("GET {path} (attempt 1 of 4)")),
            "{message}"
        );
        assert!(message.contains("HTTP 403"), "{message}");
        assert!(!message.contains("Resource not accessible") && !message.contains("per_page="));
    }
    let mut expected = before;
    if let Some(sha) = sha {
        expected.push_str(&format!("workflow_sha={sha}\n"));
    }
    assert_eq!(
        fs::read(dir.join(OUTPUT)).unwrap(),
        expected.as_bytes(),
        "{dir:?}"
    );
}

fn annotated() -> String {
    format!("{PLAIN}-source-{SOURCE}-ready-13-cached-8-modules-11-shards-3")
}

fn assignment_names(install: &Path) {
    const COMMAND: &str = "report-assignment-name";
    for (request, name) in [
        (json!(["backlog", 2, 3, null, null]), PLAIN.to_owned()),
        (
            json!(["current", 10, 27, SOURCE, null]),
            "report-work-current-10-27".to_owned(),
        ),
        (
            json!(["backlog", 2, 3, SOURCE, [13, 8, 11, 3]]),
            annotated(),
        ),
    ] {
        let out = invoke(install, COMMAND, request.to_string().as_bytes());
        assert!(
            out.status.success() && out.stderr.is_empty(),
            "{request}: {out:?}"
        );
        assert_eq!(out.stdout, format!("{name}\n").as_bytes());
    }
    for request in [
        r#"["unknown",2,3,null,null]"#,
        r#"["backlog","2",3,null,null]"#,
        r#"["backlog",2,0,null,null]"#,
        r#"["backlog",2,3,null,[13,8,11,3]]"#,
        r#"["backlog",2,3,"eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee",[13,8,11]]"#,
        r#"["backlog",2,3,null,null] []"#,
    ] {
        let out = invoke(install, COMMAND, request.as_bytes());
        assert!(out.status.code().is_some_and(|code| code != 0), "{request}");
        assert!(out.stdout.is_empty(), "{request}");
    }
}

fn workflow(sha: &str) -> Value {
    json!({
        "path": format!("{REPO}/.github/workflows/ci-lean-report-source.yml@{sha}"),
        "ref": "refs/heads/dev",
        "sha": sha,
    })
}

fn parent() -> Value {
    json!({
        "path": PUBLISHER, "status": "in_progress", "id": 700, "run_attempt": 2,
        "repository": {"full_name": REPO}, "head_repository": {"full_name": REPO},
        "head_branch": "dev", "head_sha": HEAD, "event": "workflow_run",
        "referenced_workflows": [workflow(WORKFLOW_SHA), workflow(WORKFLOW_SHA)],
    })
}

fn artifact(name: &str) -> Value {
    json!({
        "id": 9, "name": name, "expired": false, "digest": format!("sha256:{}", "a".repeat(64)),
        "workflow_run": {"id": 700, "head_sha": HEAD}, "created_at": CREATED,
    })
}

fn job(name: &str, attempt: u64, started: &str) -> Value {
    json!({
        "name": name, "run_id": 700, "run_attempt": attempt,
        "status": "in_progress", "started_at": started,
    })
}

fn pages(last_on_first_page: Value, second_page: Value) -> Value {
    let mut first: Vec<_> = (1..100)
        .map(|n| job(&format!("writer / backlog / progress ({n})"), 2, CREATED))
        .collect();
    first.push(last_on_first_page);
    let mut second = [second_page];
    for (i, job) in first.iter_mut().chain(&mut second).enumerate() {
        job["id"] = json!(1000 + i);
    }
    json!([
        {"total_count": 101, "jobs": first},
        {"total_count": 101, "jobs": second},
    ])
}

pub(super) fn check(root: &Path, install: &Path) {
    assignment_names(install);
    let program = install.join(NAME);
    let dir = root.join("dispatch");
    fs::create_dir(&dir).unwrap();
    symlink(env::current_exe().unwrap(), dir.join("gh")).unwrap();
    let check = |case, overrides: &[(&str, &str)], exchanges: &[(&str, Reply)], sha| {
        verify(&program, &dir.join(case), overrides, exchanges, sha);
    };

    let parent = parent();
    let plain = artifact(PLAIN);
    let stats = artifact(&annotated());
    let direct = job("backlog / coordinate", 2, CREATED);
    let wrapped = job(
        "writer / backlog / coordinate",
        2,
        "2026-11-29T23:00:10.123456+01:00",
    );
    let stale = job("backlog / coordinate", 1, CREATED);
    let single_page = json!([{"total_count": 1, "jobs": [direct]}]);
    // The only eligible coordinator is on the second page.
    let multi_page = pages(stale.clone(), wrapped.clone());
    let assignment_reads = |parent: &Value, artifact: &Value| {
        [(PARENT, included(parent)), (ARTIFACT, included(artifact))]
    };
    let reads = |parent: &Value, artifact: &Value, jobs: &Value| {
        let [parent, assignment] = assignment_reads(parent, artifact);
        [parent, assignment, (JOBS, slurped(jobs))]
    };
    let current = artifact(&annotated().replacen("backlog", "current", 1));
    let coordinator = job("writer / current / coordinate", 2, CREATED);
    let current_jobs = json!([{"total_count": 1, "jobs": [coordinator]}]);
    check(
        "current",
        &[("SOURCE", SOURCE), ("PHASE", "current"), ("LANE", "63")],
        &reads(&parent, &current, &current_jobs),
        Some(WORKFLOW_SHA),
    );
    check(
        "plain with source",
        &[("SOURCE", SOURCE)],
        &reads(&parent, &plain, &single_page),
        Some(WORKFLOW_SHA),
    );
    check(
        "plain",
        &[],
        &reads(&parent, &plain, &single_page),
        Some(WORKFLOW_SHA),
    );
    check(
        "stats",
        &[("SOURCE", SOURCE)],
        &reads(&parent, &stats, &multi_page),
        Some(WORKFLOW_SHA),
    );

    for (case, key, value) in [
        ("wrong actor", "GITHUB_ACTOR", "someone-else"),
        (
            "wrong triggering actor",
            "GITHUB_TRIGGERING_ACTOR",
            "someone-else",
        ),
        ("unprotected ref", "GITHUB_REF_PROTECTED", "false"),
        ("out of range lane", "LANE", "64"),
    ] {
        check(case, &[(key, value)], &[], None);
    }

    let mut manual = parent.clone();
    manual["event"] = json!("workflow_dispatch");
    manual["actor"] = json!({"login": "loning"});
    manual["triggering_actor"] = json!({"login": "loning"});
    check(
        "manual owner",
        &[],
        &reads(&manual, &plain, &single_page),
        Some(WORKFLOW_SHA),
    );
    manual["triggering_actor"]["login"] = json!("someone-else");
    check(
        "wrong manual trigger",
        &[],
        &[(PARENT, included(&manual))],
        None,
    );
    for (case, field, value) in [
        ("stale attempt", "run_attempt", json!(3)),
        ("completed parent", "status", json!("completed")),
    ] {
        let mut rejected = parent.clone();
        rejected[field] = value;
        check(case, &[], &[(PARENT, included(&rejected))], None);
    }

    check(
        "wrong source",
        &[("SOURCE", HEAD)],
        &assignment_reads(&parent, &stats),
        None,
    );
    check(
        "missing source",
        &[],
        &assignment_reads(&parent, &stats),
        None,
    );
    for (case, field, value) in [
        ("stale name", "name", json!("report-work-backlog-1-3")),
        ("wrong phase", "name", json!("report-work-current-2-3")),
        ("expired assignment", "expired", json!(true)),
        (
            "wrong owner",
            "workflow_run",
            json!({"id": 701, "head_sha": HEAD}),
        ),
        (
            "wrong head",
            "workflow_run",
            json!({"id": 700, "head_sha": SOURCE}),
        ),
        ("invalid digest", "digest", json!("sha256:abcd")),
    ] {
        let mut rejected = plain.clone();
        rejected[field] = value;
        check(case, &[], &assignment_reads(&parent, &rejected), None);
    }

    let mut completed = wrapped.clone();
    completed["status"] = json!("completed");
    for (case, jobs) in [
        ("duplicate coordinator", pages(direct.clone(), wrapped)),
        (
            "late coordinator",
            pages(
                stale.clone(),
                job("backlog / coordinate", 2, "2026-11-29T22:00:10.123457Z"),
            ),
        ),
        ("completed coordinator", pages(stale.clone(), completed)),
        (
            "wrong coordinator name",
            pages(stale, job("other / backlog / coordinate", 2, CREATED)),
        ),
    ] {
        check(case, &[], &reads(&parent, &plain, &jobs), None);
    }
    let mut ambiguous = parent.clone();
    ambiguous["referenced_workflows"] = json!([workflow(WORKFLOW_SHA), workflow(HEAD)]);
    check(
        "ambiguous helper revision",
        &[],
        &reads(&ambiguous, &plain, &single_page),
        None,
    );

    let forbidden = Reply {
        code: 1,
        stdout: "HTTP/2.0 403 Forbidden\r\nX-RateLimit-Remaining: 42\r\n\r\n{}\n".into(),
        stderr: "gh: Resource not accessible by integration (HTTP 403)\n".into(),
    };
    check(
        "recovery",
        &[],
        &[(PARENT, included(&parent)), (ARTIFACT, forbidden)],
        None,
    );
    let limited = Reply {
        code: 1,
        stdout: "HTTP/2.0 403 Forbidden\r\nRetry-After: 1\r\n\r\n{}\n".into(),
        stderr: "gh: You have exceeded a secondary rate limit (HTTP 403)\n".into(),
    };
    check(
        "recovery",
        &[],
        &[
            (PARENT, included(&parent)),
            (ARTIFACT, limited),
            (ARTIFACT, included(&plain)),
            (JOBS, slurped(&multi_page)),
        ],
        Some(WORKFLOW_SHA),
    );
    // A failed slurped read cannot authorize even with a valid-looking body.
    let mut failed_jobs = reads(&parent, &plain, &multi_page);
    failed_jobs[2].1.code = 1;
    failed_jobs[2].1.stderr = "gh: Resource not accessible by integration (HTTP 403)\n".into();
    check("recovery", &[], &failed_jobs, None);
}
