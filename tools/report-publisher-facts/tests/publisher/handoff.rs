//! Exercise batch dispatch through the installed publisher with isolated tool doubles.
#![cfg(not(verus_keep_ghost))]

use super::cases::NAME;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    env, fs,
    io::{self, Read, Seek, Write},
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    process::{self, Command, Output},
};
use time::{format_description::well_known::Rfc3339, OffsetDateTime};

pub(super) const MOCK: &str = "REPORT_HANDOFF_TEST_FIXTURE";
const REPO: &str = "the-omega-institute/trureturing";
const WORKFLOW: &str = "report-release-publish.yml";
const SOURCE: &str = "0123456789abcdef0123456789abcdef01234567";
const PROFILE: &str = "report-workflow/Meta/publisher-dispatch";
const UPLOADER: &str = "report-workflow-uploader/dist/upload/index.js";
const PLAN: &str = "report-plan.json";
const POSTS: &str = "posts.cfg";
const JOB_OUTPUT: &str = "job outputs";
const ACCEPTED: &str = "HTTP/2 200 OK\r\n\r\n";
const REJECTED: &str = "HTTP/2 422 Unprocessable Entity\r\n\r\n";
const LOST: &str = "HTTP/2 502 Bad Gateway\r\n\r\n{\"workflow_run_id\":";
const BACKLOG_TITLE: &str = "Report worker 700/2 backlog/1/0";
const PENDING_TITLE: &str = "Report worker 700/2 current/6/0";
const RETRY_POSTS: &[Post] = &[Post::Lost, Post::Accepted(92)];

// The extra fields and deliberately unordered keys must survive staging.
const EXECUTION: &str = r#"{"parent":{"run":42,"attempt":6},"layout":{"source":"0123456789abcdef0123456789abcdef01234567"},"observation":[7,4,11,3],"lanes":[{"modules":["D5.B","D5.A"],"inputs":{"z":null,"a":"é 🦉\u007f"}},{"modules":["D5.C"]}],"extra":{"z":false,"a":true}}"#;
const PLAN_BYTES: &str = concat!(
    r#"{"extra":{"a":true,"z":false},"lanes":[{"inputs":{"a":"\u00e9 \ud83e\udd89\u007f","z":null},"modules":["D5.B","D5.A"]},{"modules":["D5.C"]}],"layout":{"source":"0123456789abcdef0123456789abcdef01234567"},"observation":[7,4,11,3],"parent":{"attempt":6,"run":42}}"#,
    "\n",
);
const SECOND_LANE: &str = r#",{"modules":["D5.C"]}"#;
const FIRST_MODULES: &[&str] = &["D5.B", "D5.A"];

#[derive(Clone, Copy, PartialEq, Serialize, Deserialize)]
enum Post {
    Accepted(u64),
    Rejected,
    Lost,
    Block,
}

impl Post {
    fn response(self) -> (i32, String, &'static str) {
        match self {
            Self::Accepted(id) => (0, format!(r#"{ACCEPTED}{{"workflow_run_id":{id}}}"#), ""),
            Self::Rejected => (1, REJECTED.into(), "invalid inputs"),
            Self::Block => unreachable!(),
            Self::Lost => (1, LOST.into(), "unexpected end of JSON input"),
        }
    }
}

fn dispatch_endpoint(suffix: &str) -> String {
    format!("repos/{REPO}/actions/workflows/{WORKFLOW}/{suffix}")
}

fn listing(retried_upload: bool) -> Value {
    let row = |id, title, actor, repository| {
        json!({
            "id": id, "display_title": title, "status": "queued", "conclusion": null,
            "actor": {"login": actor}, "head_repository": {"full_name": repository},
        })
    };
    if retried_upload {
        return json!([
            {"workflow_runs": [
                row(801, "Report worker 700/2 current/5/0", "github-actions[bot]", REPO),
                row(802, "Report worker 700/2 current/6/1", "github-actions[bot]", REPO),
            ]},
            {"workflow_runs": [
                row(803, "Report worker 700/3 current/6/0", "github-actions[bot]", REPO),
            ]},
        ]);
    }
    json!([
        {"workflow_runs": [
            row(801, BACKLOG_TITLE, "someone", REPO),
            row(802, BACKLOG_TITLE, "github-actions[bot]", "another/repo"),
            row(803, "Report worker 700/2 backlog/1/1", "github-actions[bot]", REPO),
        ]},
        {"workflow_runs": [
            row(93, BACKLOG_TITLE, "github-actions[bot]", REPO),
            row(94, "Report worker 700/3 backlog/1/0", "github-actions[bot]", REPO),
        ]},
    ])
}

fn recorded_calls(dir: &Path) -> Vec<Value> {
    fs::read_to_string(dir.join("calls"))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

pub(super) fn mock(tool: &str, args: &[String]) {
    let dir = PathBuf::from(env::var_os(MOCK).unwrap());
    let mut calls = fs::OpenOptions::new()
        .append(true)
        .open(dir.join("calls"))
        .unwrap();
    let posts: Vec<Post> = serde_json::from_slice(&fs::read(dir.join(POSTS)).unwrap()).unwrap();
    let retried_upload = posts.as_slice() == RETRY_POSTS;
    let mut record = |details: Value| writeln!(calls, "{}", json!([tool, args, details])).unwrap();
    let var = |key| env::var(key).ok();
    match tool {
        "node" => {
            let failed =
                retried_upload && !recorded_calls(&dir).iter().any(|call| call[0] == "node");
            let path = PathBuf::from(env::var_os("INPUT_PATH").unwrap());
            record(json!({
                "name": var("INPUT_NAME"), "path": path,
                "missing": var("INPUT_IF-NO-FILES-FOUND"), "days": var("INPUT_RETENTION-DAYS"),
                "compression": var("INPUT_COMPRESSION-LEVEL"), "overwrite": var("INPUT_OVERWRITE"),
                "hidden": var("INPUT_INCLUDE-HIDDEN-FILES"),
                "plan": fs::read_to_string(path.join(PLAN)).ok(),
            }));
            let output = PathBuf::from(env::var_os("GITHUB_OUTPUT").unwrap());
            assert!(output
                .parent()
                .unwrap()
                .canonicalize()
                .unwrap()
                .starts_with(&dir));
            assert!(!output.starts_with(path));
            assert_ne!(output, dir.join(JOB_OUTPUT));
            assert!(fs::read(&output).unwrap().is_empty());
            let id = if failed { 999 } else { 123 };
            fs::write(
                output,
                format!("artifact-id<<fixture_delimiter\n{id}\nfixture_delimiter\n"),
            )
            .unwrap();
            println!("upload action output");
            io::stdout().flush().unwrap();
            if failed {
                process::exit(1);
            }
        }
        "mise" => {
            record(json!({
                "config": var("MISE_OVERRIDE_CONFIG_FILENAMES"),
                "ceiling": var("MISE_CEILING_PATHS"),
                "trusted": var("MISE_TRUSTED_CONFIG_PATHS"),
            }));
            println!("{}", dir.parent().unwrap().join("bin/chrono-ci").display());
        }
        "gh" => {
            let mut input = String::new();
            io::stdin().lock().read_to_string(&mut input).unwrap();
            let post = args.get(4).is_some_and(|arg| arg == "POST");
            let exchange = recorded_calls(&dir)
                .iter()
                .filter(|call| call[0] == "gh" && (call[1][4] == "POST") == post)
                .count();
            let payload = serde_json::from_str::<Value>(&input).unwrap_or(json!(input));
            record(json!({"token": var("GH_TOKEN"), "payload": payload}));
            if post {
                let reply = posts.get(exchange).copied().unwrap_or(Post::Rejected);
                if reply == Post::Block {
                    super::session::block_request(&dir);
                }
                let (code, stdout, stderr) = reply.response();
                print!("{stdout}");
                io::stdout().flush().unwrap();
                eprint!("{stderr}");
                process::exit(code);
            }
            let reads = match posts.as_slice() {
                _ if retried_upload => 5,
                [Post::Lost] => 1,
                _ => 0,
            };
            if exchange >= reads {
                // End an unexpected reconciliation promptly, even on a regression.
                eprintln!("gh: unexpected fixture GET (HTTP 403)");
                process::exit(1);
            }
            println!("{}", listing(retried_upload));
        }
        "chrono-ci" => {
            let observed: Value = serde_json::from_reader(io::stdin().lock()).unwrap();
            record(json!({"cwd": env::current_dir().unwrap(), "observation": observed}));
            let stdout = observed["stdout"].as_str().unwrap();
            let reply = if let Some(body) = stdout.strip_prefix(ACCEPTED) {
                let body: Value = serde_json::from_str(body).unwrap();
                json!({"action": "run", "id": body["workflow_run_id"]})
            } else if stdout == LOST {
                json!({"action": "unconfirmed", "diagnostic": "truncated reply"})
            } else {
                json!({"action": "reject", "diagnostic": "HTTP 422"})
            };
            println!("{reply}");
        }
        _ => unreachable!(),
    }
}

struct Run {
    dir: PathBuf,
    output: Output,
    calls: Vec<Value>,
    plan: Option<String>,
}

fn exercise(
    dir: PathBuf,
    install: &Path,
    request: &str,
    overrides: &[(&str, &str)],
    posts: &[Post],
) -> Run {
    let profile = dir.join(PROFILE);
    fs::create_dir_all(&profile).unwrap();
    fs::write(profile.join("mise.toml"), "").unwrap();
    let runner = dir.join("runner temp");
    let scratch = dir.join("scratch");
    let workspace = dir.join("workspace");
    for path in [&runner, &scratch, &workspace] {
        fs::create_dir(path).unwrap();
    }
    // A decoy uploader file lets the runtime check its path without running JavaScript.
    let action = workspace.join(UPLOADER);
    fs::create_dir_all(action.parent().unwrap()).unwrap();
    fs::write(&action, "").unwrap();
    fs::write(dir.join("calls"), "").unwrap();
    fs::write(dir.join(POSTS), serde_json::to_vec(posts).unwrap()).unwrap();
    let job_output = dir.join(JOB_OUTPUT);
    fs::write(&job_output, "previous=value\n").unwrap();
    let mut stdin = tempfile::tempfile_in(&scratch).unwrap();
    stdin.write_all(request.as_bytes()).unwrap();
    stdin.rewind().unwrap();
    let mut cmd = Command::new(install.join(NAME));
    cmd.arg("report-dispatch-batch")
        .current_dir(&dir)
        .env_clear()
        .env("PATH", dir.parent().unwrap().join("bin"))
        .env("TMPDIR", &scratch)
        .env(MOCK, &dir)
        .env("RUNNER_TEMP", &runner)
        .env("GITHUB_WORKSPACE", workspace)
        .env("GITHUB_OUTPUT", &job_output)
        .env("GH_TOKEN", "fixture-token")
        .env("GITHUB_REPOSITORY", REPO)
        .env("GITHUB_REF", "refs/heads/dev")
        .env("GITHUB_REF_PROTECTED", "true")
        .env("STRATALINT_CACHE_WRITES", "true")
        .env(
            "GITHUB_WORKFLOW_REF",
            format!("{REPO}/.github/workflows/{WORKFLOW}@refs/heads/dev"),
        )
        .env("GITHUB_EVENT_NAME", "workflow_dispatch")
        .env("GITHUB_RUN_ID", "700")
        .env("GITHUB_RUN_ATTEMPT", "2")
        .env("PHASE", "current")
        .env("SOURCE", SOURCE)
        .envs(overrides.iter().copied())
        .stdin(stdin);
    let output = if posts.first() == Some(&Post::Block) {
        use std::process::Stdio;
        let child = cmd
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        super::session::cancel_request(child, &dir, rustix::process::Signal::TERM)
    } else {
        cmd.output().unwrap()
    };
    assert_eq!(fs::read_to_string(job_output).unwrap(), "previous=value\n");
    let calls = recorded_calls(&dir);
    let file = runner.join("report-progress").join(PLAN);
    let plan = file
        .try_exists()
        .unwrap()
        .then(|| fs::read_to_string(file).unwrap());
    Run {
        dir,
        output,
        calls,
        plan,
    }
}

fn request(batch: u64, execution: &str) -> String {
    format!(
        r#"{{"free":2,"occupied":["D5.Occupied"],"batch":{batch},"active":[90],"execution":{execution}}}"#
    )
}

fn timestamp(value: &str) {
    assert!(value.len() == 20 && value.ends_with('Z'), "{value:?}");
    OffsetDateTime::parse(value, &Rfc3339).unwrap();
}

impl Run {
    fn failed(&self) {
        assert_eq!(
            self.output.status.code(),
            Some(1),
            "{:?}: {:?}",
            self.dir,
            self.output
        );
        assert!(
            self.output.stdout.is_empty(),
            "{:?}: {:?}",
            self.dir,
            self.output
        );
    }

    fn denied(&self) {
        self.failed();
        assert!(
            self.calls.is_empty() && self.plan.is_none(),
            "{:?}: calls={:?}, plan={:?}",
            self.dir,
            self.calls,
            self.plan
        );
    }

    fn succeeded(
        &self,
        batch: u64,
        assignments: &[(u64, &[&str])],
        pending: Option<(&str, &[&str])>,
    ) {
        assert!(self.output.status.success(), "{:?}", self.output);
        let line = self.output.stdout.strip_suffix(b"\n").unwrap();
        assert!(!line.iter().any(|&byte| matches!(byte, b'\n' | b'\r')));
        let reply: Value = serde_json::from_slice(line).unwrap();
        let start = reply["active"][0][1][1].as_str().unwrap();
        timestamp(start);
        let expected: Vec<_> = assignments
            .iter()
            .map(|(id, modules)| json!([id, [modules, start]]))
            .collect();
        let pending = match pending {
            Some((title, modules)) => json!({(title): [modules, start]}),
            None => json!({}),
        };
        assert_eq!(
            reply,
            json!({"batch": batch, "active": expected, "pending": pending})
        );
    }

    fn dispatched(
        mut self,
        phase: &str,
        batches: &[u64],
        plan: &str,
        posts: &[Post],
        polls: usize,
    ) {
        assert_eq!(self.plan.as_deref(), Some(plan), "{:?}", self.dir);
        let batch = batches.last().unwrap();
        let profile = self.dir.join(PROFILE);
        let mut expected = Vec::new();
        for batch in batches {
            expected.push(json!(["node", [self.dir.join("workspace").join(UPLOADER)], {
                "name": format!("report-work-{phase}-2-{batch}-source-{SOURCE}-ready-7-cached-4-modules-11-shards-3"),
                "path": self.dir.join("runner temp/report-progress"),
                "missing": "error", "days": "1", "compression": "3",
                "overwrite": "false", "hidden": "false", "plan": plan,
            }]));
        }
        expected.push(json!(["mise", [
            "-q", "-C", profile, "exec", "http:chrono-ci-dispatch", "--", "/usr/bin/which", "chrono-ci",
        ], {
            "config": "mise.toml", "ceiling": profile.parent().unwrap(),
            "trusted": profile.join("mise.toml"),
        }]));
        for (lane, post) in posts.iter().enumerate() {
            expected.push(json!(["gh", [
                "api", "--allow-escape-sequences", "--include", "--method", "POST", "--input", "-",
                dispatch_endpoint("dispatches"),
            ], {"token": "fixture-token", "payload": {
                "ref": "dev", "return_run_details": true, "inputs": {
                    "owner_run": "700", "owner_attempt": "2", "phase": phase,
                    "batch": batch.to_string(), "lane": lane.to_string(), "artifact": "123",
                    "source": SOURCE, "compiler_run": "42", "compiler_attempt": "6",
                },
            }}]));
            if *post == Post::Block {
                break;
            }
            let observation = &mut self.calls[expected.len()][2]["observation"];
            assert!(observation["now"].as_u64().is_some_and(|now| now > 0));
            observation["now"] = Value::Null;
            let (code, stdout, stderr) = post.response();
            expected.push(json!(["chrono-ci", ["classify-workflow-dispatch"], {
                "cwd": profile, "observation": {
                    "attempt": 1, "now": null, "success": code == 0, "stdout": stdout, "stderr": stderr,
                },
            }]));
            if matches!(post, Post::Lost) {
                let prefix = dispatch_endpoint(
                    "runs?event=workflow_dispatch&branch=dev&per_page=100&created=%3E%3D",
                );
                let endpoint = self.calls[expected.len()][1][4].as_str().unwrap();
                timestamp(endpoint.strip_prefix(&prefix).unwrap());
                let read = json!(["gh", [
                    "api", "--allow-escape-sequences", "--paginate", "--slurp", endpoint,
                ], {"token": "fixture-token", "payload": ""}]);
                expected.extend(std::iter::repeat_n(read, polls));
            }
        }
        assert_eq!(self.calls, expected, "{:?}", self.dir);
    }
}

pub(super) fn check(root: &Path, install: &Path) {
    let fixtures = root.join("handoff");
    let bin = fixtures.join("bin");
    fs::create_dir_all(&bin).unwrap();
    for tool in ["gh", "node", "mise", "chrono-ci"] {
        symlink(env::current_exe().unwrap(), bin.join(tool)).unwrap();
    }
    let input = request(4, EXECUTION);
    let run = |name: &str, overrides: &[(&str, &str)], input: &str, posts: &[Post]| {
        exercise(fixtures.join(name), install, input, overrides, posts)
    };
    for (key, wrong) in [
        ("GITHUB_REPOSITORY", "other/repo"),
        ("GITHUB_REF", "refs/heads/other"),
        ("GITHUB_REF_PROTECTED", "false"),
        ("STRATALINT_CACHE_WRITES", "false"),
        ("GITHUB_WORKFLOW_REF", "wrong/workflow"),
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("GITHUB_RUN_ID", "0"),
        ("GITHUB_RUN_ATTEMPT", "0"),
        ("PHASE", "invalid"),
        ("SOURCE", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"),
    ] {
        run(key, &[(key, wrong)], &input, &[]).denied();
    }
    for (name, pointer, value) in [
        ("capacity", "/free", json!(1)),
        ("occupied", "/occupied", json!(["D5.B"])),
        ("overlap", "/execution/lanes/1/modules", json!(["D5.A"])),
        ("empty-lane", "/execution/lanes/1/modules", json!([])),
        ("empty-module", "/execution/lanes/1/modules", json!([""])),
        (
            "repeated-module",
            "/execution/lanes/1/modules",
            json!(["D5.C", "D5.C"]),
        ),
        ("zero-active", "/active", json!([0])),
        ("repeated-active", "/active", json!([90, 90])),
        ("overflow", "/batch", json!(u64::MAX)),
    ] {
        let mut invalid: Value = serde_json::from_str(&input).unwrap();
        *invalid.pointer_mut(pointer).unwrap() = value;
        run(name, &[], &invalid.to_string(), &[]).denied();
    }
    let uppercase = SOURCE.to_ascii_uppercase();
    let invalid = input.replace(SOURCE, &uppercase);
    run("uppercase-source", &[("SOURCE", &uppercase)], &invalid, &[]).denied();
    run("trailing-json", &[], &format!("{input}\n{{}}"), &[]).denied();

    let blocked = run("cancel-post", &[], &input, &[Post::Block]);
    blocked.dispatched("current", &[5], PLAN_BYTES, &[Post::Block], 0);

    let posts = [Post::Accepted(91), Post::Accepted(92)];
    let accepted = run("accepted", &[], &input, &posts);
    accepted.succeeded(5, &[(91, FIRST_MODULES), (92, &["D5.C"])], None);
    accepted.dispatched("current", &[5], PLAN_BYTES, &posts, 0);

    let owners = json!({
        "schema": "report-progress-v1", "layout_kind": "compiler-owners", "source": SOURCE,
        "mathlib": "b".repeat(40), "mathlib_version": "v4.29.0",
        "compiler_plan_digest": "c".repeat(64), "compiler_parent": {"run": 42, "attempt": 5},
        "groups": {
            "D5.B": {"members": {"D5.A": "1".repeat(64), "D5.B": "2".repeat(64)}},
            "D5.C": {"members": {"D5.C": "3".repeat(64)}},
        },
        "lanes": [["D5.B"], ["D5.C"]], "metadata": null,
    })
    .to_string();
    let (before, after) = owners.split_once(r#""metadata":null"#).unwrap();
    let (open, close) = ("[".repeat(130), "]".repeat(130));
    let metadata = format!(
        r#"{{"z":null,"a":{open}{{"z":false,"integer":18446744073709551617,"a":"é 🦉\u007f\r\n"}}{close}}}"#
    );
    let wire_metadata = format!(
        r#"{{"a":{open}{{"a":"\u00e9 \ud83e\udd89\u007f\r\n","integer":18446744073709551617,"z":false}}{close},"z":null}}"#
    );
    let stub = format!(r#"{{"source":"{SOURCE}"}}"#);
    let with_owners = |execution: &str, metadata: &str| {
        let (prefix, suffix) = execution.split_once(&stub).unwrap();
        format!(r#"{prefix}{before}"metadata":{metadata}{after}{suffix}"#)
    };
    let historical = request(4, &with_owners(EXECUTION, &metadata));
    let historical_plan = with_owners(PLAN_BYTES, &wire_metadata);
    let deep = run("historical-owners-metadata", &[], &historical, &posts);
    deep.succeeded(5, &[(91, FIRST_MODULES), (92, &["D5.C"])], None);
    deep.dispatched("current", &[5], &historical_plan, &posts, 0);

    let shallow_metadata = r#"{"integer":-18446744073709551619}"#;
    let shallow_request = request(4, &with_owners(EXECUTION, shallow_metadata));
    let shallow_plan = with_owners(PLAN_BYTES, shallow_metadata);
    let shallow = run(
        "historical-owners-shallow-integer",
        &[],
        &shallow_request,
        &posts,
    );
    shallow.succeeded(5, &[(91, FIRST_MODULES), (92, &["D5.C"])], None);
    shallow.dispatched("current", &[5], &shallow_plan, &posts, 0);

    for (name, posts) in [
        ("active-id", &[Post::Accepted(90)][..]),
        ("repeated-id", &[Post::Accepted(91), Post::Accepted(91)]),
        ("rejected", &[Post::Rejected]),
    ] {
        let failed = run(name, &[], &input, posts);
        failed.failed();
        failed.dispatched("current", &[5], PLAN_BYTES, posts, 0);
    }

    let first_lane = request(0, &EXECUTION.replace(SECOND_LANE, ""));
    let first_plan = PLAN_BYTES.replace(SECOND_LANE, "");
    let posts = [Post::Lost];
    let reconciled = run("lost", &[("PHASE", "backlog")], &first_lane, &posts);
    reconciled.succeeded(1, &[(93, FIRST_MODULES)], None);
    reconciled.dispatched("backlog", &[1], &first_plan, &posts, 1);

    // Run the full upload and reconciliation backoffs together once.
    let retried = run("upload-retry-and-pending", &[], &input, RETRY_POSTS);
    retried.succeeded(6, &[(92, &["D5.C"])], Some((PENDING_TITLE, FIRST_MODULES)));
    retried.dispatched("current", &[5, 6], PLAN_BYTES, RETRY_POSTS, 5);
}
