//! Poll through the installed publisher with scripted GitHub and compiler reads.
#![cfg(not(verus_keep_ghost))]

use super::cases::NAME;
use serde_json::{json, Value};
use std::{
    env, fs,
    io::{self, Write},
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    process::{self, Command, Output, Stdio},
};

pub(super) const MOCK: &str = "REPORT_POLL_TEST_FIXTURE";
const BLOCK_STEP: &str = "REPORT_POLL_TEST_BLOCK_STEP";
const STOP_POLLER: &str = "REPORT_POLL_TEST_STOP_POLLER";
const REPO: &str = "the-omega-institute/trureturing";
const WORKFLOW: &str = "report-release-publish.yml";
const SOURCE: &str = "0123456789abcdef0123456789abcdef01234567";
const FIRST: &str = "2026-12-31T23:58:00Z";
const LATER: &str = "2026-12-31T23:58:30Z";
const PENDING: &str = "Report worker 700/1 current/2/2";
const MISSING: &str = "Report worker 700/1 backlog/3/0";
const SINCE: &str = "created=%3E%3D2026-12-31T23:58:00Z";

// Each exchange records the exact command, exit code, stdout and stderr.
type Step = (Value, i32, String, &'static str);

pub(super) fn mock(tool: &str, args: &[String]) {
    let dir = PathBuf::from(env::var_os(MOCK).unwrap());
    let log = dir.join("calls");
    let index = fs::read_to_string(&log).unwrap().lines().count();
    let mut calls = fs::OpenOptions::new().append(true).open(log).unwrap();
    let input = io::read_to_string(io::stdin().lock()).unwrap();
    let call = json!([tool, args, input]);
    writeln!(calls, "{call}").unwrap();
    assert_eq!(env::var("GH_TOKEN").unwrap(), "fixture-token");
    let replies: Vec<(Value, i32, String, String)> =
        serde_json::from_slice(&fs::read(dir.join("replies")).unwrap()).unwrap();
    let Some((expected, code, stdout, stderr)) = replies.get(index) else {
        eprintln!("unexpected read (HTTP 403)");
        process::exit(1);
    };
    if env::var(BLOCK_STEP).is_ok_and(|step| step.parse::<usize>() == Ok(index)) {
        assert_eq!(&call, expected);
        if env::var_os(STOP_POLLER).is_some() {
            // The poller owns this compiler request in a separate process group.
            // Stop it before announcing readiness for coordinator cancellation.
            use rustix::process::{getppid, kill_process, test_kill_process_group, Signal};
            assert_eq!(tool, "compiler-publication");
            let poller = getppid().expect("missing poller");
            assert!(poller.as_raw_nonzero().get() > 1);
            test_kill_process_group(poller).expect("poller must lead its own group");
            kill_process(poller, Signal::STOP).unwrap();
        }
        super::session::block_request(&dir);
    }
    io::stdout().write_all(stdout.as_bytes()).unwrap();
    io::stdout().flush().unwrap();
    io::stderr().write_all(stderr.as_bytes()).unwrap();
    process::exit(*code);
}

fn listing(query: &str, pages: Value) -> Step {
    let endpoint = format!(
        "repos/{REPO}/actions/workflows/{WORKFLOW}/runs?event=workflow_dispatch&branch=dev&per_page=100&{query}"
    );
    let args = json!([
        "api",
        "--allow-escape-sequences",
        "--paginate",
        "--slurp",
        endpoint
    ]);
    (json!(["gh", args, ""]), 0, pages.to_string(), "")
}

fn detail(id: u64, row: Value) -> Step {
    let endpoint = format!("repos/{REPO}/actions/runs/{id}");
    let args = json!(["api", "--allow-escape-sequences", "--include", endpoint]);
    (
        json!(["gh", args, ""]),
        0,
        format!("HTTP/2 200 OK\r\n\r\n{row}"),
        "",
    )
}

fn compiler(value: Value) -> Step {
    let call = json!(["compiler-publication", ["compiler-published", SOURCE], ""]);
    (call, 0, value.to_string(), "")
}

fn worker(id: u64, title: &str) -> Value {
    json!({
        "id": id, "display_title": title, "status": "in_progress",
        "actor": {"login": "github-actions[bot]"},
        "head_repository": {"full_name": REPO}
    })
}

fn exercise(
    bin: &Path,
    install: &Path,
    input: &str,
    overrides: &[(&str, &str)],
    steps: &[Step],
    interrupt_at: Option<usize>,
) -> Output {
    exercise_command(
        bin,
        install,
        "report-poll-workers",
        input,
        overrides,
        steps,
        interrupt_at,
    )
}

fn exercise_command(
    bin: &Path,
    install: &Path,
    verb: &str,
    input: &str,
    overrides: &[(&str, &str)],
    steps: &[Step],
    interrupt_at: Option<usize>,
) -> Output {
    let temp = tempfile::tempdir_in(bin).unwrap();
    let dir = temp.path();
    let calls = dir.join("calls");
    fs::write(&calls, "").unwrap();
    fs::write(dir.join("replies"), serde_json::to_vec(steps).unwrap()).unwrap();
    let job_output = dir.join("job outputs");
    fs::write(&job_output, "previous=value\n").unwrap();
    let mut command = Command::new(install.join(NAME));
    command
        .arg(verb)
        .current_dir(dir)
        .env_clear()
        .env("PATH", bin)
        .env("GITHUB_WORKSPACE", dir)
        .env("RUNNER_TEMP", dir)
        .env("LEAN_REPORT_WORKERS", "65")
        .env(MOCK, dir)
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
        .env("GITHUB_RUN_ID", "123")
        .env("GITHUB_RUN_ATTEMPT", "1")
        .env("GITHUB_OUTPUT", &job_output)
        .env("SOURCE", SOURCE)
        .env(
            "TRURETURING_REPORT_COMPILER",
            bin.join("compiler-publication"),
        )
        .envs(overrides.iter().copied())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (name, _) in overrides.iter().filter(|(_, value)| value.is_empty()) {
        command.env_remove(name);
    }
    let check_calls = |expected: &[Step], output: &Output| {
        let observed: Vec<Value> = fs::read_to_string(&calls)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let expected: Vec<_> = expected.iter().map(|step| step.0.clone()).collect();
        assert_eq!(observed, expected, "{input}: {output:?}");
        assert_eq!(fs::read_to_string(&job_output).unwrap(), "previous=value\n");
        assert_eq!(fs::read_dir(dir).unwrap().count(), 3);
    };
    if let Some(index) = interrupt_at {
        let mut child = command.env(BLOCK_STEP, index.to_string()).spawn().unwrap();
        command.env_remove(BLOCK_STEP);
        child
            .stdin
            .take()
            .unwrap()
            .write_all(input.as_bytes())
            .unwrap();
        let signal = if verb == "report-coordinate" && index == 0 {
            rustix::process::Signal::INT
        } else {
            rustix::process::Signal::TERM
        };
        let code =
            (verb == "report-coordinate" && signal == rustix::process::Signal::TERM).then_some(143);
        let output = super::session::cancel_with_status(child, dir, signal, code);
        check_calls(&steps[..=index], &output);
        fs::write(&calls, "").unwrap();
    }
    let mut child = command.spawn().unwrap();
    let sent = child.stdin.take().unwrap().write_all(input.as_bytes());
    let output = child.wait_with_output().unwrap();
    if let Err(error) = sent {
        assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
        assert!(!output.status.success());
    }
    check_calls(steps, &output);
    output
}

fn reply(output: Output) -> Value {
    assert!(output.status.success(), "{output:?}");
    let line = output.stdout.strip_suffix(b"\n").unwrap();
    assert!(!line.iter().any(|&byte| matches!(byte, b'\r' | b'\n')));
    serde_json::from_slice(line).unwrap()
}

fn reject(output: Output) {
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(
        output.stdout.is_empty() && !output.stderr.is_empty(),
        "{output:?}"
    );
}

#[cfg(target_os = "linux")]
fn monotonic_ns() -> u64 {
    use rustix::time::{clock_gettime, ClockId};

    let now = clock_gettime(ClockId::Monotonic);
    now.tv_sec as u64 * 1_000_000_000 + now.tv_nsec as u64
}

#[cfg(target_os = "macos")]
fn monotonic_ns() -> u64 {
    let mut now = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: now points to a writable timespec for the duration of the call.
    let status = unsafe { libc::clock_gettime(libc::CLOCK_UPTIME_RAW, &mut now) };
    assert_eq!(status, 0, "{}", io::Error::last_os_error());
    now.tv_sec as u64 * 1_000_000_000 + now.tv_nsec as u64
}

pub(super) fn check(root: &Path, install: &Path) {
    let bin = root.join("poll");
    fs::create_dir(&bin).unwrap();
    for tool in ["gh", "compiler-publication"] {
        symlink(env::current_exe().unwrap(), bin.join(tool)).unwrap();
    }
    let run = |input: &Value, steps: &[Step]| {
        exercise(&bin, install, &input.to_string(), &[], steps, None)
    };

    // Drain before observing publication. A cancelled read must release
    // the compiler child and both open readers before the next owner.
    let mut steps: Vec<_> = ["waiting", "pending", "queued", "in_progress"]
        .iter()
        .map(|state| listing(&format!("status={state}"), json!([{"workflow_runs":[]}])))
        .collect();
    steps.push(compiler(json!(true)));
    for (index, overrides) in [(0, &[][..]), (4, &[][..]), (4, &[(STOP_POLLER, "1")][..])] {
        let finished = exercise_command(
            &bin,
            install,
            "report-coordinate",
            "",
            overrides,
            &steps,
            Some(index),
        );
        assert!(finished.status.success(), "{finished:?}");
        assert_eq!(
            finished.stdout,
            b"Pinned compiler index published. Ready to complete and publish the report index.\n"
        );
    }
    for bad in [
        [("LEAN_REPORT_WORKERS", "0")],
        [("GITHUB_RUN_ID", "")],
        [("GITHUB_RUN_ATTEMPT", "")],
        [("GITHUB_REF_PROTECTED", "false")],
        [("SOURCE", "wrong")],
    ] {
        assert!(
            !exercise_command(&bin, install, "report-coordinate", "", &bad, &[], None)
                .status
                .success()
        );
    }

    // A failed discovery session has already reaped its own child. Closing
    // the remaining readers must preserve its exit status and avoid a repoll.
    steps.pop();
    steps.push(compiler(json!(false)));
    steps.push((
        json!([
            "compiler-publication",
            ["follow-compiler-plan", SOURCE],
            r#"{"preferred_run":null,"session":null}"#
        ]),
        1,
        String::new(),
        "HTTP 403: denied",
    ));
    let failure = exercise_command(&bin, install, "report-coordinate", "", &[], &steps, None);
    assert!(String::from_utf8_lossy(&failure.stderr).contains("HTTP 403: denied"));
    reject(failure);

    let mut foreign = worker(81, PENDING);
    foreign["actor"]["login"] = json!("other-bot");
    let mut fork = worker(82, PENDING);
    fork["head_repository"]["full_name"] = json!("other/repo");
    let historical = worker(52, "Report worker 700/1 current/2/2-ready-7-cached-4");
    let old = worker(84, "Report worker 699/2 backlog/1/0");
    // Run 88 starts after its queue observation. Count the run once.
    let drain = [
        listing(
            "status=waiting",
            json!([
                {"workflow_runs":[worker(86, MISSING)]},
                {"workflow_runs":[worker(87, "Report worker 699/2 current/1/1")]}
            ]),
        ),
        listing(
            "status=pending",
            json!([{"workflow_runs":[worker(85, PENDING)]}]),
        ),
        listing(
            "status=queued",
            json!([{"workflow_runs":[worker(88, "Report worker 699/2 current/1/2"), fork, historical]}]),
        ),
        listing(
            "status=in_progress",
            json!([{"workflow_runs":[old, foreign, worker(88, "Report worker 699/2 current/1/2")]}]),
        ),
    ];
    assert_eq!(reply(run(&Value::Null, &drain)), json!({"waiting":5}));

    let mut idle = json!({"maximum":4,"published":false,"active":[],"pending":{},"cooldown":{}});
    assert_eq!(
        reply(run(&idle, &[compiler(json!(false))])),
        json!({"published":false,"active":[],"pending":{},"cooldown":{},"confirmed":{},
               "completed":[],"free":4,"occupied":[],"done":false})
    );
    let mut limited = compiler(Value::Null);
    limited.1 = 1;
    limited.3 = "Too Many Requests (HTTP 429)";
    let quota = (
        json!(["gh", ["api", "rate_limit", "--jq", ".resources.core"], ""]),
        0,
        json!({"remaining":0,"reset":"0"}).to_string(),
        "",
    );
    let ready = reply(run(&idle, &[limited, quota, compiler(json!(true))]));
    assert_eq!(ready["published"], true);
    assert_eq!(ready["done"], true);
    idle["published"] = json!(true);
    assert_eq!(reply(run(&idle, &[])), ready);

    let mut state = json!({
        "maximum": 5, "published": false,
        "active": [[51, [["D5.A"], LATER]], [52, [["D5.B"], LATER]]],
        "pending": {(PENDING): [["D5.C"], FIRST], (MISSING): [["D5.D"], LATER]},
        "cooldown": {"expired":0, "held":u64::MAX}
    });
    let mut finished = worker(51, "Report worker 700/1 current/2/0");
    finished["status"] = json!("completed");
    finished["conclusion"] = json!("success");
    let pages = json!([
        {"workflow_runs":[old, historical, foreign, fork, finished]},
        {"workflow_runs":[worker(54, PENDING)]}
    ]);
    // The detail title cannot confirm the other pending reservation.
    let detail_row = json!({"status":"completed","conclusion":null,"display_title":MISSING});
    let before = monotonic_ns();
    let mut observed = reply(run(
        &state,
        &[
            listing(SINCE, pages),
            detail(52, detail_row),
            compiler(json!(true)),
        ],
    ));
    let after = monotonic_ns();
    let cooldown = &mut observed["cooldown"];
    let now = cooldown["D5.A"].as_u64().unwrap() - 60_000_000_000;
    assert!((before..=after).contains(&now));
    assert_eq!(cooldown["D5.B"], now + 300_000_000_000);
    cooldown["D5.A"] = json!(0);
    cooldown["D5.B"] = json!(0);
    assert_eq!(
        observed,
        json!({
            "published":true, "active":[[54, [["D5.C"], FIRST]]],
            "pending":{(MISSING): [["D5.D"], LATER]}, "confirmed":{(PENDING):54},
            "completed":[[51,"success"], [52,""]], "free":0, "done":false,
            "cooldown":{"D5.A":0,"D5.B":0,"held":u64::MAX},
            "occupied":["D5.A","D5.B","D5.C","D5.D","held"]
        })
    );

    state["published"] = json!(true);
    state["active"] = json!([]);
    let empty = json!([{"workflow_runs":[]}]);
    let pending = reply(run(&state, &[listing(SINCE, empty.clone())]));
    assert_eq!(pending["pending"], state["pending"]);
    assert_eq!(pending["published"], true);
    assert_eq!(pending["done"], true);
    assert_eq!(pending["free"], 0);

    for (key, wrong) in [
        ("GITHUB_REF_PROTECTED", "false"),
        ("STRATALINT_CACHE_WRITES", "false"),
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("SOURCE", "0123456789ABCDEF0123456789abcdef01234567"),
        ("SOURCE", "abcd"),
    ] {
        reject(exercise(&bin, install, "null", &[(key, wrong)], &[], None));
    }
    for input in ["", "null\nnull", "{}", "[]"] {
        reject(exercise(&bin, install, input, &[], &[], None));
    }
    let extra_arg = Command::new(install.join(NAME))
        .env_clear()
        .args(["report-poll-workers", "unexpected"])
        .output()
        .unwrap();
    assert_eq!(extra_arg.status.code(), Some(2), "{extra_arg:?}");
    assert!(extra_arg.stdout.is_empty(), "{extra_arg:?}");

    let mut denied = listing("status=waiting", empty.clone());
    denied.1 = 1;
    denied.3 = "gh: forbidden (HTTP 403)";
    reject(run(&Value::Null, &[denied]));
    state["published"] = json!(false);
    state["active"] = json!([[52, [["D5.B"], LATER]]]);
    reject(run(
        &state,
        &[
            listing(SINCE, empty),
            detail(52, json!({"status":"completed"})),
        ],
    ));
    reject(run(
        &state,
        &[
            listing(
                SINCE,
                json!([{"workflow_runs":[
                    worker(55, PENDING), worker(56, PENDING)
                ]}]),
            ),
            detail(52, json!({"status":"queued"})),
            compiler(json!(false)),
        ],
    ));
    idle["published"] = json!(false);
    reject(run(&idle, &[compiler(json!("false"))]));
    let mut denied = compiler(json!(true));
    denied.1 = 1;
    denied.3 = "forbidden (HTTP 403)";
    reject(run(&idle, &[denied]));

    let request = json!({
        "maximum":1, "published":false, "active":[[52, [["D5.B"], FIRST]]],
        "pending":{}, "cooldown":{}
    });
    let steps = [
        listing(SINCE, json!([{"workflow_runs":[]}])),
        detail(52, json!({"status":"queued"})),
        compiler(json!(true)),
    ];
    for index in [1, 2] {
        let recovered = exercise(
            &bin,
            install,
            &request.to_string(),
            &[],
            &steps,
            Some(index),
        );
        assert_eq!(
            reply(recovered),
            json!({"published":true,"active":request["active"],"pending":{},"cooldown":{},
                   "confirmed":{},"completed":[],"free":0,"occupied":["D5.B"],"done":false}),
            "recovery after cancellation at step {index}"
        );
    }
}
