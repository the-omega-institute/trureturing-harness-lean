//! Exercise the installed publisher's compiler session with local process fixtures.
#![cfg(not(verus_keep_ghost))]

use super::cases::NAME;
use rustix::{
    io::Errno,
    process::{kill_process, test_kill_process, test_kill_process_group, Pid, Signal},
};
use serde_json::{json, Value};
use std::{
    env, fs,
    io::{self, BufRead, BufReader, Read, Write},
    os::unix::{fs::symlink, process::ExitStatusExt},
    path::{Path, PathBuf},
    process::{Child, Command, Output, Stdio},
    thread,
    time::{Duration, Instant, UNIX_EPOCH},
};

pub(super) const MOCK: &str = "REPORT_SESSION_TEST_FIXTURE";
const BLOCK_RECHECK: &str = "REPORT_SESSION_TEST_BLOCK_RECHECK";
const RATE_LIMIT: &str = "REPORT_SESSION_TEST_RATE_LIMIT";
const BLOCK_QUOTA: &str = "REPORT_SESSION_TEST_BLOCK_QUOTA";
const BLOCK_FOLLOW: &str = "REPORT_SESSION_TEST_BLOCK_FOLLOW";
const FIXTURE_POLL: Duration = Duration::from_millis(10);
const COMMAND: &str = "report-compiler-session";
const REPO: &str = "the-omega-institute/trureturing";
const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const MATHLIB: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
const RELEASE: &str = "v4.31.0-rc.1";
const MODULE: &str = "D5.引理";
const INPUT: &str = "1111111111111111111111111111111111111111111111111111111111111111";
const SUPPORT: &str = "2222222222222222222222222222222222222222222222222222222222222222";
const REPORT: &str = "3333333333333333333333333333333333333333333333333333333333333333";
const HOST: &str = "TRURETURING_CACHE_RUNTIME_HOST";
const FILES: &str = "TRURETURING_CACHE_RUNTIME_FILES";
const FOLLOW: &str = "follow-compiler-plan\n";
const QUOTA: &str = "gh api rate_limit --jq .resources.core\n";
const CHECKOUT: &str = "follow-compiler-plan\nrev-parse\nstatus\n";
const FULL: &str =
    "follow-compiler-plan\nrev-parse\nstatus\ncompiler-source-keys\ncheckout-report-targets\n";
const HEADER_ERROR: &str = "compiler plan differs from the report checkout";
const TARGET_ERROR: &str = "compiler target inputs differ from the report checkout";
const RESPONSE_ERROR: &str = "invalid compiler plan response";

fn compiler_targets() -> Value {
    json!({
        (MODULE): {"key": INPUT, "deps": ["D5.Support"]},
        "D5.Support": {"key": SUPPORT, "deps": []}
    })
}

fn inventory() -> Value {
    json!({
        "modules": {
            (MODULE): {"source":"D5/引理.lean", "package":"D5", "build":".lake/build"},
            "D5.Support": {"source":"D5/Support.lean", "package":"D5", "build":".lake/build"}
        },
        "targets": {
            (MODULE): {"key": REPORT, "compiler_input": INPUT, "deps": ["D5.Support"], "report_inputs": [MODULE]},
            "D5.Support": {"key": SUPPORT, "deps": []}
        },
        "reported": {(MODULE): "例"},
        "utilities": {"例": {"claimModule":"D5.Support"}}
    })
}

pub(super) fn mock(tool: &str, args: &[String]) {
    let dir = PathBuf::from(env::var_os(MOCK).unwrap());
    let operation = args.first().expect("missing session tool operation");
    if args == ["quota-helper"] {
        // No inherited output pipes. The lock distinguishes a running helper
        // from a zombie whose reaping belongs to the system.
        let probe = PathBuf::from(env::var_os(BLOCK_QUOTA).unwrap());
        let lock = fs::File::create(probe.join("lock")).unwrap();
        lock.try_lock().unwrap();
        fs::write(probe.join("ready"), []).unwrap();
        let deadline = Instant::now() + Duration::from_secs(25);
        while probe.exists() && Instant::now() < deadline {
            thread::sleep(FIXTURE_POLL);
        }
        return;
    }
    let mut calls = fs::OpenOptions::new()
        .append(true)
        .open(dir.join("calls"))
        .unwrap();
    if tool == "gh" {
        writeln!(calls, "gh {}", args.join(" ")).unwrap();
    } else {
        writeln!(calls, "{operation}").unwrap();
    }
    if tool == "git"
        && env::var(BLOCK_RECHECK).as_ref() == Ok(operation)
        && fs::read_to_string(dir.join("calls"))
            .unwrap()
            .lines()
            .filter(|line| *line == operation)
            .count()
            == 2
    {
        block_request(&dir);
    }
    let checkout = dir.join("checkout");
    let reply = match (tool, operation.as_str()) {
        ("compiler-publication", "follow-compiler-plan") => {
            assert_eq!(args, ["follow-compiler-plan", SOURCE]);
            let mut request = Vec::new();
            io::stdin().lock().read_to_end(&mut request).unwrap();
            let _: Value = serde_json::from_slice(&request).unwrap();
            let first = dir.join("request-before-rate-limit");
            if env::var_os(RATE_LIMIT).is_some() && !first.exists() {
                fs::write(first, request).unwrap();
                eprintln!("Too Many Requests (HTTP 429)");
                std::process::exit(1);
            }
            fs::write(dir.join("request"), request).unwrap();
            if let Some(probe) = env::var_os(BLOCK_FOLLOW) {
                block_request(Path::new(&probe));
            }
            fs::read_to_string(dir.join("reply")).unwrap()
        }
        ("gh", "api") if env::var_os(BLOCK_RECHECK).is_some() => {
            assert!(args
                .last()
                .unwrap()
                .contains("report-release-publish.yml/runs?"));
            r#"[{"workflow_runs":[]}]"#.into()
        }
        ("compiler-publication", "compiler-published") => {
            assert_eq!(args, ["compiler-published", SOURCE]);
            "false".into()
        }
        ("gh", "api") => {
            assert_eq!(args, ["api", "rate_limit", "--jq", ".resources.core"]);
            assert!(env::var_os(RATE_LIMIT).is_some());
            if let Some(probe) = env::var_os(BLOCK_QUOTA) {
                let probe = PathBuf::from(probe);
                let mut helper = Command::new(env::current_exe().unwrap())
                    .arg("quota-helper")
                    .stdin(Stdio::null())
                    .stdout(Stdio::null())
                    .stderr(Stdio::null())
                    .spawn()
                    .unwrap();
                wait_for("missing quota helper", || {
                    probe.join("ready").exists().then_some(())
                });
                record_pid(&probe);
                // A successful leader deliberately leaves its helper to the publisher.
                if !probe.join("complete").exists() {
                    helper.wait().unwrap();
                    std::process::exit(1);
                }
            }
            // An expired reset on exhausted quota selects the one-second backoff.
            r#"{"remaining":0,"reset":1}"#.into()
        }
        ("gh", "auth") => {
            assert_eq!(args, ["auth", "token", "--hostname", "github.com"]);
            String::new()
        }
        ("git", "-c") => {
            assert_eq!(
                args,
                [
                    "-c",
                    "protocol.version=2",
                    "ls-remote",
                    "--tags",
                    &format!("https://github.com/{REPO}.git"),
                    "refs/tags/lean-modules-*"
                ]
            );
            let fault = dir.join("history-error");
            if let Ok(message) = fs::read_to_string(&fault) {
                fs::remove_file(fault).unwrap();
                eprintln!("{message}");
                std::process::exit(128);
            }
            format!(
                "{}\trefs/tags/lean-modules-{SOURCE}-report\n",
                "f".repeat(40)
            )
        }
        ("git", "rev-parse") => {
            assert_eq!(env::current_dir().unwrap(), checkout);
            assert_eq!(env::var("GIT_NO_LAZY_FETCH").unwrap(), "1");
            assert_eq!(args, ["rev-parse", "--verify", "HEAD"]);
            format!("{SOURCE}\n")
        }
        ("git", "status") => {
            assert_eq!(env::current_dir().unwrap(), checkout);
            assert_eq!(env::var("GIT_NO_LAZY_FETCH").unwrap(), "1");
            assert_eq!(
                &args[..4],
                ["status", "--porcelain=v1", "--untracked-files=all", "--"]
            );
            fs::read_to_string(dir.join("status")).unwrap()
        }
        ("report-targets", "compiler-source-keys") => {
            assert_eq!(args, ["compiler-source-keys"]);
            assert_eq!(env::current_dir().unwrap(), checkout);
            assert_eq!(PathBuf::from(env::var_os(HOST).unwrap()), checkout);
            assert_eq!(env::var(FILES).unwrap(), "Inspector.lean\n");
            json!({"modules":inventory()["modules"], "targets":compiler_targets()}).to_string()
        }
        ("report-targets", "checkout-report-targets") => {
            assert_eq!(args.len(), 2);
            assert_eq!(env::current_dir().unwrap(), checkout);
            assert!(env::var_os(HOST).is_none() && env::var_os(FILES).is_none());
            let request = Path::new(&args[1]);
            assert!(request.is_absolute());
            let request: Value = serde_json::from_slice(&fs::read(request).unwrap()).unwrap();
            assert_eq!(
                request,
                json!({"requested":null, "restore_only":false, "scope_roots":null,
                       "targets":compiler_targets()})
            );
            let mut reply = inventory();
            reply.as_object_mut().unwrap().remove("modules");
            reply.to_string()
        }
        _ => panic!("unexpected session tool {tool}: {args:?}"),
    };
    io::stdout().write_all(reply.as_bytes()).unwrap();
}

fn reject(output: Output, diagnostic: &str) {
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(
        String::from_utf8_lossy(&output.stderr).contains(diagnostic),
        "{output:?}"
    );
}

fn tick(input: &mut impl Write, output: &mut impl BufRead) -> Value {
    input.write_all(b"null\n").unwrap();
    let mut line = Vec::new();
    output.read_until(b'\n', &mut line).unwrap();
    let json = line
        .strip_suffix(b"\n")
        .expect("missing session response line");
    assert!(!json.iter().any(u8::is_ascii_whitespace), "{line:?}");
    serde_json::from_slice(json).unwrap()
}

struct ReapPublisher<'a>(&'a mut Child);

impl Drop for ReapPublisher<'_> {
    fn drop(&mut self) {
        if !matches!(self.0.try_wait(), Ok(Some(_))) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}

fn wait_for<T>(timeout: &str, mut observe: impl FnMut() -> Option<T>) -> T {
    let deadline = Instant::now() + Duration::from_secs(10);
    while Instant::now() < deadline {
        if let Some(value) = observe() {
            return value;
        }
        thread::sleep(FIXTURE_POLL);
    }
    panic!("{timeout}");
}

fn record_pid(dir: &Path) {
    fs::write(dir.join("pid.tmp"), std::process::id().to_string()).unwrap();
    fs::rename(dir.join("pid.tmp"), dir.join("pid")).unwrap();
}

// Hold the command at the first request until the parent stops the group.
// Bound the wait even if the publisher fails to clean up on regression.
pub(super) fn block_request(dir: &Path) -> ! {
    record_pid(dir);
    let deadline = Instant::now() + Duration::from_secs(20);
    while dir.exists() && Instant::now() < deadline {
        thread::sleep(FIXTURE_POLL);
    }
    std::process::exit(1);
}

pub(super) fn cancel_request(child: Child, dir: &Path, signal: Signal) -> Output {
    cancel_with_status(child, dir, signal, None)
}

pub(super) fn cancel_with_status(
    child: Child,
    dir: &Path,
    signal: Signal,
    exit: Option<i32>,
) -> Output {
    let output = interrupt(child, dir, signal, exit);
    assert!(output.stdout.is_empty(), "{output:?}");
    output
}

fn interrupt(mut child: Child, dir: &Path, signal: Signal, exit: Option<i32>) -> Output {
    let ready = dir.join("pid");
    {
        let guard = ReapPublisher(&mut child);
        let publisher = &mut *guard.0;
        let request = wait_for("request did not start", || {
            assert_eq!(
                publisher.try_wait().unwrap(),
                None,
                "publisher exited before request"
            );
            match fs::read_to_string(&ready) {
                Ok(pid) => Some(Pid::from_raw(pid.parse().unwrap()).unwrap()),
                Err(error) if error.kind() == io::ErrorKind::NotFound => None,
                Err(error) => panic!("could not read request pid: {error}"),
            }
        });
        assert_eq!(test_kill_process_group(request), Ok(()));
        kill_process(Pid::from_child(publisher), signal).unwrap();
        let status = wait_for("publisher did not stop during request", || {
            publisher.try_wait().unwrap()
        });
        if let Some(code) = exit {
            assert_eq!(status.code(), Some(code), "{status:?}");
        } else {
            assert_eq!(status.signal(), Some(signal.as_raw()), "{status:?}");
        }
        assert_eq!(test_kill_process(request), Err(Errno::SRCH));
    }
    fs::remove_file(ready).unwrap();
    child.wait_with_output().unwrap()
}

fn stopped_helper(probe: &Path) {
    assert!(probe.join("ready").exists());
    let lock = fs::File::open(probe.join("lock")).unwrap();
    wait_for("live helper after quota response", || lock.try_lock().ok());
}

pub(super) fn installed(install: &Path) {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path().canonicalize().unwrap();
    let checkout = dir.join("checkout");
    let runner = dir.join("runner temp");
    let bin = dir.join("fixture tools");
    for path in [&checkout, &runner, &bin] {
        fs::create_dir(path).unwrap();
    }
    for tool in ["git", "compiler-publication", "report-targets", "gh"] {
        symlink(env::current_exe().unwrap(), bin.join(tool)).unwrap();
    }
    // The historical checkout has no Reg profile. The worker supplies only its file list.
    fs::write(bin.join("report-worker"), []).unwrap();
    fs::write(bin.join("runtime-files.txt"), "Inspector.lean\r\n").unwrap();
    fs::write(
        checkout.join("lake-manifest.json"),
        json!({"packages":[{"name":"mathlib","rev":MATHLIB,"inputRev":RELEASE}]}).to_string(),
    )
    .unwrap();
    let status = dir.join("status");
    fs::write(&status, []).unwrap();
    let calls = dir.join("calls");
    let staged = runner.join("report-progress/module-plan.json");
    let prepare = |reply: &str| {
        fs::write(&calls, []).unwrap();
        fs::write(dir.join("reply"), reply).unwrap();
    };
    let command_for = |entry: &str| {
        let mut command = Command::new(install.join(NAME));
        command
            .arg(entry)
            .env_clear()
            .current_dir(&dir)
            .env("PATH", &bin)
            .env("TMPDIR", &dir)
            .env("GIT_NO_LAZY_FETCH", "1")
            .env(MOCK, &dir)
            .env("GITHUB_REPOSITORY", REPO)
            .env("GITHUB_REF", "refs/heads/dev")
            .env("GITHUB_REF_PROTECTED", "true")
            .env("STRATALINT_CACHE_WRITES", "true")
            .env(
                "GITHUB_WORKFLOW_REF",
                format!("{REPO}/.github/workflows/report-release-publish.yml@refs/heads/dev"),
            )
            .env("GITHUB_EVENT_NAME", "workflow_dispatch")
            .env("GITHUB_WORKSPACE", &checkout)
            .env("RUNNER_TEMP", &runner)
            .env("SOURCE", SOURCE)
            .env(
                "TRURETURING_REPORT_COMPILER",
                bin.join("compiler-publication"),
            )
            .env("TRURETURING_REPORT_TARGETS", bin.join("report-targets"))
            .env(
                "TRURETURING_REPORT_WORKER_RUNTIME",
                bin.join("report-worker"),
            )
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        command
    };
    let query_session = |entry: &str, input: Value, protected: bool, operation: &str| {
        prepare("");
        let mut child = command_for(entry)
            .env("INPUT_OPERATION", operation)
            .env("GH_TOKEN", "offline-fixture")
            .env("GITHUB_REF_PROTECTED", protected.to_string())
            .spawn()
            .unwrap();
        let sent = writeln!(child.stdin.take().unwrap(), "{input}");
        let output = child.wait_with_output().unwrap();
        if let Err(error) = sent {
            assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
            assert!(!output.status.success(), "{output:?}");
        }
        output
    };
    let listing = |input, protected| {
        let output = query_session("report-cache-listing", input, protected, "backfill");
        assert!(fs::read(&calls).unwrap().is_empty());
        output
    };
    reject(
        listing(json!([0, true, true, []]), true),
        "expected Report cache query object",
    );
    let mut query = json!({"units":true,"backfill":true,"keys":[],"deadline_ns":0});
    reject(listing(query.clone(), false), "protected publisher");
    let empty = listing(query.clone(), true);
    assert!(
        empty.status.success() && empty.stderr.is_empty(),
        "{empty:?}"
    );
    assert_eq!(empty.stdout, b"{\"cached\":[],\"present\":{}}\n");
    query["keys"] = json!([["D5.One", INPUT]]);
    reject(listing(query.clone(), true), "deadline exhausted");
    query["units"] = json!(false);
    reject(
        listing(query.clone(), true),
        "backfill requires unit addresses",
    );
    query["ref"] = json!("other");
    reject(listing(query, true), "unknown field");
    let evidence =
        |query, protected, op| query_session("report-wave-evidence", query, protected, op);
    let mut data = json!({"source":SOURCE,"mathlib":MATHLIB,"keys":{(MODULE):INPUT},"physical":{},"deadline_ns":0});
    reject(
        evidence(data.clone(), false, "coordinate"),
        "protected coordinator",
    );
    reject(
        evidence(data.clone(), true, "backfill"),
        "protected coordinator",
    );
    reject(
        evidence(data.clone(), true, "coordinate"),
        "deadline exhausted",
    );
    data["deadline_ns"] = json!(u64::MAX);
    data["source"] = json!(MATHLIB);
    reject(
        evidence(data.clone(), true, "coordinate"),
        "invalid Report wave source",
    );
    data["source"] = json!(SOURCE);
    data["extra"] = json!(true);
    reject(evidence(data.clone(), true, "coordinate"), "unknown field");
    assert!(fs::read(&calls).unwrap().is_empty());
    data.as_object_mut().unwrap().remove("extra");
    reject(
        evidence(data.clone(), true, "coordinate"),
        "module tag differs from its claimed source",
    );
    assert_eq!(fs::read_to_string(&calls).unwrap(), "-c\n");
    // The same process must deliver the retry signal and reach the tag
    // check on the following request. A mismatched tag is terminal.
    for (diagnostic, signal) in [
        (
            "fatal: unable to access 'private-url': The requested URL returned error: 503",
            Some("HTTP 503"),
        ),
        (
            "fatal: unable to access 'private-url': The requested URL returned error: 429",
            Some("HTTP 429"),
        ),
        (
            "fatal: unable to access 'private-url': Recv failure: Connection reset by peer",
            Some("GitHub connection interrupted"),
        ),
        (
            "fatal: unable to access 'private-url': The requested URL returned error: 403",
            None,
        ),
        (
            "error: RPC failed; curl 92 HTTP/2 stream 5 was not closed cleanly: INTERNAL_ERROR (err 2)",
            Some("GitHub connection interrupted"),
        ),
        (
            "fatal: unable to access 'https://github.com/owner/private-url.git/': HTTP/2 stream 1 was not closed cleanly: INTERNAL_ERROR (err 2)",
            Some("GitHub connection interrupted"),
        ),
        (
            "fatal: unable to access 'https://github.com/owner/private-url.git/': HTTP/2 stream 1 was reset\nfatal: HTTP 401 denied",
            None,
        ),
        (
            "error: RPC failed; curl 92 HTTP/2 stream 7 was reset\nfatal: HTTP 403 denied",
            None,
        ),
        ("fatal: The requested URL returned error: 5030", None),
        ("fatal: private-url HTTP 503", Some("HTTP 503")),
        ("remote: secondary rate limit", Some("secondary rate limit")),
        ("fatal: HTTP 403 denied", None),
    ] {
        prepare("");
        fs::write(dir.join("history-error"), diagnostic).unwrap();
        let mut child = command_for("report-wave-evidence")
            .env("INPUT_OPERATION", "coordinate")
            .env("GH_TOKEN", "offline-fixture")
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let mut output = BufReader::new(child.stdout.take().unwrap());
        writeln!(input, "{data}").unwrap();
        if let Some(message) = signal {
            let mut line = String::new();
            output.read_line(&mut line).unwrap();
            assert_eq!(line, format!("{}\n", json!(["read-error", message])));
            writeln!(input, "{data}").unwrap();
        }
        drop(input);
        let status = child.wait_with_output().unwrap();
        assert!(!status.status.success());
        let mut extra = String::new();
        output.read_to_string(&mut extra).unwrap();
        assert!(extra.is_empty());
        let diagnostic = String::from_utf8(status.stderr).unwrap();
        assert!(!diagnostic.contains("private-url"));
        let (failure, trace) = if signal.is_some() {
            ("module tag differs from its claimed source", "-c\n-c\n")
        } else {
            ("module history Git command failed", "-c\n")
        };
        assert!(diagnostic.contains(failure), "{diagnostic}");
        assert_eq!(fs::read_to_string(&calls).unwrap(), trace);
    }
    let command = || command_for(COMMAND);
    let run = |reply: &str, vars: &[(&str, &str)], trace: &str| {
        prepare(reply);
        let mut child = command().envs(vars.iter().copied()).spawn().unwrap();
        let sent = child.stdin.take().unwrap().write_all(b"null\n");
        let output = child.wait_with_output().unwrap();
        if let Err(error) = sent {
            assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
            assert!(!output.status.success(), "{output:?}");
        }
        assert_eq!(fs::read_to_string(&calls).unwrap(), trace, "{output:?}");
        output
    };
    let request =
        || serde_json::from_slice::<Value>(&fs::read(dir.join("request")).unwrap()).unwrap();

    let waiting = run(r#"{"state":"wait"}"#, &[], FOLLOW);
    assert!(
        waiting.status.success() && waiting.stderr.is_empty(),
        "{waiting:?}"
    );
    assert_eq!(waiting.stdout, b"null\n");
    assert_eq!(request(), json!({"preferred_run":null,"session":null}));
    assert_eq!(fs::read_dir(&runner).unwrap().count(), 0);

    reject(
        run(
            r#"{"state":"wait"}"#,
            &[("GITHUB_REF_PROTECTED", "false")],
            "",
        ),
        "protected publisher",
    );
    reject(run(r#"{"state":"reuse"}"#, &[], FOLLOW), RESPONSE_ERROR);

    let session =
        json!({"run":72, "attempt":2, "artifact_id":5, "digest":format!("sha256:{INPUT}")});
    let plan = format!(
        r#"{{"version":"lean-modules-{SOURCE}","targets":{},"source":"{SOURCE}","schema":"lean-module-shards-v1",
             "note":{{"text":"计划𠀀","format":1}},"mathlib_version":"{RELEASE}","mathlib":"{MATHLIB}",
             "kind":"compiler","compiler_dag":{{}}}}"#,
        compiler_targets()
    );
    let replace =
        |plan: &str, id: &Value| format!(r#"{{"state":"replace","session":{id},"plan":{plan}}}"#);
    let accepted = replace(&plan, &session);
    for (field, value) in [
        ("run", json!(0)),
        ("attempt", json!(0)),
        ("artifact_id", json!(0)),
        ("digest", json!(format!("sha256:{}", "A".repeat(64)))),
    ] {
        let mut invalid = session.clone();
        invalid[field] = value;
        reject(run(&replace(&plan, &invalid), &[], FOLLOW), RESPONSE_ERROR);
    }
    let plan_value: Value = serde_json::from_str(&plan).unwrap();
    // Owner metadata must be rejected before any Release lookup on a wrong
    // publisher, stale compiler attempt, mismatched header or target change.
    let reject_owners =
        |plan: &Value, targets: Value, attempt: u64, vars: &[(&str, &str)], expected, trace| {
            prepare("");
            let mut child = command_for("report-ensure-owners")
                .envs(vars.iter().copied())
                .spawn()
                .unwrap();
            let sent = child.stdin.take().unwrap().write_all(
                json!([plan, targets, 12, 71, attempt])
                    .to_string()
                    .as_bytes(),
            );
            let output = child.wait_with_output().unwrap();
            if let Err(error) = sent {
                assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
            }
            reject(output, expected);
            assert_eq!(fs::read_to_string(&calls).unwrap(), trace);
        };
    let targets = || inventory()["targets"].take();
    for vars in [
        ("GITHUB_REF_PROTECTED", "false"),
        ("STRATALINT_CACHE_WRITES", "false"),
        ("STRATALINT_CACHE_REPO", "the-omega-institute/other"),
    ] {
        reject_owners(
            &plan_value,
            targets(),
            1,
            &[vars],
            "protected publisher",
            "",
        );
    }
    reject_owners(
        &plan_value,
        targets(),
        0,
        &[],
        "invalid recorded compiler run or attempt",
        "",
    );
    let wrong = json!({"source": MATHLIB});
    reject_owners(&wrong, targets(), 1, &[], HEADER_ERROR, "");
    reject_owners(
        &plan_value,
        json!({}),
        1,
        &[],
        TARGET_ERROR,
        "rev-parse\nstatus\n",
    );
    let mut owner_plan = plan_value.clone();
    owner_plan["targets"][MODULE]["shard"] = json!("D5.Owner");
    owner_plan["targets"]["D5.Support"]["shard"] = json!("D5.Owner");
    owner_plan["shards"] = json!({"D5.Owner": {"members": [MODULE, "D5.Support"]}});
    reject_owners(
        &owner_plan,
        targets(),
        1,
        &[],
        "invalid GitHub credential",
        "rev-parse\nstatus\ngh auth token --hostname github.com\n",
    );
    for (field, value, trace) in [
        ("kind", json!("report"), FOLLOW),
        ("mathlib", json!(SOURCE), CHECKOUT),
        ("mathlib_version", json!("v4.31.0"), CHECKOUT),
    ] {
        let mut invalid = plan_value.clone();
        invalid[field] = value;
        reject(
            run(&replace(&invalid.to_string(), &session), &[], trace),
            HEADER_ERROR,
        );
    }
    fs::write(&status, " M D5/Support.lean\n").unwrap();
    reject(run(&accepted, &[], CHECKOUT), HEADER_ERROR);
    fs::write(&status, []).unwrap();
    assert_eq!(fs::read_dir(&runner).unwrap().count(), 0);

    // Missing or altered support targets must preserve the previous plan for a clean retry.
    fs::create_dir(staged.parent().unwrap()).unwrap();
    fs::write(&staged, b"previous plan\n").unwrap();
    let mut incomplete = compiler_targets();
    incomplete.as_object_mut().unwrap().remove("D5.Support");
    let mut changed = compiler_targets();
    changed["D5.Support"]["key"] = json!(INPUT);
    for targets in [incomplete, changed] {
        let mut invalid = plan_value.clone();
        invalid["targets"] = targets;
        reject(
            run(&replace(&invalid.to_string(), &session), &[], FULL),
            TARGET_ERROR,
        );
        assert_eq!(fs::read(&staged).unwrap(), b"previous plan\n");
    }
    assert_eq!(fs::read_dir(staged.parent().unwrap()).unwrap().count(), 1);

    {
        prepare(&accepted);
        let probe = tempfile::tempdir_in(&dir).unwrap();
        let mut child = command()
            .env("PARENT_RUN", "71")
            .env(BLOCK_FOLLOW, probe.path())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(b"null\n").unwrap();
        cancel_request(child, probe.path(), Signal::TERM);
        assert_eq!(fs::read_to_string(&calls).unwrap(), FOLLOW);
        assert_eq!(request(), json!({"preferred_run":71,"session":null}));
        assert_eq!(fs::read(&staged).unwrap(), b"previous plan\n");
    }

    // Retry the interrupted follow against the same staged plan.
    prepare(&accepted);
    let mut child = command().env("PARENT_RUN", "71").spawn().unwrap();
    let mut input = child.stdin.take().unwrap();
    let mut output = BufReader::new(child.stdout.take().unwrap());
    assert_eq!(
        tick(&mut input, &mut output),
        json!({"run":72,"attempt":2,"changed":true,"inventory":inventory()})
    );
    assert_eq!(request(), json!({"preferred_run":71,"session":null}));
    assert_eq!(fs::read_to_string(&calls).unwrap(), FULL);

    // Match the historical Python JSON bytes, including the supplementary ideograph.
    let expected = format!(
        concat!(
            r#"{{"compiler_dag":{{}},"kind":"compiler","mathlib":"{0}","mathlib_version":"{1}","#,
            r#""note":{{"format":1,"text":"\u8ba1\u5212\ud840\udc00"}},"schema":"lean-module-shards-v1","source":"{2}","#,
            r#""targets":{{"D5.Support":{{"deps":[],"key":"{3}"}},"D5.\u5f15\u7406":{{"deps":["D5.Support"],"key":"{4}"}}}},"#,
            r#""version":"lean-modules-{2}"}}"#,
            "\n",
        ),
        MATHLIB, RELEASE, SOURCE, SUPPORT, INPUT,
    );
    assert_eq!(fs::read(&staged).unwrap(), expected.as_bytes());
    let file = fs::File::open(&staged).unwrap();
    file.set_modified(UNIX_EPOCH).unwrap();
    let modified = file.metadata().unwrap().modified().unwrap();

    assert_eq!(
        tick(&mut input, &mut output),
        json!({"run":72,"attempt":2,"changed":false})
    );
    drop(input);
    let mut extra = Vec::new();
    output.read_to_end(&mut extra).unwrap();
    let exit = child.wait_with_output().unwrap();
    assert!(exit.status.success() && exit.stderr.is_empty(), "{exit:?}");
    assert!(extra.is_empty(), "{extra:?}");
    assert_eq!(fs::read_to_string(&calls).unwrap(), FULL);
    assert_eq!(fs::read(&staged).unwrap(), expected.as_bytes());
    assert_eq!(fs::metadata(&staged).unwrap().modified().unwrap(), modified);

    fs::write(&staged, b"previous plan\n").unwrap();
    for signal in [Signal::TERM, Signal::INT] {
        prepare(&accepted);
        let probe = tempfile::tempdir_in(&dir).unwrap();
        let mut child = command()
            .env("PARENT_RUN", "71")
            .env(RATE_LIMIT, "1")
            .env(BLOCK_QUOTA, probe.path())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(b"null\n").unwrap();
        cancel_request(child, probe.path(), signal);
        stopped_helper(probe.path());
        assert_eq!(
            fs::read_to_string(&calls).unwrap(),
            format!("{FOLLOW}{QUOTA}")
        );
        assert_eq!(fs::read(&staged).unwrap(), b"previous plan\n");
        fs::remove_file(dir.join("request-before-rate-limit")).unwrap();
    }
    let probe = tempfile::tempdir_in(&dir).unwrap();
    fs::write(probe.path().join("complete"), []).unwrap();
    let recovered = run(
        &accepted,
        &[
            ("PARENT_RUN", "71"),
            (RATE_LIMIT, "1"),
            (BLOCK_QUOTA, probe.path().to_str().unwrap()),
        ],
        &format!("{FOLLOW}{QUOTA}{FULL}"),
    );
    assert!(recovered.status.success(), "{recovered:?}");
    stopped_helper(probe.path());
    assert_eq!(
        recovered.stderr,
        b"GitHub rate limit during Report observation. Resuming in 1s.\n",
    );
    assert_eq!(
        serde_json::from_slice::<Value>(&recovered.stdout).unwrap(),
        json!({"run":72,"attempt":2,"changed":true,"inventory":inventory()}),
    );
    assert_eq!(request(), json!({"preferred_run":71,"session":null}));
    assert_eq!(
        fs::read(dir.join("request-before-rate-limit")).unwrap(),
        fs::read(dir.join("request")).unwrap(),
    );
    assert_eq!(fs::read(&staged).unwrap(), expected.as_bytes());

    // The initial checkout belongs to the compiler session. The coordinator
    // repeats it for every wave and must also reap a blocked Git process.
    for (blocked, suffix, signal, code) in [
        ("rev-parse", "rev-parse\n", Signal::INT, None),
        ("status", "rev-parse\nstatus\n", Signal::TERM, Some(143)),
    ] {
        prepare(&accepted);
        fs::write(&staged, b"old plan\n").unwrap();
        let child = command_for("report-coordinate")
            .env("GITHUB_RUN_ID", "123")
            .env("GITHUB_RUN_ATTEMPT", "1")
            .env("GH_TOKEN", "fixture-token")
            .env("INPUT_OPERATION", "coordinate")
            .env("LEAN_REPORT_WORKERS", "1_0")
            .env(BLOCK_RECHECK, blocked)
            .spawn()
            .unwrap();
        let result = interrupt(child, &dir, signal, code);
        assert_eq!(
            result.stdout,
            format!("Following compiler 72/2 at {SOURCE}.\n").as_bytes()
        );
        let trace = fs::read_to_string(&calls).unwrap();
        assert!(
            trace.ends_with(&format!("compiler-published\n{FULL}{suffix}")),
            "{trace}"
        );
        assert_eq!(fs::read(&staged).unwrap(), expected.as_bytes());
    }
}
