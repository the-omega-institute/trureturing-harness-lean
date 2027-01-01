//! Exercise the installed baseline reader with an empty Git publication history.
#![cfg(not(verus_keep_ghost))]

use super::cases::NAME;
use serde_json::{json, Value};
use std::{
    env, fs,
    io::{self, Write},
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
};

pub(super) const MOCK: &str = "REPORT_WORKER_BASELINE_TEST_FIXTURE";
const COMMAND: &str = "report-worker-baseline";
const REPO: &str = "the-omega-institute/trureturing";
const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const MATHLIB: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
const TOKEN: &str = "offline-baseline-fixture";

pub(super) fn mock(tool: &str, args: &[String]) {
    let log = PathBuf::from(env::var_os(MOCK).unwrap());
    let mut calls = fs::OpenOptions::new().append(true).open(log).unwrap();
    writeln!(calls, "{}", json!([tool, args])).unwrap();

    assert_eq!(env::var("GH_TOKEN").unwrap(), TOKEN);
    // Empty stdout is a successful listing with no eligible publication tags.
}

fn run(install: &Path, role: &str, protected: bool, source: &str, input: &str) -> (Output, usize) {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let bin = root.join("bin");
    fs::create_dir(&bin).unwrap();
    symlink(env::current_exe().unwrap(), bin.join("git")).unwrap();
    let trace = root.join("calls");
    fs::write(&trace, []).unwrap();

    let mut child = Command::new(install.join(NAME))
        .arg(COMMAND)
        .env_clear()
        .current_dir(&root)
        .env("PATH", &bin)
        .env("TMPDIR", &root)
        .env(MOCK, &trace)
        .env("GH_TOKEN", TOKEN)
        .env("GITHUB_REPOSITORY", REPO)
        .env("GITHUB_REF", "refs/heads/dev")
        .env("GITHUB_REF_PROTECTED", protected.to_string())
        .env("STRATALINT_CACHE_WRITES", "true")
        .env(
            "GITHUB_WORKFLOW_REF",
            format!("{REPO}/.github/workflows/report-release-publish.yml@refs/heads/dev"),
        )
        .env("GITHUB_EVENT_NAME", "workflow_dispatch")
        .env("SOURCE", source)
        .env("INPUT_OPERATION", role)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let sent = child.stdin.take().unwrap().write_all(input.as_bytes());
    let output = child.wait_with_output().unwrap();
    if let Err(error) = sent {
        assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
        assert!(!output.status.success(), "{output:?}");
    }
    let trace = fs::read_to_string(trace).unwrap();
    let expected = json!([
        "git",
        [
            "-c",
            "protocol.version=2",
            "ls-remote",
            "--tags",
            format!("https://github.com/{REPO}.git"),
            "refs/tags/lean-modules-*"
        ]
    ]);
    for call in trace.lines() {
        let actual: Value = serde_json::from_str(call).unwrap();
        assert_eq!(actual, expected, "{input}: {output:?}");
    }
    (output, trace.lines().count())
}

fn miss(install: &Path, role: &str, request: &Value) {
    let (output, calls) = run(install, role, true, SOURCE, &request.to_string());
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "{role} {request}: {output:?}"
    );
    assert_eq!(output.stdout, b"{}\n");
    assert_eq!(calls, 2, "{role} {request}");
}

fn reject(
    install: &Path,
    role: &str,
    protected: bool,
    source: &str,
    input: &str,
    expected_calls: usize,
) -> i32 {
    let (output, calls) = run(install, role, protected, source, input);
    assert!(
        output.status.code().is_some_and(|code| code != 0)
            && output.stdout.is_empty()
            && !output.stderr.is_empty(),
        "{role} {input}: {output:?}"
    );
    assert_eq!(calls, expected_calls, "{role} {input}: {output:?}");
    output.status.code().unwrap()
}

pub(super) fn installed(install: &Path) {
    let paired = json!({
        "mode":"paired","mathlib":MATHLIB,"keys":[],
        "report_deadline_ns":u64::MAX,"compiler_deadline_ns":u64::MAX
    });
    let mut seed = paired.clone();
    seed["mode"] = json!("seed");
    seed["keys"] = json!([["D5.B", "2".repeat(64)], ["D5.A", "1".repeat(64)]]);
    for role in ["publish", "reuse"] {
        miss(install, role, &paired);
        miss(install, role, &seed);
    }

    let mut legacy = paired.clone();
    legacy["mode"] = json!("legacy");
    let legacy_input = legacy.to_string();
    let paired_input = paired.to_string();
    assert_eq!(
        reject(install, "publish", false, SOURCE, &paired_input, 0),
        1
    );
    assert_eq!(
        reject(install, "publish", true, "bad-source", &paired_input, 0),
        1
    );
    assert_eq!(
        reject(install, "coordinate", true, SOURCE, &paired_input, 0),
        1
    );
    for role in ["publish", "reuse"] {
        assert_eq!(reject(install, role, true, SOURCE, &legacy_input, 0), 1);
    }

    let mut expired = paired.clone();
    expired["report_deadline_ns"] = json!(0);
    assert_eq!(
        reject(install, "publish", true, SOURCE, &expired.to_string(), 0),
        3
    );
    expired = paired.clone();
    expired["compiler_deadline_ns"] = json!(0);
    // The Report miss is observed before the compiler history is needed.
    assert_eq!(
        reject(install, "reuse", true, SOURCE, &expired.to_string(), 1),
        3
    );

    let duplicate = seed.to_string().replacen('{', r#"{"mode":"seed","#, 1);
    assert_eq!(reject(install, "publish", true, SOURCE, &duplicate, 0), 1);
    let two_requests = format!("{paired_input}\n{paired_input}");
    assert_eq!(reject(install, "reuse", true, SOURCE, &two_requests, 0), 1);

    for (request, field, invalid) in [
        (&paired, "mode", json!("unknown")),
        (&paired, "keys", seed["keys"].clone()),
        (&seed, "keys", json!([])),
        (&seed, "keys", json!([seed["keys"][0], seed["keys"][0]])),
        (&seed, "keys", json!([["D5.B", "short"]])),
    ] {
        let mut rejected = request.clone();
        rejected[field] = invalid;
        assert_eq!(
            reject(install, "publish", true, SOURCE, &rejected.to_string(), 0),
            1
        );
    }
    miss(install, "reuse", &seed);
}
