//! Check the installed parent reader's admission boundary before any GitHub request.
#![cfg(not(verus_keep_ghost))]

use super::cases::NAME;
use serde_json::json;
use std::{
    io::{self, Write},
    net::{Ipv4Addr, TcpListener},
    path::Path,
    process::{Command, Output, Stdio},
};

const REPO: &str = "the-omega-institute/trureturing";
const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

fn run(install: &Path, role: &str, overrides: &[(&str, &str)], input: &str) -> Output {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let proxy = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    proxy.set_nonblocking(true).unwrap();
    let mut child = Command::new(install.join(NAME))
        .arg("report-worker-parent")
        .env_clear()
        .current_dir(&root)
        .env("PATH", &root)
        .env("TMPDIR", &root)
        .env(
            "HTTPS_PROXY",
            format!("http://{}", proxy.local_addr().unwrap()),
        )
        .env("GH_TOKEN", "offline-worker-parent-fixture")
        .env("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS", "1")
        .env("GITHUB_REPOSITORY", REPO)
        .env("GITHUB_REF", "refs/heads/dev")
        .env("GITHUB_REF_PROTECTED", "true")
        .env("STRATALINT_CACHE_WRITES", "true")
        .env(
            "GITHUB_WORKFLOW_REF",
            format!("{REPO}/.github/workflows/report-release-publish.yml@refs/heads/dev"),
        )
        .env("GITHUB_EVENT_NAME", "workflow_dispatch")
        .env("INPUT_OPERATION", role)
        .env("SOURCE", SOURCE)
        .env("PARENT_RUN", "71")
        .env("PARENT_ATTEMPT", "2")
        .envs(overrides.iter().copied())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let sent = child.stdin.take().unwrap().write_all(input.as_bytes());
    let out = child.wait_with_output().unwrap();
    if let Err(error) = sent {
        assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
        assert!(!out.status.success(), "{out:?}");
    }
    assert!(
        matches!(proxy.accept(), Err(error) if error.kind() == io::ErrorKind::WouldBlock),
        "{role} {overrides:?} {input}: unexpected parent or Release connection: {out:?}"
    );
    assert!(
        out.stdout.is_empty(),
        "{role} {overrides:?} {input}: {out:?}"
    );
    out
}

fn reject(install: &Path, role: &str, overrides: &[(&str, &str)], input: &str) {
    let out = run(install, role, overrides, input);
    assert!(
        out.status.code().is_some_and(|code| code != 0) && !out.stderr.is_empty(),
        "{role} {overrides:?} {input}: {out:?}"
    );
}

pub(super) fn check(install: &Path) {
    let request = json!({
        "deadline_ns": u64::MAX, "version": format!("lean-modules-{SOURCE}"),
        "run": 71, "attempt": 2, "recheck": null
    });
    let line = format!("{request}\n");
    for role in ["publish", "reuse"] {
        let out = run(install, role, &[], "");
        assert!(
            out.status.success() && out.stderr.is_empty(),
            "{role}: {out:?}"
        );
    }
    for role in ["coordinate", "backfill", "finalize-lane", ""] {
        reject(install, role, &[], &line);
    }
    for change in [
        ("GITHUB_REPOSITORY", "other/repository"),
        ("GITHUB_REF", "refs/heads/topic"),
        ("GITHUB_REF_PROTECTED", "false"),
        ("STRATALINT_CACHE_WRITES", "false"),
        ("GITHUB_WORKFLOW_REF", "other/workflow@refs/heads/dev"),
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("SOURCE", "bad-source"),
        ("PARENT_RUN", ""),
        ("PARENT_ATTEMPT", "invalid"),
    ] {
        reject(install, "publish", &[change], &line);
    }

    for (key, value) in [
        ("run", json!(72)),
        ("attempt", json!(3)),
        ("run", json!("71")),
        ("attempt", json!(true)),
        ("version", json!(format!("lean-modules-{SOURCE}-report"))),
        ("version", json!(format!("lean-modules-{}", "b".repeat(40)))),
        ("recheck", json!("")),
        ("recheck", json!("success")),
        ("recheck", json!("published")),
        ("recheck", json!(false)),
        ("extra", json!(null)),
    ] {
        let mut bad = request.clone();
        bad[key] = value;
        reject(install, "publish", &[], &format!("{bad}\n"));
    }
    for (key, variable) in [("run", "PARENT_RUN"), ("attempt", "PARENT_ATTEMPT")] {
        let mut zero = request.clone();
        zero[key] = json!(0);
        reject(install, "publish", &[(variable, "0")], &format!("{zero}\n"));
    }
    let mut recheck = request.clone();
    recheck["recheck"] = json!("cancelled");
    reject(install, "reuse", &[], &format!("{recheck}\n"));

    let mut missing = request.clone();
    missing.as_object_mut().unwrap().remove("recheck");
    for invalid in [
        "[]\n".to_owned(),
        format!("{missing}\n"),
        line.replacen('{', r#"{"attempt":2,"#, 1),
        line.replacen('{', r#"{"recheck":"failure","#, 1),
        format!("{request}{request}\n"),
    ] {
        reject(install, "publish", &[], &invalid);
    }

    // Both the initial observation and the inventory recheck spend the caller's budget.
    for (role, mut query) in [
        ("reuse", request.clone()),
        ("publish", request),
        ("publish", recheck),
    ] {
        query["deadline_ns"] = json!(0);
        let out = run(install, role, &[], &format!("{query}\n{line}"));
        assert!(out.status.code().is_some_and(|code| code != 0), "{out:?}");
        let error = String::from_utf8(out.stderr).unwrap();
        assert!(error.contains("deadline"), "{role} {query}: {error}");
    }
}
