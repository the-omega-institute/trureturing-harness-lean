//! Offline selection and rejection through the installed Report inheritance session.
#![cfg(not(verus_keep_ghost))]

use super::cases::NAME;
use serde_json::{json, Value};
use std::{
    io::{self, Write},
    path::Path,
    process::{Command, Output, Stdio},
};

const REPO: &str = "the-omega-institute/trureturing";
const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const MATHLIB: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
const BOTH: &str = "4fa3d06a58892c5afa378053e0aa783cea333b9012e24e53dd25b1b0534b06a5";

fn run(install: &Path, operation: &str, protected: bool, input: &str) -> Output {
    let dir = tempfile::tempdir().unwrap();
    let mut child = Command::new(install.join(NAME))
        .arg("report-inherit")
        .env_clear()
        .current_dir(dir.path())
        .env("PATH", "")
        .env("TMPDIR", dir.path())
        .env("GITHUB_REPOSITORY", REPO)
        .env("GITHUB_REF", "refs/heads/dev")
        .env("GITHUB_REF_PROTECTED", protected.to_string())
        .env("STRATALINT_CACHE_WRITES", "true")
        .env(
            "GITHUB_WORKFLOW_REF",
            format!("{REPO}/.github/workflows/report-release-publish.yml@refs/heads/dev"),
        )
        .env("GITHUB_EVENT_NAME", "workflow_dispatch")
        .env("SOURCE", SOURCE)
        .env("INPUT_OPERATION", operation)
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
    out
}

fn rejected(out: Output, prefix: &[u8]) {
    assert!(
        out.status.code().is_some_and(|code| code != 0) && !out.stderr.is_empty(),
        "{out:?}"
    );
    assert_eq!(out.stdout, prefix, "{out:?}");
}

fn misses(out: Output) {
    assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
    assert_eq!(out.stdout, b"{}\n{}\n");
}

pub(super) fn installed(install: &Path) {
    // Same two report inputs as the host's promoted group, inherited from an older part.
    let previous = "e".repeat(40);
    let old = "v1.2.3-Before.tar.gz-report";
    let base = json!({
        "schema":"lean-module-shards-v1","kind":"report","mathlib":MATHLIB,
        "source":previous,"version":format!("lean-modules-{previous}-report"),
        "compiler_version":format!("lean-modules-{previous}"),
        "targets":{
            "D5.A":{"key":"1".repeat(64),"shard":"Before","report_inputs":["D5.A"]},
            "D5.B":{"key":"2".repeat(64),"shard":"Before","report_inputs":["D5.B","Reg.Claim"]}
        },
        "shards":{"Before":{
            "version":format!("lean-modules-{}-report-part-3","f".repeat(40)),
            "asset":old,"key":old,"members":["D5.A","D5.B"],"artifact_kind":"report",
            "fingerprint":BOTH,"sha256":"3".repeat(64),"bytes":1024
        }}
    });
    let first = json!({
        "mathlib":MATHLIB,"base":base,"keys":{"D5.A":"1".repeat(64),"D5.B":"2".repeat(64)},
        "group":"D5.A","deadline_ns":u64::MAX,
        "shard":{"asset":"v1.2.3-D5.A.tar.gz-report","key":"v1.2.3-D5.A.tar.gz-report",
                 "artifact_kind":"report","members":["D5.A"],
                 "fingerprint":"1938c382f3a515b91639dbd23416b53c24e130c37cc2c938dfa0402e1f29a034"}
    });
    let next = json!({
        "group":"After","deadline_ns":u64::MAX,
        "shard":{"asset":"v1.2.3-After.tar.gz-report","key":"v1.2.3-After.tar.gz-report",
                 "artifact_kind":"report","members":["D5.A","D5.B"],"fingerprint":BOTH}
    });
    let mut empty = first.clone();
    empty["base"] = Value::Null;
    let cold = format!("{empty}\n{next}\n");
    rejected(run(install, "publish", false, &cold), b"");
    rejected(run(install, "coordinate", true, &cold), b"");
    misses(run(install, "publish", true, &cold));

    // A remains exact but cannot inherit half an archive. The second request needs
    // both inputs, and B's changed key rules out copying the entire archive.
    let mut changed = first.clone();
    changed["keys"]["D5.B"] = json!("9".repeat(64));
    let mut after = next.clone();
    after["shard"]["fingerprint"] =
        json!("ca0c151b68d0db3ece99b6849c89eb979325d5d7e9391659f5a31c3d9dd1585f");
    let retry = format!("{changed}\n{after}\n");
    misses(run(install, "reuse", true, &retry));

    let mut wrong_source = first.clone();
    wrong_source["base"]["source"] = json!(SOURCE);
    rejected(
        run(install, "publish", true, &format!("{wrong_source}\n")),
        b"",
    );

    // The first miss survives a fatal second frame. An ignored session base
    // would turn this invalid digest into another miss.
    let mut corrupt = first.clone();
    corrupt["base"]["shards"]["Before"]["sha256"] = json!("short");
    rejected(
        run(install, "reuse", true, &format!("{corrupt}\n{next}\n")),
        b"{}\n",
    );
    let duplicate = after.to_string().replacen('{', r#"{"group":"After","#, 1);
    rejected(
        run(install, "reuse", true, &format!("{changed}\n{duplicate}\n")),
        b"{}\n",
    );
    misses(run(install, "reuse", true, &retry));
}
