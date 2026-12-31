//! Exercise checkout validation through the installed publisher.
#![cfg(not(verus_keep_ghost))]

use super::cases::NAME;
use serde_json::{json, Value};
use std::env;
use std::fs;
use std::io::{self, Write};
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::{Command, Stdio};

const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const MATHLIB: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
const RELEASE: &str = "v4.31.0-rc.1";
const SOURCE_ERROR: &str = "report checkout differs from its pinned source";
const PLAN_ERROR: &str = "compiler plan differs from the report checkout";
const TARGET_ERROR: &str = "compiler target inputs differ from the report checkout";
const PUBLICATION_GIT: &str = "rev-parse\nstatus\n";

fn check(install: &Path, root: &Path, request: Value, error: Option<&str>, git: &str) {
    let calls = root.join("calls");
    fs::write(&calls, []).unwrap();
    let mut child = Command::new(install.join(NAME))
        .arg("report-checkout")
        .env_clear()
        .env("PATH", root)
        .env("TMPDIR", root)
        .env("GIT_NO_LAZY_FETCH", "1")
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let sent = child
        .stdin
        .take()
        .unwrap()
        .write_all(request.to_string().as_bytes());
    let output = child.wait_with_output().unwrap();
    if let Err(failure) = sent {
        assert_eq!(failure.kind(), io::ErrorKind::BrokenPipe, "{request}");
        assert!(!output.status.success(), "{request}: {output:?}");
    }
    if let Some(expected) = error {
        assert!(
            output.status.code().is_some_and(|code| code != 0) && output.stdout.is_empty(),
            "{request}: {output:?}"
        );
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        assert!(stderr.contains(expected), "{request}: {stderr}");
        for diagnostic in [SOURCE_ERROR, PLAN_ERROR, TARGET_ERROR] {
            if diagnostic != expected {
                assert!(!stderr.contains(diagnostic), "{request}: {stderr}");
            }
        }
    } else {
        assert!(
            output.status.success() && output.stderr.is_empty(),
            "{request}: {output:?}"
        );
        assert_eq!(
            serde_json::from_slice::<Value>(&output.stdout).unwrap(),
            Value::Bool(true),
            "{request}"
        );
    }
    assert_eq!(fs::read_to_string(calls).unwrap(), git, "{request}");
}

fn plans(install: &Path, root: &Path, checkout: &Path) {
    let manifest = checkout.join("lake-manifest.json");
    let pinned = json!({"packages":[{"name":"mathlib","rev":MATHLIB,"inputRev":RELEASE}]});
    fs::write(&manifest, pinned.to_string()).unwrap();
    // Early plans provide these pins without a compiler DAG.
    let header = json!({
        "schema":"lean-module-shards-v1",
        "kind":"compiler",
        "source":SOURCE,
        "version":format!("lean-modules-{SOURCE}"),
        "mathlib":MATHLIB,
        "mathlib_version":RELEASE
    });
    let plan = |source: &Value, header: &Value, error, git| {
        check(
            install,
            root,
            json!(["plan", checkout, source, header]),
            error,
            git,
        );
    };
    let source = json!(SOURCE);
    plan(&source, &header, None, PUBLICATION_GIT);

    for file in ["A.lean", "new.lean"] {
        let dirty = checkout.join(file);
        fs::write(&dirty, []).unwrap();
        plan(&source, &header, Some(PLAN_ERROR), PUBLICATION_GIT);
        fs::remove_file(dirty).unwrap();
        plan(&source, &header, None, PUBLICATION_GIT);
    }
    let status_failure = root.join("status");
    fs::write(&status_failure, []).unwrap();
    plan(&source, &header, Some(PLAN_ERROR), PUBLICATION_GIT);
    fs::remove_file(status_failure).unwrap();
    plan(&source, &header, None, PUBLICATION_GIT);

    let mut unprotected = header.clone();
    unprotected["source"] = json!(MATHLIB);
    unprotected["version"] = json!(format!("lean-modules-{MATHLIB}"));
    plan(
        &json!(MATHLIB),
        &unprotected,
        Some(PLAN_ERROR),
        PUBLICATION_GIT,
    );

    for (field, wrong) in [("rev", SOURCE), ("inputRev", "v4.31.0")] {
        let mut changed = pinned.clone();
        changed["packages"][0][field] = json!(wrong);
        fs::write(&manifest, changed.to_string()).unwrap();
        plan(&source, &header, Some(PLAN_ERROR), PUBLICATION_GIT);
        fs::write(&manifest, pinned.to_string()).unwrap();
        plan(&source, &header, None, PUBLICATION_GIT);
    }

    let mut wrong_schema = header.clone();
    wrong_schema["schema"] = json!("lean-module-shards-v0");
    for invalid in [
        Value::Null,
        json!(42),
        json!("a".repeat(39)),
        json!(format!("{SOURCE}\n")),
        json!(SOURCE.to_ascii_uppercase()),
        json!("g".repeat(40)),
    ] {
        plan(&invalid, &wrong_schema, Some(SOURCE_ERROR), "");
    }
    for (field, invalid) in [
        ("schema", wrong_schema["schema"].clone()),
        ("kind", json!("report")),
        ("source", json!(MATHLIB)),
        ("version", json!(format!("lean-modules-{SOURCE}-report"))),
        ("mathlib", Value::Null),
        ("mathlib_version", Value::Null),
    ] {
        let mut wrong = header.clone();
        wrong[field] = invalid;
        plan(&source, &wrong, Some(PLAN_ERROR), "");

        let mut missing = header.clone();
        missing.as_object_mut().unwrap().remove(field);
        plan(&source, &missing, Some(PLAN_ERROR), "");
    }
    plan(&source, &header, None, PUBLICATION_GIT);
}

fn targets(install: &Path, root: &Path) {
    let [compiler_a, report_a, b, compiler_c, report_c] =
        ["1", "2", "3", "4", "5"].map(|digit| digit.repeat(64));
    let compiler = json!({
        "D5.A":{"key":compiler_a,"deps":[],"extension":"compiler"},
        "D5.B":{"key":b,"deps":[]},
        "D5.C":{"key":compiler_c,"deps":["D5.A","D5.B"]}
    });
    let checkout = json!({
        "D5.A":{"key":report_a,"compiler_input":compiler_a,"deps":[],"extension":"checkout"},
        "D5.B":{"key":b,"deps":[]},
        "D5.C":{"key":report_c,"compiler_input":compiler_c,"deps":["D5.A","D5.B"]}
    });
    let compare = |compiler: &Value, checkout: &Value, error| {
        check(
            install,
            root,
            json!(["targets", compiler, checkout]),
            error,
            "",
        );
    };
    compare(&json!({}), &json!({}), None);
    compare(&compiler, &checkout, None);

    let mut omitted = compiler.clone();
    omitted.as_object_mut().unwrap().remove("D5.C");
    compare(&omitted, &checkout, Some(TARGET_ERROR));
    let mut extra = compiler.clone();
    extra["Reg.Extra"] = json!({"key":b,"deps":[]});
    compare(&extra, &checkout, Some(TARGET_ERROR));

    let mut reordered = checkout.clone();
    reordered["D5.C"]["deps"] = json!(["D5.B", "D5.A"]);
    compare(&compiler, &reordered, Some(TARGET_ERROR));
    let mut matching = compiler.clone();
    matching["D5.C"]["deps"] = reordered["D5.C"]["deps"].clone();
    compare(&matching, &reordered, None);

    let mut null_input = checkout.clone();
    null_input["D5.B"]["compiler_input"] = Value::Null;
    compare(&compiler, &null_input, Some(TARGET_ERROR));
    for field in ["key", "deps"] {
        let mut missing = compiler.clone();
        missing["D5.A"].as_object_mut().unwrap().remove(field);
        compare(&missing, &checkout, Some(TARGET_ERROR));

        let mut missing = checkout.clone();
        missing["D5.A"].as_object_mut().unwrap().remove(field);
        compare(&compiler, &missing, Some(TARGET_ERROR));
    }

    let mut legacy = checkout.clone();
    legacy["D5.A"]
        .as_object_mut()
        .unwrap()
        .remove("compiler_input");
    compare(&compiler, &legacy, Some(TARGET_ERROR));
    legacy["D5.A"]["key"] = compiler["D5.A"]["key"].clone();
    compare(&compiler, &legacy, None);
    compare(&compiler, &checkout, None);
}

pub(super) fn installed(install: &std::path::Path) {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let checkout = root.join("checkout");
    fs::create_dir(&checkout).unwrap();
    // The test executable's existing Git mock uses TMPDIR/checkout and TMPDIR/calls.
    symlink(env::current_exe().unwrap(), root.join("git")).unwrap();
    plans(install, &root, &checkout);
    targets(install, &root);
}
