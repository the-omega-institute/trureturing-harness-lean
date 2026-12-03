#![allow(unexpected_cfgs)]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
/// A successful build can produce observations even when the caller has supplied a partial domain.
fn fresh_reader_on_a_partial_domain(users: usize) {
    let readable = crate::admission::can_run_reader(true, true, false);
    let count = crate::admission::exact_count(false, readable, 0, users);
    let code = crate::report_exit(count.is_some());
    assert(readable && count.is_none() && code == 2);
}
}

#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::io::Write;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, Stdio};

#[cfg(not(verus_keep_ghost))]
fn git(root: &Path, args: &[&str]) -> String {
    let run = Command::new("git")
        .current_dir(root)
        .args(args)
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
    String::from_utf8(run.stdout).unwrap().trim().to_owned()
}

#[test]
fn missing_revision_artifacts_and_rejected_arguments_are_observable_through_the_cli() {
    let checkout = tempfile::tempdir().unwrap();
    let root = checkout.path();
    git(root, &["init", "-q"]);
    git(
        root,
        &[
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "--allow-empty",
            "-qm",
            "fixture",
        ],
    );
    let revision = git(root, &["rev-parse", "HEAD"]);
    let input = json!({"revision":revision,"domain":{"complete":true,"modules":["Module"]},"targets":["Module.value"]});
    for (mut request, expected) in [
        (input.clone(), "missing_artifacts"),
        (input.clone(), "revision_mismatch"),
        (input, "INVALID_REQUEST"),
    ] {
        if expected == "revision_mismatch" {
            request["revision"] = json!("0".repeat(40));
        }
        if expected == "INVALID_REQUEST" {
            request["domain"]["modules"] = json!(["../bad"]);
        }
        let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-compiled-dependencies"))
            .arg(root)
            .arg("--no-build")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(request.to_string().as_bytes())
            .unwrap();
        let output = child.wait_with_output().unwrap();
        assert_eq!(output.status.code(), Some(2));
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        if expected == "INVALID_REQUEST" {
            assert_eq!(report["gaps"][0]["code"], expected);
        } else {
            assert_eq!(report["acquisition"]["status"], expected);
            assert!(report["queries"][0]["external_value_user_count"].is_null());
        }
    }
}

#[test]
fn fresh_build_reads_without_a_restore_stamp_and_no_build_remains_partial() {
    use std::{fs, os::unix::fs::PermissionsExt};

    let checkout = tempfile::tempdir().unwrap();
    let root = checkout.path();
    let executable = root.join(".lake/build/lean-inspector/producer/bin/dependencyReadout");
    fs::create_dir_all(executable.parent().unwrap()).unwrap();
    fs::write(
        &executable,
        "#!/bin/sh\nprintf '{\"modules\":[]}' > \"$2\"\n",
    )
    .unwrap();
    fs::set_permissions(&executable, fs::Permissions::from_mode(0o755)).unwrap();
    fs::create_dir_all(root.join("tools/scripts/worktree")).unwrap();
    fs::write(
        root.join("Makefile"),
        "lean:\n\t@test -f .lake/build/lean-inspector/producer/bin/dependencyReadout\n",
    )
    .unwrap();
    // Simulate only the cache owner's Lake invocation; the regression is in
    // deciding whether to start it after the successful build.
    fs::write(
        root.join("tools/scripts/worktree/lean-cache-run.sh"),
        "shift 4\nexec \"$@\"\n",
    )
    .unwrap();
    fs::write(root.join(".gitignore"), ".lake/\n").unwrap();
    git(root, &["init", "-q"]);
    git(root, &["add", "."]);
    git(
        root,
        &[
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            "fixture",
        ],
    );
    let request = json!({"revision":git(root,&["rev-parse","HEAD"]), "domain":{"modules":["Module"],"complete":true}, "targets":["Module.value"]});
    for (args, expected, reader) in [
        (vec![], "built", Some(0)),
        (vec!["--no-build"], "missing_artifacts", None),
    ] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-compiled-dependencies"))
            .arg(root)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        write!(child.stdin.take().unwrap(), "{request}").unwrap();
        let output = child.wait_with_output().unwrap();
        assert_eq!(output.status.code(), Some(2));
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["acquisition"]["status"], expected);
        assert_eq!(report["acquisition"]["reader_exit"].as_i64(), reader);
        assert!(report["queries"][0]["external_value_user_count"].is_null());
    }
}
