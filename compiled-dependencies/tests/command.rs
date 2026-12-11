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

#[cfg(not(verus_keep_ghost))]
fn invoke(root: &Path, args: &[&str], request: &Value) -> std::process::Output {
    run_request(
        Command::new(env!("CARGO_BIN_EXE_trureturing-compiled-dependencies"))
            .arg(root)
            .args(args),
        request,
    )
}

#[cfg(not(verus_keep_ghost))]
fn run_request(command: &mut Command, request: &Value) -> std::process::Output {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    write!(child.stdin.take().unwrap(), "{request}").unwrap();
    child.wait_with_output().unwrap()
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
        let output = invoke(root, &["--no-build"], &request);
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
        let output = invoke(root, &args, &request);
        assert_eq!(output.status.code(), Some(2));
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["acquisition"]["status"], expected);
        assert_eq!(report["acquisition"]["reader_exit"].as_i64(), reader);
        assert!(report["queries"][0]["external_value_user_count"].is_null());
    }

    let workspace = root.join("Meta/lean-build-workspace");
    fs::create_dir_all(&workspace).unwrap();
    fs::write(workspace.join("mise.toml"), "").unwrap();
    let installed = root.join("pinned runtime");
    fs::create_dir_all(installed.join("managed")).unwrap();
    let assembly = installed.join("managed/StrataLint.Lean.dll");
    fs::write(&assembly, "published assembly").unwrap();

    let mise = root.join("mise");
    fs::write(&mise, "#!/bin/sh\n[ \"$PWD\" = \"$TEST_PROFILE\" ] && [ \"$#\" = 2 ] && [ \"$1\" = where ] && [ \"$2\" = http:trureturing-compiled-judge-runtime ] || exit 3\nprintf '%s\\n' \"$TEST_INSTALL\"\n").unwrap();
    fs::set_permissions(&mise, fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(root.join("tools/scripts/worktree/lean-cache-run.sh"),
        "test \"$STRATALINT_LEAN_PRODUCER_DLL\" = \"$TEST_EXPECTED\" || exit 4\nshift 4\nexec \"$@\"\n").unwrap();
    let path = std::env::join_paths(
        std::iter::once(root.to_owned())
            .chain(std::env::split_paths(&std::env::var_os("PATH").unwrap())),
    )
    .unwrap();
    for supplied in [None, Some(root.join("explicit assembly.dll"))] {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiled-dependencies"));
        cmd.arg(root)
            .env("PATH", &path)
            .env("TEST_PROFILE", workspace.canonicalize().unwrap())
            .env("TEST_INSTALL", &installed)
            .env("TEST_EXPECTED", supplied.as_ref().unwrap_or(&assembly))
            .env_remove("STRATALINT_LEAN_PRODUCER_DLL");
        if let Some(explicit) = supplied {
            cmd.env("STRATALINT_LEAN_PRODUCER_DLL", explicit);
        }
        let output = run_request(&mut cmd, &request);
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["acquisition"]["status"], "built", "{report}");
        assert_eq!(report["acquisition"]["reader_exit"], 0);
    }
}

#[test]
fn malformed_finite_domains_and_an_unavailable_checkout_preserve_the_request_contract() {
    let temporary = tempfile::tempdir().unwrap();
    let missing = temporary.path().join("absent checkout");
    let valid = json!({"revision":"a".repeat(40), "domain":{"modules":["A"],"complete":true}, "targets":["seed"]});

    let output = invoke(&missing, &[], &valid);
    assert_eq!(output.status.code(), Some(2));
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["acquisition"]["status"], "runtime_unavailable");
    assert_eq!(report["queries"][0]["target"], "seed");
    assert!(report["queries"][0]["external_value_user_count"].is_null());

    let mut invalid = Vec::new();
    for field in ["revision", "domain", "targets"] {
        let mut request = valid.clone();
        request.as_object_mut().unwrap().remove(field);
        invalid.push((request, "REQUEST_FIELDS"));
    }
    for modules in [
        json!([]),
        json!(["../bad"]),
        json!(["A", "A"]),
        json!(["bad module"]),
    ] {
        let mut request = valid.clone();
        request["domain"]["modules"] = modules;
        invalid.push((request, "MODULES"));
    }
    let mut request = valid;
    request["domain"]["complete"] = json!("yes");
    invalid.push((request, "DOMAIN_COMPLETE"));
    for (request, subject) in invalid {
        let output = invoke(&missing, &[], &request);
        assert_eq!(output.status.code(), Some(2));
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["complete"], false);
        assert_eq!(report["gaps"][0]["code"], "INVALID_REQUEST");
        assert!(
            report["gaps"][0]["subject"]
                .as_str()
                .unwrap()
                .starts_with(subject)
        );
    }
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn downstream_suite() -> &'static [u8] {
    include_bytes!("downstream.py")
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn downstream_protocol_cases_run_against_the_current_binary() {
    let package = tempfile::tempdir().unwrap();
    let runner = package
        .path()
        .join("trureturing-compiled-dependencies-test");
    std::fs::write(&runner, downstream_suite()).unwrap();
    std::os::unix::fs::symlink(
        env!("CARGO_BIN_EXE_trureturing-compiled-dependencies"),
        package.path().join("trureturing-compiled-dependencies"),
    )
    .unwrap();
    let status = Command::new("python3")
        .args(["-B", "-I"])
        .arg(runner)
        .current_dir(package.path())
        .status()
        .unwrap();
    assert!(status.success());
}
