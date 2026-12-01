use serde_json::{Value, json};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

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
