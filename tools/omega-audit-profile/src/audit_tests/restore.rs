use super::*;
use crate::audit_restore::restore;

const LEGACY: &str = "E_CI: unknown field `provenance_workers`, expected other fields\n";

fn protected_request(branches: &[&str]) -> Value {
    json!({
        "repository":"example/project", "repository_id":42, "artifact":"omega-audit-results-v1",
        "branches":branches, "workflow":".github/workflows/ci-current.yml",
        "job":"omega-consumer", "step":"Upload fresh Omega audit records",
        "max_candidates":100, "provenance_workers":4, "timeout_ms":90000,
        "request_timeout_ms":15000, "metadata_bytes":2097152, "archive_bytes":67108864,
        "total_bytes":134217728
    })
}

fn acquired(root: &Path, archives: Value) -> Result<Output> {
    let path = root.join("artifacts-test");
    fs::create_dir(&path)?;
    response(
        0,
        json!({"path":path,"archives":archives,"transferred":100}),
        "",
    )
}

fn combination(root: &Path, input: &Value, batches: Value) -> Result<std::path::PathBuf> {
    assert_eq!(
        *input,
        json!({"batches":batches,"max_records":2048,
            "max_record_bytes":33554432,"max_bytes":134217728})
    );
    let path = root.join("records-final");
    fs::create_dir(&path)?;
    Ok(path)
}

fn empty(root: &Path, input: &Value) -> Result<Output> {
    let path = combination(root, input, json!([]))?;
    response(
        0,
        json!({"path":path,"records":0,"conflicts":0,"first_seen":[],"rejected":[]}),
        "",
    )
}

// All requests share one private workspace inside the chosen cache.
fn check_command<'a>(cache: &Path, program: &str, args: &[&'a str]) -> &'a Path {
    let root = Path::new(*args.last().unwrap());
    assert_eq!(root.parent(), Some(cache));
    assert!(root.is_dir());
    match (program, args) {
        ("chrono-ci", ["protected-artifacts", "--stage-parent", _]) => (),
        ("chrono-cache", ["unpack-zip-records", "--archive", file, "--stage-parent", _]) => {
            assert_eq!(
                Path::new(file).parent().unwrap(),
                root.join("artifacts-test")
            );
        }
        ("chrono-cache", ["combine-record-batches", "--host-root", host, "--stage-parent", _]) => {
            assert_eq!(Path::new(host), root);
        }
        _ => panic!("unexpected command {program} {args:?}"),
    }
    root
}

#[test]
fn branches_follow_the_pr_base_or_push_ref_and_never_include_another_integration() -> Result<()> {
    for (base, head, branches) in [
        (
            Some("integration-omega"),
            "integration-other",
            vec!["dev", "integration-omega"],
        ),
        (Some("dev"), "integration-other", vec!["dev"]),
        (
            Some(""),
            "integration-omega",
            vec!["dev", "integration-omega"],
        ),
        (None, "feature", vec!["dev"]),
    ] {
        let temp = tempfile::tempdir()?;
        let cache = temp.path();
        let mut run = |program: &str, args: &[&str], input: &Value| {
            let root = check_command(cache, program, args);
            match args[0] {
                "protected-artifacts" => {
                    assert_eq!(*input, protected_request(&branches));
                    acquired(root, json!([]))
                }
                "combine-record-batches" => empty(root, input),
                _ => unexpected(program, args, input),
            }
        };
        let mut mock = actions(cache, &mut run);
        if let Some(base) = base {
            mock.vars.insert("GITHUB_BASE_REF", base.into());
        }
        mock.vars.insert("GITHUB_REF_NAME", head.into());
        restore(&mut mock)?;
        assert_eq!(mock.calls, 2);
        assert_eq!(fs::read_dir(cache.join("restored"))?.count(), 0);
        assert_eq!(fs::read_dir(cache.join("overlay-indexes"))?.count(), 0);
    }
    Ok(())
}

#[test]
fn legacy_window_retries_only_the_unsupported_option_once() -> Result<()> {
    for (code, stderr, retry) in [
        (1, LEGACY, true),
        (2, LEGACY, false),
        (1, "protected source refused\n", false),
        (
            1,
            "E_CI: unknown field `branches`, expected other fields\n",
            false,
        ),
    ] {
        let temp = tempfile::tempdir()?;
        let cache = temp.path();
        let mut step = 0;
        let mut run = |program: &str, args: &[&str], input: &Value| {
            step += 1;
            let root = check_command(cache, program, args);
            let mut expected = protected_request(&["dev"]);
            match (step, args[0]) {
                (1, "protected-artifacts") => {
                    assert_eq!(*input, expected);
                    response(code, Value::Null, stderr)
                }
                (2, "protected-artifacts") if retry => {
                    expected
                        .as_object_mut()
                        .unwrap()
                        .remove("provenance_workers");
                    expected["max_candidates"] = json!(12);
                    assert_eq!(*input, expected);
                    acquired(root, json!([]))
                }
                (3, "combine-record-batches") if retry => empty(root, input),
                _ => unexpected(program, args, input),
            }
        };
        let mut mock = actions(cache, &mut run);
        let result = restore(&mut mock);
        if retry {
            result?;
            assert_eq!(mock.calls, 3);
            assert!(mock.stderr.is_empty());
        } else {
            assert!(result.unwrap_err().to_string().contains("chrono-ci exited"));
            assert_eq!(mock.calls, 1);
            assert_eq!(mock.stderr, stderr.as_bytes());
            assert!(mock.reports.is_empty());
            assert_eq!(fs::read_dir(cache)?.count(), 0);
        }
    }
    Ok(())
}

#[test]
fn invalid_component_receipts_and_failed_install_leave_existing_records_intact() -> Result<()> {
    for failure in ["acquire", "combine", "index", "install"] {
        let temp = tempfile::tempdir()?;
        let cache = temp.path();
        fs::create_dir(cache.join("restored"))?;
        let previous = cache.join("restored").join(FIRST);
        fs::write(&previous, "still here")?;
        let mut run = |program: &str, args: &[&str], input: &Value| {
            let root = check_command(cache, program, args);
            match args[0] {
                "protected-artifacts" if failure == "acquire" => response(
                    0,
                    json!({"path":cache.join("artifacts-outside"),"archives":[],"transferred":0}),
                    "",
                ),
                "protected-artifacts" => acquired(root, json!([])),
                "combine-record-batches" if failure == "combine" => {
                    response(1, Value::Null, "cache failed")
                }
                "combine-record-batches" if failure == "index" => {
                    let path = combination(root, input, json!([]))?;
                    response(
                        0,
                        json!({"path":path,"records":0,"conflicts":0,"first_seen":[],
                        "rejected":[{"batch":0,"error":"unexpected"}]}),
                        "",
                    )
                }
                "combine-record-batches" => empty(root, input),
                _ => unexpected(program, args, input),
            }
        };
        let mut mock = actions(cache, &mut run);
        let error = restore(&mut mock).unwrap_err();
        match failure {
            "acquire" => assert!(error.to_string().contains("unexpected staged directory")),
            "combine" => assert!(error.to_string().contains("chrono-cache exited")),
            "index" => assert!(error.to_string().contains("invalid rejected batch index")),
            _ => assert!(error.is::<std::io::Error>()),
        }
        assert_eq!(mock.calls, if failure == "acquire" { 1 } else { 2 });
        assert_eq!(fs::read_to_string(&previous)?, "still here");
        assert_eq!(fs::read_dir(cache)?.count(), 1);
        assert!(!cache.join("overlay-indexes").exists());
    }
    Ok(())
}
