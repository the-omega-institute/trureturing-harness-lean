//! Exercise the production adapters with isolated Actions inputs and no child processes.
use crate::{audit_io::AuditIo, upload, Result};
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    ffi::OsString,
    fs,
    os::unix::{fs::symlink, process::ExitStatusExt},
    path::Path,
    process::{Command, ExitStatus, Output},
};

const FIRST: &str = "1111111111111111111111111111111111111111111111111111111111111111.json";
const SECOND: &str = "2222222222222222222222222222222222222222222222222222222222222222.json";
const INDEX: &str = r#"{"shards":[]}"#;
const HASH: &str = "c5f2fcebd4615ffcb2c6402e575a10b762b533a595c1303a60e766de25730320";
const PRODUCER: &str = r#"{"repository_id": 42, "run_id": 1, "attempt": 2, "sha": "1111111111111111111111111111111111111111", "branch": "dev"}"#;

type Run<'a> = dyn FnMut(&str, &[&str], &Value) -> Result<Output> + 'a;

struct Mock<'a> {
    vars: BTreeMap<&'static str, OsString>,
    run: &'a mut Run<'a>,
    calls: usize,
    stderr: Vec<u8>,
    reports: Vec<String>,
}

impl AuditIo for Mock<'_> {
    fn var_os(&self, key: &str) -> Option<OsString> {
        self.vars.get(key).cloned()
    }

    fn invoke(&mut self, command: &mut Command, request: &Value) -> Result<Output> {
        self.calls += 1;
        let args: Vec<_> = command
            .get_args()
            .map(|arg| arg.to_str().unwrap())
            .collect();
        (self.run)(command.get_program().to_str().unwrap(), &args, request)
    }

    fn forward_error(&mut self, bytes: &[u8]) -> std::io::Result<()> {
        self.stderr.extend_from_slice(bytes);
        Ok(())
    }

    fn report(&mut self, message: std::fmt::Arguments<'_>) {
        self.reports.push(message.to_string());
    }
}

fn actions<'a>(root: &Path, run: &'a mut Run<'a>) -> Mock<'a> {
    Mock {
        vars: BTreeMap::from([
            ("OMEGA_AUDIT_CACHE", root.into()),
            ("GITHUB_OUTPUT", root.join("output").into()),
            ("GITHUB_EVENT_NAME", "push".into()),
            ("GITHUB_REF_PROTECTED", "true".into()),
            ("GITHUB_REF_TYPE", "branch".into()),
            ("GITHUB_REF_NAME", "dev".into()),
            ("GITHUB_REPOSITORY", "example/project".into()),
            ("GITHUB_REPOSITORY_ID", "42".into()),
            ("GITHUB_RUN_ID", "1".into()),
            ("GITHUB_RUN_ATTEMPT", "2".into()),
            ("GITHUB_SHA", "1".repeat(40).into()),
        ]),
        run,
        calls: 0,
        stderr: Vec::new(),
        reports: Vec::new(),
    }
}

fn response(code: i32, stdout: Value, stderr: &str) -> Result<Output> {
    Ok(Output {
        status: ExitStatus::from_raw(code << 8),
        stdout: serde_json::to_vec(&stdout)?,
        stderr: stderr.as_bytes().to_vec(),
    })
}

fn unexpected(program: &str, args: &[&str], _: &Value) -> Result<Output> {
    panic!("unexpected command: {program} {args:?}")
}

fn stage_request(
    program: &str,
    args: &[&str],
    root: &Path,
    parent: &Path,
    input: &Value,
    records: Value,
) {
    assert_eq!(program, "chrono-cache");
    assert_eq!(
        args,
        [
            "stage-records",
            "--host-root",
            root.to_str().unwrap(),
            "--stage-parent",
            parent.to_str().unwrap()
        ]
    );
    let mut expected = json!({"records":records,"max_records":2048,
        "max_bytes":134217728,"max_record_bytes":33554432});
    let mut actual = input.clone();
    // Directory iteration order is platform dependent. Retain multiplicity.
    for value in [&mut expected, &mut actual] {
        value["records"]
            .as_array_mut()
            .unwrap()
            .sort_by_key(|r| r["path"].to_string());
    }
    assert_eq!(actual, expected);
}

fn published(root: &Path, stage: &Path, expected: &str) {
    assert_eq!(
        fs::read_to_string(root.join("output")).unwrap(),
        format!("previous=ok\npath={}\n", stage.display())
    );
    assert_eq!(
        fs::read(stage.join("producer.json")).unwrap(),
        expected.as_bytes()
    );
}

#[test]
fn unauthorized_refs_skip_workers_and_collection_before_reading_identity_or_parts() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    fs::create_dir(root.join("produced"))?;
    fs::write(root.join("produced/invalid.json"), "bad")?;
    fs::create_dir_all(root.join("parts/a/audit"))?;
    for (key, value) in [
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("GITHUB_REF_PROTECTED", "false"),
        ("GITHUB_REF_TYPE", "tag"),
        ("GITHUB_REF_NAME", "feature"),
    ] {
        let mut deny = unexpected;
        let mut mock = actions(root, &mut deny);
        mock.vars.insert(key, value.into());
        mock.vars.remove("GITHUB_SHA");
        upload::prepare(&mut mock)?;
        upload::collect(&mut mock, &root.join("parts"))?;
        assert!(!root.join("output").exists());
    }
    Ok(())
}

#[test]
fn restored_only_is_not_republished_and_fresh_records_preserve_output() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    fs::create_dir(root.join("restored"))?;
    fs::write(root.join("restored").join(FIRST), "previous")?;
    fs::create_dir(root.join("produced"))?;
    upload::prepare(&mut actions(root, &mut unexpected))?;
    assert!(!root.join("output").exists());

    fs::write(root.join("output"), "previous=ok\n")?;
    fs::write(root.join("produced").join(SECOND), "fresh")?;
    let stage = root.join("upload-new");
    let mut run = |program: &str, args: &[&str], input: &Value| {
        stage_request(
            program,
            args,
            root,
            root,
            input,
            json!([{"path":format!("produced/{SECOND}")}]),
        );
        fs::create_dir(&stage)?;
        fs::copy(root.join("produced").join(SECOND), stage.join(SECOND))?;
        response(0, json!({"path":stage,"records":1,"bytes":5}), "")
    };
    let mut mock = actions(root, &mut run);
    upload::prepare(&mut mock)?;
    assert_eq!(mock.calls, 1);
    published(root, &stage, PRODUCER);
    assert_eq!(fs::read(stage.join(SECOND))?, b"fresh");
    assert_eq!(fs::read_dir(stage)?.count(), 2);
    Ok(())
}

#[test]
fn index_alone_publishes_its_address_and_python_compatible_identity() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let index = format!("compiler-{HASH}.json");
    fs::write(root.join(&index), INDEX)?;
    fs::write(root.join("output"), "previous=ok\n")?;
    let stage = root.join("upload-index");
    let mut run = |program: &str, args: &[&str], input: &Value| {
        stage_request(
            program,
            args,
            root,
            root,
            input,
            json!([{"path":index,"sha256":HASH}]),
        );
        fs::create_dir(&stage)?;
        fs::copy(root.join(&index), stage.join(&index))?;
        response(0, json!({"path":stage,"records":1,"bytes":INDEX.len()}), "")
    };
    let mut mock = actions(root, &mut run);
    mock.vars
        .insert("GITHUB_REF_NAME", "integration-检验".into());
    upload::prepare(&mut mock)?;
    assert_eq!(mock.calls, 1);
    published(
        root,
        &stage,
        &PRODUCER.replace("dev", r"integration-\u68c0\u9a8c"),
    );
    assert_eq!(fs::read(stage.join(index))?, INDEX.as_bytes());
    Ok(())
}

#[test]
fn malformed_addresses_fail_before_staging() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    fs::create_dir(root.join("produced"))?;
    for name in [
        format!("produced/{}.json", "a".repeat(63)),
        format!("produced/{}.json", "0".repeat(65)),
        format!("compiler-{}.json", HASH.to_uppercase()),
        format!("compiler-{}g.json", &HASH[1..]),
    ] {
        let path = root.join(name);
        fs::write(&path, "bad")?;
        let error = upload::prepare(&mut actions(root, &mut unexpected)).unwrap_err();
        assert_eq!(error.to_string(), "invalid produced Omega record");
        fs::remove_file(path)?;
    }
    assert!(!root.join("output").exists());
    Ok(())
}

#[test]
fn staging_refusal_bad_receipts_and_failed_publication_never_append_a_path() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    fs::create_dir(root.join("produced"))?;
    symlink("../output", root.join("produced").join(FIRST))?;
    fs::write(root.join("output"), "previous=ok\n")?;
    let stage = root.join("upload-new");
    for (code, path) in [
        (1, stage.clone()),
        (0, root.join("other")),
        (0, root.join("nested/upload-x")),
    ] {
        let mut run = |program: &str, args: &[&str], input: &Value| {
            stage_request(
                program,
                args,
                root,
                root,
                input,
                json!([{"path":format!("produced/{FIRST}")}]),
            );
            response(code, json!({"path":path}), "invalid snapshot")
        };
        let mut mock = actions(root, &mut run);
        let error = upload::prepare(&mut mock).unwrap_err().to_string();
        assert!(error.contains(if code == 1 {
            "stage-records returned"
        } else {
            "unexpected Omega upload directory"
        }));
        assert_eq!(mock.calls, 1);
        assert_eq!(fs::read_to_string(root.join("output"))?, "previous=ok\n");
    }
    fs::remove_file(root.join("produced").join(FIRST))?;
    fs::write(root.join("produced").join(FIRST), "fresh")?;
    let mut run = |_: &str, _: &[&str], _: &Value| {
        fs::create_dir(&stage)?;
        response(0, json!({"path":stage}), "")
    };
    let mut mock = actions(root, &mut run);
    mock.vars.insert("GITHUB_OUTPUT", root.into());
    assert!(upload::prepare(&mut mock).is_err());
    assert_eq!(mock.calls, 1);
    assert!(!stage.exists());
    assert_eq!(fs::read_to_string(root.join("output"))?, "previous=ok\n");
    Ok(())
}

fn part(
    parts: &Path,
    worker: &str,
    producer: &str,
    records: &[(&str, &str)],
) -> Result<std::path::PathBuf> {
    let audit = parts.join(worker).join("audit");
    fs::create_dir_all(&audit)?;
    fs::write(audit.join("producer.json"), producer)?;
    for (name, data) in records {
        fs::write(audit.join(name), data)?;
    }
    Ok(audit)
}

#[test]
fn only_older_attempts_of_the_same_producer_are_ignored() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let parts = root.join("parts");
    let output = root.join("output");
    fs::write(&output, "previous=ok\n")?;
    let old = PRODUCER.replace("\"attempt\": 2", "\"attempt\": 1");
    // Even the contents of a skipped attempt must not be examined.
    part(&parts, "old", &old, &[(FIRST, "old")])?;
    upload::collect(&mut actions(root, &mut unexpected), &parts)?;
    assert_eq!(fs::read_to_string(&output)?, "previous=ok\n");
    fs::write(parts.join("old/audit/stale.json"), "invalid name")?;
    upload::collect(&mut actions(root, &mut unexpected), &parts)?;
    part(&parts, "a", PRODUCER, &[(FIRST, "fresh")])?;
    let bad = parts.join("old/audit/producer.json");
    for (field, value) in [
        ("attempt", json!(0)),
        ("attempt", json!(3)),
        ("attempt", json!(true)),
        ("attempt", json!("1")),
        ("run_id", json!(9)),
        ("repository_id", json!(7)),
        ("branch", json!("integration-other")),
        ("sha", json!("2".repeat(40))),
        ("unexpected", json!(true)),
    ] {
        for identity in [PRODUCER, &old] {
            let mut other: Value = serde_json::from_str(identity)?;
            other[field] = value.clone();
            fs::write(&bad, other.to_string())?;
            let err = upload::collect(&mut actions(root, &mut unexpected), &parts).unwrap_err();
            assert_eq!(
                err.to_string(),
                "audit part differs from its producer",
                "{field}"
            );
            assert_eq!(fs::read_to_string(&output)?, "previous=ok\n");
        }
    }
    Ok(())
}

#[test]
fn collection_refuses_linked_workers_audits_and_manifests_before_staging() -> Result<()> {
    for linked in ["a", "a/audit", "a/audit/producer.json"] {
        let temp = tempfile::tempdir()?;
        let root = temp.path();
        let parts = root.join("parts");
        part(&parts, "a", PRODUCER, &[(FIRST, "fresh")])?;
        let target = root.join("real");
        fs::rename(parts.join(linked), &target)?;
        symlink(target, parts.join(linked))?;
        assert!(
            upload::collect(&mut actions(root, &mut unexpected), &parts).is_err(),
            "{linked}"
        );
        assert!(!root.join("output").exists());
    }
    Ok(())
}

#[test]
fn collection_rejects_empty_or_oversize_manifests_and_keeps_the_inclusive_limit() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let parts = root.join("parts");
    let audit = part(&parts, "a", "", &[(FIRST, "fresh")])?;
    for length in [0, 1025, 1024] {
        let mut manifest = PRODUCER.as_bytes().to_vec();
        manifest.resize(length, b' ');
        fs::write(audit.join("producer.json"), manifest)?;
        let mut run = |program: &str, args: &[&str], input: &Value| {
            stage_request(
                program,
                args,
                &parts,
                root,
                input,
                json!([{"path":format!("a/audit/{FIRST}")}]),
            );
            response(0, json!({"path":null,"records":0,"bytes":0}), "")
        };
        let mut mock = actions(root, &mut run);
        let result = upload::collect(&mut mock, &parts);
        if length == 1024 {
            result?;
            assert_eq!(mock.calls, 1);
        } else {
            assert_eq!(
                result.unwrap_err().to_string(),
                "invalid audit part producer"
            );
            assert_eq!(mock.calls, 0);
        }
        assert!(!root.join("output").exists());
    }
    Ok(())
}

#[test]
fn conflicting_workers_and_later_repeat_reach_cache_together() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let parts = root.join("parts");
    part(&parts, "a", PRODUCER, &[(FIRST, "one"), (SECOND, "ok")])?;
    part(&parts, "b", PRODUCER, &[(FIRST, "different")])?;
    part(&parts, "c", PRODUCER, &[(FIRST, "one")])?;
    fs::write(root.join("output"), "previous=ok\n")?;
    let stage = root.join("upload-keeper");
    let mut run = |program: &str, args: &[&str], input: &Value| {
        stage_request(
            program,
            args,
            &parts,
            root,
            input,
            json!([
                {"path":format!("a/audit/{FIRST}")},{"path":format!("a/audit/{SECOND}")},
                {"path":format!("b/audit/{FIRST}")},{"path":format!("c/audit/{FIRST}")}
            ]),
        );
        // Cache owns conflict resolution. Only the independent key survived.
        fs::create_dir(&stage)?;
        fs::copy(parts.join("a/audit").join(SECOND), stage.join(SECOND))?;
        response(0, json!({"path":stage,"records":1,"bytes":2}), "")
    };
    let mut mock = actions(root, &mut run);
    upload::collect(&mut mock, &parts)?;
    assert_eq!(mock.calls, 1);
    published(root, &stage, PRODUCER);
    assert_eq!(fs::read(stage.join(SECOND))?, b"ok");
    assert!(!stage.join(FIRST).exists());
    assert_eq!(fs::read_dir(stage)?.count(), 2);
    Ok(())
}

#[test]
fn rejected_worker_snapshots_never_publish_even_with_a_valid_peer() -> Result<()> {
    for reason in ["capacity", "symlink", "digest"] {
        let temp = tempfile::tempdir()?;
        let root = temp.path();
        let parts = root.join("parts");
        let audit = part(&parts, "a", PRODUCER, &[(FIRST, "one")])?;
        let mut records = vec![json!({"path":format!("a/audit/{FIRST}")})];
        match reason {
            "capacity" => fs::File::create(audit.join(FIRST))?.set_len(33554433)?,
            "symlink" => {
                symlink(FIRST, audit.join(SECOND))?;
                records.push(json!({"path":format!("a/audit/{SECOND}")}));
            }
            _ => {
                fs::write(audit.join(format!("compiler-{FIRST}")), "corrupt catalog")?;
                records.push(
                    json!({"path":format!("a/audit/compiler-{FIRST}"),"sha256":"1".repeat(64)}),
                );
            }
        }
        part(&parts, "b", PRODUCER, &[(SECOND, "good")])?;
        records.push(json!({"path":format!("b/audit/{SECOND}")}));
        fs::write(root.join("output"), "previous=ok\n")?;
        let mut run = |program: &str, args: &[&str], input: &Value| {
            stage_request(program, args, &parts, root, input, json!(records));
            response(1, json!({"path":root.join("upload-invalid")}), reason)
        };
        let mut mock = actions(root, &mut run);
        let error = upload::collect(&mut mock, &parts).unwrap_err();
        assert!(error.to_string().contains("stage-records returned"));
        assert_eq!(mock.calls, 1);
        assert_eq!(fs::read_to_string(root.join("output"))?, "previous=ok\n");
    }
    Ok(())
}

mod restore;
