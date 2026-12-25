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

fn unpack_request(args: &[&str], input: &Value) -> String {
    assert_eq!(
        *input,
        json!({"max_archive_bytes":67108864,"max_records":2049,
        "max_record_bytes":33554432,"max_bytes":134218752})
    );
    Path::new(args[2])
        .file_name()
        .unwrap()
        .to_str()
        .unwrap()
        .to_owned()
}

fn unpacked(root: &Path, batch: &str, manifest: &[u8], names: &[&str]) -> Result<Output> {
    let path = root.join(format!("records-{batch}"));
    fs::create_dir(&path)?;
    fs::write(path.join("producer.json"), manifest)?;
    let mut members = vec!["producer.json"];
    members.extend(names);
    response(0, json!({"path":path,"names":members}), "")
}

#[test]
fn mixed_worker_publication_round_trips_with_a_dev_peer_and_a_separate_index() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let parts = root.join("parts");
    let index = format!("compiler-{HASH}.json");
    let integration = PRODUCER.replace("dev", "integration-omega");
    part(
        &parts,
        "a",
        &integration,
        &[(FIRST, "one"), (&index, INDEX)],
    )?;
    part(
        &parts,
        "b",
        &integration,
        &[(FIRST, "one"), (SECOND, "two")],
    )?;
    part(
        &parts,
        "old",
        &integration.replace("\"attempt\": 2", "\"attempt\": 1"),
        &[(SECOND, "old")],
    )?;
    fs::write(parts.join("a/official-axioms.json"), "separate report")?;
    fs::create_dir(parts.join("c"))?;
    fs::write(root.join("output"), "previous=ok\n")?;
    let stage = root.join("upload-mixed");
    let mut stage_records = |program: &str, args: &[&str], input: &Value| {
        stage_request(
            program,
            args,
            &parts,
            root,
            input,
            json!([
                {"path":format!("a/audit/{FIRST}")},{"path":format!("a/audit/{index}"),"sha256":HASH},
                {"path":format!("b/audit/{FIRST}")},{"path":format!("b/audit/{SECOND}")}
            ]),
        );
        fs::create_dir(&stage)?;
        for (worker, name) in [("a", FIRST), ("a", &index), ("b", SECOND)] {
            fs::copy(
                parts.join(worker).join("audit").join(name),
                stage.join(name),
            )?;
        }
        response(0, json!({"path":stage,"records":3,"bytes":19}), "")
    };
    let mut worker = actions(root, &mut stage_records);
    worker
        .vars
        .insert("GITHUB_REF_NAME", "integration-omega".into());
    upload::collect(&mut worker, &parts)?;
    assert_eq!(worker.calls, 1);
    published(root, &stage, &integration);
    assert_eq!(fs::read_dir(&stage)?.count(), 4);

    let cache = root.join("cache");
    fs::create_dir(&cache)?;
    let dev = PRODUCER.replace("\"run_id\": 1", "\"run_id\": 2");
    let third = format!("{}.json", "3".repeat(64));
    let mut calls = vec![];
    let mut run = |program: &str, args: &[&str], input: &Value| {
        let workspace = check_command(&cache, program, args);
        match args[0] {
            "protected-artifacts" => {
                assert_eq!(*input, protected_request(&["dev", "integration-omega"]));
                let selected: Value = serde_json::from_str(&integration)?;
                let dev: Value = serde_json::from_str(&dev)?;
                acquired(
                    workspace,
                    json!([
                        {"id":102,"name":"integration.zip","producer":selected},
                        {"id":101,"name":"dev.zip","producer":dev}
                    ]),
                )
            }
            "unpack-zip-records" => {
                let archive = unpack_request(args, input);
                calls.push(archive.clone());
                match archive.as_str() {
                    "integration.zip" => {
                        let path = workspace.join("records-integration");
                        fs::create_dir(&path)?;
                        for name in [FIRST, SECOND, &index, "producer.json"] {
                            fs::copy(stage.join(name), path.join(name))?;
                        }
                        response(
                            0,
                            json!({"path":path,"names":[FIRST,SECOND,index,"producer.json"]}),
                            "",
                        )
                    }
                    "dev.zip" => {
                        let receipt =
                            unpacked(workspace, "dev", dev.as_bytes(), &[SECOND, &third])?;
                        fs::write(workspace.join("records-dev").join(SECOND), "two")?;
                        fs::write(workspace.join("records-dev").join(&third), "dev only")?;
                        Ok(receipt)
                    }
                    _ => panic!("unexpected archive {archive}"),
                }
            }
            "combine-record-batches" => {
                let path = combination(
                    workspace,
                    input,
                    json!([
                        [{"path":format!("records-integration/{FIRST}")},
                         {"path":format!("records-integration/{SECOND}")},
                         {"path":format!("records-integration/{index}"),"sha256":HASH}],
                        [{"path":format!("records-dev/{SECOND}")},{"path":format!("records-dev/{third}")}]
                    ]),
                )?;
                for name in [FIRST, SECOND, &index] {
                    fs::copy(
                        workspace.join("records-integration").join(name),
                        path.join(name),
                    )?;
                }
                fs::copy(
                    workspace.join("records-dev").join(&third),
                    path.join(&third),
                )?;
                response(
                    0,
                    json!({"path":path,"records":4,"conflicts":0,
                    "first_seen":[{"name":FIRST,"kept":true},{"name":SECOND,"kept":true},
                                  {"name":index,"kept":true},{"name":third,"kept":true}],"rejected":[]}),
                    "",
                )
            }
            _ => unexpected(program, args, input),
        }
    };
    let mut mock = actions(&cache, &mut run);
    mock.vars
        .insert("GITHUB_BASE_REF", "integration-omega".into());
    restore(&mut mock)?;
    assert_eq!(mock.calls, 4);
    assert_eq!(
        mock.reports,
        ["Omega audit restore: 4 records, 0 conflicting keys, 100 bytes"]
    );
    assert_eq!(calls, ["integration.zip", "dev.zip"]);
    let restored = cache.join("restored");
    assert_eq!(fs::read_dir(&restored)?.count(), 3);
    assert_eq!(fs::read(restored.join(FIRST))?, b"one");
    assert_eq!(fs::read(restored.join(SECOND))?, b"two");
    assert_eq!(fs::read(restored.join(&third))?, b"dev only");
    assert_eq!(
        fs::read(
            cache
                .join("overlay-indexes")
                .join(format!("000000-{index}"))
        )?,
        INDEX.as_bytes()
    );
    Ok(())
}

#[test]
fn whole_bad_batches_are_skipped_on_either_side_of_a_good_archive() -> Result<()> {
    for bad_first in [true, false] {
        for defect in [
            "stale",
            "foreign",
            "empty",
            "oversized",
            "malformed",
            "bad key",
            "nested",
            "unpack refused",
            "wrong index",
        ] {
            let temp = tempfile::tempdir()?;
            let cache = temp.path();
            let mut run = |program: &str, args: &[&str], input: &Value| {
                let root = check_command(cache, program, args);
                let index = format!("compiler-{FIRST}");
                match args[0] {
                    "protected-artifacts" => {
                        let producer: Value = serde_json::from_str(PRODUCER)?;
                        let mut archives = vec![
                            json!({"id":103,"name":"bad.zip","producer":producer}),
                            json!({"id":102,"name":"good.zip","producer":producer}),
                        ];
                        if !bad_first {
                            archives.reverse();
                        }
                        acquired(root, json!(archives))
                    }
                    "unpack-zip-records" => {
                        let archive = unpack_request(args, input);
                        if archive == "good.zip" {
                            let mut exact = PRODUCER.as_bytes().to_vec();
                            exact.resize(1024, b' ');
                            let out = unpacked(root, "good", &exact, &[SECOND])?;
                            fs::write(root.join("records-good").join(SECOND), "good")?;
                            return Ok(out);
                        }
                        assert_eq!(archive, "bad.zip");
                        let mut manifest = PRODUCER.as_bytes().to_vec();
                        let mut names = vec![FIRST];
                        match defect {
                            "stale" => {
                                manifest = PRODUCER
                                    .replace("\"attempt\": 2", "\"attempt\": 1")
                                    .into_bytes()
                            }
                            "empty" => manifest.clear(),
                            "foreign" => {
                                manifest = PRODUCER.replace("dev", "integration-other").into_bytes()
                            }
                            "oversized" => manifest.resize(1025, b' '),
                            "malformed" => manifest = b"{".to_vec(),
                            "bad key" => names.push("bad.json"),
                            "nested" => names.push("../escape.json"),
                            "unpack refused" => {
                                return response(1, Value::Null, "invalid ZIP member")
                            }
                            "wrong index" => names.push(&index),
                            _ => unreachable!(),
                        }
                        let out = unpacked(root, "bad", &manifest, &names)?;
                        fs::write(root.join("records-bad").join(FIRST), "partial")?;
                        if defect == "wrong index" {
                            fs::write(root.join("records-bad").join(index), "wrong")?;
                        }
                        Ok(out)
                    }
                    "combine-record-batches" => {
                        let mut batches = vec![json!([{"path":format!("records-good/{SECOND}")}])];
                        let mut rejected = vec![];
                        if defect == "wrong index" {
                            let position = usize::from(!bad_first);
                            batches.insert(
                                position,
                                json!([{"path":format!("records-bad/{FIRST}")},
                                {"path":format!("records-bad/{index}"),"sha256":"1".repeat(64)}]),
                            );
                            rejected.push(json!({"batch":position,"error":"digest mismatch"}));
                        }
                        let path = combination(root, input, json!(batches))?;
                        fs::copy(root.join("records-good").join(SECOND), path.join(SECOND))?;
                        response(
                            0,
                            json!({"path":path,"first_seen":[{"name":SECOND,"kept":true}],
                            "records":1,"conflicts":0,"rejected":rejected}),
                            "",
                        )
                    }
                    _ => unexpected(program, args, input),
                }
            };
            let mut mock = actions(cache, &mut run);
            restore(&mut mock)?;
            assert_eq!(mock.calls, 4);
            assert_eq!(mock.reports.len(), 2, "{defect}");
            assert!(
                mock.reports[0].starts_with("Skipped Omega artifact 103:"),
                "{defect}"
            );
            assert_eq!(
                mock.reports[1],
                "Omega audit restore: 1 records, 0 conflicting keys, 100 bytes"
            );
            assert_eq!(fs::read_dir(cache.join("restored"))?.count(), 1);
            assert_eq!(fs::read(cache.join("restored").join(SECOND))?, b"good");
            assert_eq!(fs::read_dir(cache.join("overlay-indexes"))?.count(), 0);
        }
    }
    Ok(())
}

#[test]
fn full_window_retains_late_peers_without_reviving_a_conflict() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let cache = temp.path();
    let mut unpacked_count = 0;
    let mut run = |program: &str, args: &[&str], input: &Value| {
        let root = check_command(cache, program, args);
        match args[0] {
            "protected-artifacts" => {
                assert_eq!(*input, protected_request(&["dev"]));
                let archives: Vec<_> = (1..=100)
                    .rev()
                    .map(|id| {
                        let mut producer: Value = serde_json::from_str(PRODUCER).unwrap();
                        producer["run_id"] = json!(id);
                        json!({"id":id,"name":format!("{id}.zip"),"producer":producer})
                    })
                    .collect();
                acquired(root, json!(archives))
            }
            "unpack-zip-records" => {
                let id = 100 - unpacked_count;
                assert_eq!(unpack_request(args, input), format!("{id}.zip"));
                unpacked_count += 1;
                let manifest = PRODUCER.replace("\"run_id\": 1", &format!("\"run_id\": {id}"));
                let names: &[&str] = if id == 2 { &[FIRST, SECOND] } else { &[FIRST] };
                let out = unpacked(root, &id.to_string(), manifest.as_bytes(), names)?;
                let batch = root.join(format!("records-{id}"));
                if id == 2 {
                    fs::write(batch.join(FIRST), "conflicting")?;
                    fs::write(batch.join(SECOND), "independent")?;
                } else {
                    fs::write(batch.join(FIRST), "same")?;
                }
                Ok(out)
            }
            "combine-record-batches" => {
                let mut batches: Vec<_> = (1..=100)
                    .rev()
                    .map(|id| json!([{"path":format!("records-{id}/{FIRST}")}]))
                    .collect();
                batches[98] = json!([{"path":format!("records-2/{FIRST}")},{"path":format!("records-2/{SECOND}")}]);
                let path = combination(root, input, json!(batches))?;
                fs::copy(root.join("records-2").join(SECOND), path.join(SECOND))?;
                response(
                    0,
                    json!({"path":path,"records":1,"conflicts":1,"rejected":[],
                   "first_seen":[{"name":FIRST,"kept":false},{"name":SECOND,"kept":true}]}),
                    "",
                )
            }
            _ => unexpected(program, args, input),
        }
    };
    let mut mock = actions(cache, &mut run);
    restore(&mut mock)?;
    assert_eq!(mock.calls, 102);
    assert_eq!(
        mock.reports,
        ["Omega audit restore: 1 records, 1 conflicting keys, 100 bytes"]
    );
    assert_eq!(unpacked_count, 100);
    let restored = cache.join("restored");
    assert_eq!(fs::read_dir(&restored)?.count(), 1);
    assert_eq!(fs::read(restored.join(SECOND))?, b"independent");
    assert!(!restored.join(FIRST).exists());
    Ok(())
}
