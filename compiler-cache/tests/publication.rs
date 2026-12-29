#![cfg(not(verus_keep_ghost))]

use serde_json::{Value, json};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const COMMIT: &str = "0123456789abcdef0123456789abcdef01234567";
const OTHER: &str = "abcdef0123456789abcdef0123456789abcdef01";
const INPUT: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const MODULE: &str = "D5.Example";
const SOURCE: &str = "D5/Example.lean";
const SHARD_ASSET: &str = "shard.tar.gz";

#[test]
fn sparse_selector_needs_no_python_and_preserves_receipts_on_failures() {
    use std::os::unix::{ffi::OsStrExt, fs::PermissionsExt};
    use std::time::Instant;
    let root = std::env::temp_dir().join(format!("select-{}", uuid::Uuid::new_v4()));
    fs::create_dir_all(root.join("tools/scripts/report")).unwrap();
    let loader = "tools/scripts/report/lean-report-selection.py";
    fs::write(root.join(loader), "").unwrap();
    fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n").unwrap();
    fs::write(
        root.join("lake-manifest.json"),
        json!({"packages":[{"name":"mathlib","rev":COMMIT}]}).to_string(),
    )
    .unwrap();
    let paths = |names: &[&str]| {
        json!({
            "include":names.iter().map(|name|json!({"pattern":name,"optional":false})).collect::<Vec<_>>(),
            "exclude":[]
        })
    };
    fs::write(root.join("lean-report-inputs.json"),json!({
        "schema_version":1,
        "report_execution":{"toolchain":"lean-toolchain","tools":["lake","lean"],
            "platform":["system","machine"],"environment":["LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","ELAN_TOOLCHAIN","LEAN_OPTS"]},
        "report_modules":paths(&[]),"inspector_sources":paths(&[]),"config_inputs":paths(&["lean-toolchain"]),
        "producer_scopes":{"lean-report":paths(&["lean-report-inputs.json",loader]),"scribe-content":paths(&[])}
    }).to_string()).unwrap();
    let script = |name: &str, body: &str| {
        fs::write(root.join(name), body).unwrap();
        fs::set_permissions(root.join(name), fs::Permissions::from_mode(0o700)).unwrap();
    };
    script(
        "git",
        r#"#!/bin/sh
case "$*" in
  *rev-parse*) echo "$GITHUB_SHA" ;;
  *status*|check-ref-format*) exit 0 ;;
  *) exit 3 ;;
esac
"#,
    );
    script(
        "gh",
        r#"#!/bin/sh
case "$2" in
  */actions/runs/2/attempts/1) echo "$RUN" ;;
  */branches/dev) echo "$BRANCH" ;;
  */compare/*) echo "$COMPARE" ;;
  graphql)
    case "$CASE" in
      cursor) echo '{"nodes":[],"pageInfo":{"hasNextPage":true,"endCursor":"same"}}' ;;
      timeout) /bin/sleep 8 & exit 0 ;;
      *) echo "$PAGE" ;;
    esac ;;
  */releases/tags/*)
    case "$CASE" in
      missing) echo '{"status":"404"}' ;;
      transport) echo '{"status":"503"}' ;;
      *) exit 3 ;;
    esac
    exit 1 ;;
  *) exit 3 ;;
esac
"#,
    );
    let repo = "the-omega-institute/trureturing";
    let workflow = ".github/workflows/lean-cache-publish.yml";
    let (host, key) = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("macos", "aarch64") => ("darwin-arm64", "5a2260e99128"),
        ("linux", "aarch64") => ("linux-arm64", "5a2260e99128"),
        ("linux", "x86_64") => ("linux-x64", "f95883d320f0"),
        _ => {
            fs::remove_dir_all(root).unwrap();
            return;
        }
    };
    let tag = format!(
        "lean-cache-v4-{COMMIT}-{host}-report-stratalint-raw-lean-report-v4-env-{key}-ci-1-1"
    );
    let path = root.join("outputs");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
    cmd.env_clear().current_dir(&root).args(["select-release-base","production","--previous-commit-only"])
        .env("PATH",&root).env("GITHUB_OUTPUT",&path)
        .env("GITHUB_ACTIONS","true").env("GITHUB_REF_PROTECTED","true")
        .env("GITHUB_REPOSITORY",repo).env("GITHUB_SHA",COMMIT).env("GITHUB_REF","refs/heads/dev")
        .env("GITHUB_EVENT_NAME","push").env("GITHUB_RUN_ID","2").env("GITHUB_RUN_ATTEMPT","1")
        .env("GITHUB_WORKFLOW_REF",format!("{repo}/{workflow}@refs/heads/dev"))
        .env("RUN",json!({"id":2,"run_attempt":1,"repository":{"full_name":repo},"path":workflow,"event":"push","head_branch":"dev","head_sha":COMMIT}).to_string())
        .env("BRANCH",json!({"name":"dev","protected":true,"commit":{"sha":COMMIT}}).to_string())
        .env("COMPARE",json!({"status":"identical","merge_base_commit":{"sha":COMMIT}}).to_string())
        .env("PAGE",json!({"nodes":[{"tagName":tag,"isDraft":false}],"pageInfo":{"hasNextPage":false}}).to_string());
    let run = |cmd: &mut Command, case: &str, code: i32| {
        let out = cmd.env("CASE", case).output().unwrap();
        assert_eq!(out.status.code(), Some(code), "{case}: {out:?}");
        let text = std::str::from_utf8(&out.stdout).unwrap();
        let row: Value =
            serde_json::from_str(text.strip_prefix("LEAN_CACHE_SELECT-BASE ").unwrap()).unwrap();
        assert_eq!(row["status"], if code == 0 { "miss" } else { "failed" });
        row
    };
    run(&mut cmd, "missing", 0);
    let receipt = "found=false\ntag=\nproducer=\nmanifest_sha256=\nindexed=false\n";
    assert_eq!(fs::read_to_string(&path).unwrap(), receipt);
    cmd.env("TRURETURING_MAINTENANCE_SCRIPT", "selector")
        .env("TRURETURING_MAINTENANCE_LOG_DIR", &root);
    assert!(
        run(&mut cmd, "transport", 2)["reason"]
            .as_str()
            .unwrap()
            .contains("Release lookup failed")
    );
    assert_eq!(
        run(&mut cmd, "cursor", 2)["reason"],
        "invalid GitHub Release pagination cursor"
    );
    cmd.env("GITHUB_REF_PROTECTED", "false");
    assert_eq!(
        run(&mut cmd, "denied", 2)["reason"],
        "rolling base requires the matching protected Release publisher"
    );
    cmd.env("GITHUB_REF_PROTECTED", "true")
        .env("LEAN_CACHE_RELEASE_SPARSE_ONLY", "1")
        .env(
            "LEAN_CACHE_VOLUME_TEST_ID",
            std::ffi::OsStr::from_bytes(b"\xff"),
        );
    assert!(
        run(&mut cmd, "invalid-id", 2)["reason"]
            .as_str()
            .unwrap()
            .contains("LEAN_CACHE_VOLUME_TEST_ID")
    );
    cmd.env_remove("LEAN_CACHE_VOLUME_TEST_ID")
        .env("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS", "1");
    let start = Instant::now();
    assert_eq!(
        run(&mut cmd, "timeout", 2)["reason"],
        "Release operation deadline exhausted"
    );
    assert!(start.elapsed().as_secs() < 6);
    assert_eq!(fs::read_to_string(path).unwrap(), receipt);
    let rows: Vec<Value> = fs::read_to_string(root.join("selector.jsonl"))
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    assert_eq!(rows.len(), 20);
    for group in rows.chunks_exact(4) {
        assert_eq!(group[0]["event"], "run_started");
        assert_eq!(group[1]["operation"], "select-base");
        assert_eq!(group[2]["status"], "failed");
        assert_eq!(group[3]["exit_code"], 2);
        assert_eq!(group[0]["run_id"], group[3]["run_id"]);
    }
    fs::remove_dir_all(root).unwrap();
}

fn module_cli(command: &str, op: &str) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
    cmd.env_clear()
        .args([command, op])
        .env("RUNNER_TEMP", "/tmp/test directory")
        .env("GITHUB_REF", "refs/heads/dev")
        .env("GITHUB_REF_PROTECTED", "true")
        .env("STRATALINT_CACHE_WRITES", "true")
        .env("GITHUB_REPOSITORY", "example/project")
        .env("GITHUB_EVENT_NAME", "push")
        .env(
            "GITHUB_WORKFLOW_REF",
            "example/project/.github/workflows/cache-release-publish.yml@refs/heads/dev",
        );
    cmd
}

#[test]
fn module_writes_require_the_matching_publisher() {
    for op in ["module-plan", "module-stage", "module-promote"] {
        let mut cmd = module_cli("module-request", op);
        cmd.env("INPUT_KIND", "compiler").env("INPUT_VERSION", "v");
        let args = admitted(cmd.output().unwrap());
        assert_eq!(
            args["args"][0],
            match op {
                "module-plan" => "plan",
                "module-stage" => "finish",
                _ => "promote",
            }
        );
        for key in [
            "GITHUB_REPOSITORY",
            "GITHUB_REF",
            "GITHUB_REF_PROTECTED",
            "STRATALINT_CACHE_WRITES",
            "GITHUB_EVENT_NAME",
            "GITHUB_WORKFLOW_REF",
        ] {
            let mut missing = module_cli("module-request", op);
            missing
                .env("INPUT_KIND", "compiler")
                .env("INPUT_VERSION", "v")
                .env_remove(key);
            rejects(
                missing.output().unwrap(),
                1,
                "shared cache writes require the protected dev Release publisher",
            );
        }
        cmd.env("INPUT_KIND", "report");
        assert!(!cmd.output().unwrap().status.success());
        cmd.env(
            "GITHUB_WORKFLOW_REF",
            "example/project/.github/workflows/report-release-publish.yml@refs/heads/dev",
        );
        assert!(!cmd.output().unwrap().status.success());
        cmd.env("GITHUB_EVENT_NAME", "workflow_run")
            .env("LEAN_COMPILER_WORKERS", "0");
        let report = admitted(cmd.output().unwrap());
        assert!(
            !report["args"]
                .as_array()
                .unwrap()
                .contains(&json!("--compiler-dag"))
        );
    }
}

#[test]
fn module_plan_bounds_match_the_action() {
    let mut cmd = module_cli("module-request", "module-plan");
    assert_eq!(
        admitted(cmd.output().unwrap())["args"],
        json!([
            "plan",
            "--kind",
            "compiler",
            "--capacity",
            "268435456",
            "--output",
            "/tmp/test directory/module-plan.json",
            "--prepare-release",
            "--compiler-dag",
            "--legacy-checkpoints",
            "--workers",
            "500"
        ])
    );
    for bad in ["0", "2048", "0.5", "NaN", "-10"] {
        rejects(
            cmd.env("SHARD_MIB", bad).output().unwrap(),
            1,
            "shard_mib must be between 1 and 2047",
        );
    }
    for mib in ["1", "0x1", "1e0", "2047"] {
        let args = admitted(cmd.env("SHARD_MIB", mib).output().unwrap());
        assert_eq!(
            args["args"][4],
            if mib == "2047" {
                "2146435072"
            } else {
                "1048576"
            }
        );
    }
    for bad in ["0", "9007199254740992", "1.1"] {
        rejects(
            cmd.env("LEAN_COMPILER_WORKERS", bad).output().unwrap(),
            1,
            "LEAN_COMPILER_WORKERS must be a positive safe integer",
        );
    }
    admitted(
        cmd.env("LEAN_COMPILER_WORKERS", "9007199254740991")
            .output()
            .unwrap(),
    );
}

#[test]
fn module_restore_selects_the_pr_seed_and_retains_explicit_failures() {
    let mut cmd = module_cli("module-request", "restore-published");
    cmd.env("GITHUB_EVENT_NAME", "pull_request")
        .env("INPUT_LAKE-SEED", "true")
        .env("INPUT_VERSION", "v")
        .env("INPUT_TARGETS", "A\nB")
        .env("GITHUB_JOB", "omega-batch");
    assert_eq!(
        admitted(cmd.output().unwrap())["args"],
        json!([
            "restore",
            "--version",
            "v",
            "--lake-seed",
            "--targets",
            "A",
            "B"
        ])
    );
    cmd.env("GITHUB_JOB", "current");
    assert_eq!(
        admitted(cmd.output().unwrap())["args"],
        json!(["restore", "--version", "v", "--targets", "A", "B"])
    );
    cmd.env("INPUT_STAGED", "true");
    rejects(
        cmd.output().unwrap(),
        1,
        "--staged requires --kind and --version",
    );
    cmd.env("INPUT_KIND", "compiler")
        .env("INPUT_TARGETS-FILE", "/dev/null");
    assert!(admitted(cmd.output().unwrap())["args"].is_null());
    let mut result = module_cli("module-result", "restore-published");
    result.arg("3");
    let output = result.output().unwrap();
    assert!(output.status.success() && !output.stdout.is_empty());
    assert!(
        !result
            .env("INPUT_VERSION", "v")
            .output()
            .unwrap()
            .status
            .success()
    );
    assert!(
        !module_cli("module-result", "module-stage")
            .arg("3")
            .output()
            .unwrap()
            .status
            .success()
    );
}

#[test]
fn module_promotion_requires_a_matching_final_record_for_the_summary() {
    for (version, status, expected) in [
        ("v", "published", "published and verified"),
        ("v", "superseded", "A newer compiler"),
        ("stale", "published", ""),
        ("v", "failed", ""),
    ] {
        let mut child = module_cli("module-result", "module-promote")
            .env("INPUT_KIND", "compiler")
            .env("INPUT_VERSION", "v")
            .arg("0")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let original = format!(
            "first line\n{}\n",
            json!({"version":version,"status":status})
        );
        child
            .stdin
            .take()
            .unwrap()
            .write_all(original.as_bytes())
            .unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success());
        let text = String::from_utf8(out.stdout).unwrap();
        let summary = text.strip_prefix(&original).unwrap();
        if expected.is_empty() {
            assert!(summary.is_empty() && !out.stderr.is_empty());
        } else {
            assert!(summary.contains(expected) && out.stderr.is_empty());
        }
    }
}

const COMPANION: &str = env!("CARGO_BIN_EXE_trureturing-report-companion");
const PUBLISHER: &str = env!("CARGO_BIN_EXE_trureturing-compiler-publication");
const USAGE: &str =
    "usage: trureturing-compiler-publication checkout|environment|recheck|release|compiler";

fn run(command: &str, paths: &[&Path], request: &Value) -> Output {
    run_json(PUBLISHER, command, paths, request)
}

fn run_json(program: &str, command: &str, paths: &[&Path], request: &Value) -> Output {
    let mut child = Command::new(program)
        .arg(command)
        .args(paths)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(&serde_json::to_vec(request).unwrap())
        .unwrap();
    child.wait_with_output().unwrap()
}

fn admitted(output: Output) -> Value {
    assert!(output.status.success(), "{output:?}");
    serde_json::from_slice(&output.stdout).unwrap()
}

fn rejects(output: Output, code: i32, reason: &str) {
    assert_eq!(output.status.code(), Some(code), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert_eq!(String::from_utf8(output.stderr).unwrap().trim(), reason);
}

#[test]
fn observed_report_receipts_keep_owners_and_distinguish_invalid_requests() {
    for program in [PUBLISHER, COMPANION] {
        receipt_contract(program);
    }
}

fn receipt_contract(program: &str) {
    let read = |request: &Value| run_json(program, "report-observed-receipts", &[], request);
    let units = json!({"U": {"deps": [], "members": ["A", "B"]}});
    let cache = json!({"U": {"sha256": "cached", "bytes": 8}});
    let part = |asset: &str, member: &str, size: u64| {
        json!({"asset":asset, "version":"v", "members":[member],
           "origins":{"U":["U", "physical", size]}})
    };
    let owners = [part("z", "A", 4), part("a", "B", 4)];
    let good = json!([units, cache, owners]);
    let selected = json!({"U":["U", [1, 0]]});
    assert_eq!(admitted(read(&good)), selected);

    // Equal digests still need physical owners. The cache alone has none.
    let mut equal = good.clone();
    equal[1]["U"]["sha256"] = json!("physical");
    equal[1]["U"]["bytes"] = json!(4);
    assert_eq!(admitted(read(&equal)), selected);
    equal[2] = json!([]);
    assert_eq!(admitted(read(&equal)), json!({"U":["U", []]}));

    let mut split = good.clone();
    split[2][1]["origins"]["U"][2] = json!(5);
    assert_eq!(admitted(read(&split)), json!({"U":["U", []]}));
    split[1] = json!({});
    assert_eq!(admitted(read(&split)), json!({}));
    let mut other = good.clone();
    other[2][0]["origins"]["U"][0] = json!("another");
    assert_eq!(admitted(read(&other)), json!({"U":["U", []]}));

    let mut cycle = good.clone();
    cycle[0]["U"]["deps"] = json!(["U"]);
    let unsupported = read(&cycle);
    assert_eq!(unsupported.status.code(), Some(2));
    assert!(unsupported.stdout.is_empty());
    assert_eq!(
        unsupported.stderr,
        b"report receipts require the rolling reader\n"
    );
    let malformed = read(&json!([units, cache]));
    assert_eq!(malformed.status.code(), Some(1));
    assert!(malformed.stdout.is_empty());
    assert!(!malformed.stderr.is_empty());
    assert_eq!(admitted(read(&good)), selected);
}

#[test]
fn companion_rejects_publisher_operations_before_reading_inputs() {
    reject_compiler_operations(COMPANION);
}

#[test]
#[ignore = "uses the release executable staged for the Report worker"]
fn installed_report_companion() {
    let path = std::env::var("REPORT_COMPANION").unwrap();
    let binary = Path::new(&path);
    use std::os::unix::fs::PermissionsExt;
    let metadata = binary.symlink_metadata().unwrap();
    assert!(binary.is_absolute() && metadata.is_file());
    assert_eq!(metadata.permissions().mode() & 0o7777, 0o755);
    assert_eq!(
        binary.file_name().unwrap(),
        "trureturing-compiler-publication"
    );
    reject_compiler_operations(&path);
    argument_contract(&path);
    member_contract(&path);
    receipt_contract(&path);
    statement_contract(&path);
    stream_errors(&path);
    packer_errors(&path);
}

fn reject_compiler_operations(program: &str) {
    for args in [
        &["checkout", ".", "version", "A", "admission"][..],
        &["release"],
        &["compiler", "index", "plan"],
        &["pin-compiler"],
        &["follow-compiler-plan", "unused"],
        &["compiler-published", "unused"],
        &["require-compiler-release", "unused"],
        &["confirm-report", "unused"],
        &["report-utility-workspace", "--targets", "A"],
    ] {
        use std::time::{Duration, Instant};
        let mut child = Command::new(program)
            .env_clear()
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        // Leave the pipe open without supplying a request or EOF.
        let _writer = child.stdin.take().unwrap();
        let start = Instant::now();
        while child.try_wait().unwrap().is_none() {
            if start.elapsed() >= Duration::from_secs(10) {
                let _ = child.kill();
                let _ = child.wait();
                panic!("companion did not reject {args:?} with stdin open");
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        assert!(out.stdout.is_empty(), "{args:?}");
        assert_eq!(out.stderr, format!("{USAGE}\n").as_bytes(), "{args:?}");
    }
}

#[test]
fn report_command_arguments_preserve_diagnostics_and_phase_order() {
    for program in [PUBLISHER, COMPANION] {
        argument_contract(program);
    }
}

fn argument_contract(program: &str) {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    let root = std::env::temp_dir().join(format!("arguments-{}", uuid::Uuid::new_v4()));
    fs::create_dir(&root).unwrap();
    let log = root.join("phases");
    let check = |command: &OsStr, args: &[&str], code: i32, message: &str| {
        let out = Command::new(program)
            .env_clear()
            .current_dir(&root)
            .env("STRATALINT_INSPECTOR_PHASES", "phases")
            .arg(command)
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        assert_eq!(out.stderr, format!("{message}\n").as_bytes());
    };
    for name in [
        "report-facet-members",
        "pack-report-shard",
        "report-observed-receipts",
    ] {
        check(OsStr::new(name), &["extra"], 1, USAGE);
    }
    check(OsStr::from_bytes(b"inspector-batch\xff"), &[], 1, USAGE);
    for args in [&[][..], &["one", "two"]] {
        check(
            OsStr::new("inspector-materials-stream"),
            args,
            2,
            "usage: materials.py compact SPOOL_REPORT SPOOL_DIR OUTPUT | stream SPOOL_DIR",
        );
    }
    assert!(!log.exists());
    for (op, field, inner) in [
        ("prepare", "root", "native-inputs"),
        ("batch", "request_file", "native-batch"),
    ] {
        let name = format!("inspector-{op}");
        let outer = format!("native-{op}");
        for (args, error) in [
            (
                &[][..],
                format!("missing 1 required positional argument: '{field}'"),
            ),
            (
                &["one", "two", "three"],
                "takes 1 positional argument but 3 were given".into(),
            ),
        ] {
            check(
                OsStr::new(&name),
                args,
                1,
                &format!("lean-inspector-native: {op}() {error}"),
            );
            let rows: Vec<Value> = fs::read_to_string(&log)
                .unwrap()
                .lines()
                .map(|line| serde_json::from_str(line).unwrap())
                .collect();
            assert_eq!(rows.len(), 4);
            for (i, phase) in [outer.as_str(), inner, inner, outer.as_str()]
                .iter()
                .enumerate()
            {
                assert_eq!(rows[i]["phase"], *phase);
                assert_eq!(rows[i]["boundary"], if i < 2 { "start" } else { "finish" });
                assert_eq!(rows[i]["success"].as_bool(), (i >= 2).then_some(false));
            }
            fs::remove_file(&log).unwrap();
        }
    }
    check(
        OsStr::new("inspector-prepare"),
        &["absent"],
        1,
        "lean-inspector-native: [Errno 2] No such file or directory: 'absent'",
    );
    fs::remove_file(&log).unwrap();

    // Two simultaneous children append to the same caller-owned file.
    // An unavailable log must never replace the original refusal.
    let batch = |file: &Path| {
        let mut cmd = Command::new(program);
        cmd.env_clear()
            .env("STRATALINT_INSPECTOR_PHASES", file)
            .arg("inspector-batch")
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        cmd
    };
    let missing =
        "lean-inspector-native: batch() missing 1 required positional argument: 'request_file'\n";
    let (first, second) = std::thread::scope(|scope| {
        let first = scope.spawn(|| batch(&log).output().unwrap());
        let second = batch(&log).output().unwrap();
        (first.join().unwrap(), second)
    });
    for out in [first, second] {
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        assert_eq!(out.stderr, missing.as_bytes());
    }
    let events: Vec<Value> = fs::read_to_string(log)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(events.len(), 8);
    assert!(events.iter().all(|e| e["phase"] == "native-batch"));
    assert_eq!(events.iter().filter(|e| e["success"] == false).count(), 4);
    let failed = batch(&root).output().unwrap();
    assert_eq!(failed.status.code(), Some(1));
    assert!(failed.stdout.is_empty());
    let text = String::from_utf8(failed.stderr).unwrap();
    assert!(text.ends_with(missing));
    assert_eq!(
        text.matches("LEAN_INSPECTOR_DIAGNOSTIC_UNAVAILABLE native phases:")
            .count(),
        4
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn inspector_materials_acknowledge_only_committed_statements() {
    for program in [PUBLISHER, COMPANION] {
        statement_contract(program);
    }
}

fn statement_contract(program: &str) {
    use std::io::{BufRead, BufReader, Read};
    let root = std::env::temp_dir().join(format!("statement-{}", uuid::Uuid::new_v4()));
    let spool = root.join("spool");
    fs::create_dir_all(&spool).unwrap();
    let first = spool.join("0.statement.gz");
    let second = spool.join("1.statement.gz");
    fs::write(&second, b"prior").unwrap();
    let start = || {
        Command::new(program)
            .env_clear()
            .env("PATH", &root)
            .arg("inspector-materials-stream")
            .arg(&spool)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap()
    };
    // Keep the producer's input open until the writer exits. Supervise the
    // full exchange, including writes larger than the system pipe buffer.
    let exchange = |recover: bool| {
        let mut child = start();
        let mut input = child.stdin.take().unwrap();
        let mut out = BufReader::new(child.stdout.take().unwrap());
        let (send, receive) = std::sync::mpsc::sync_channel(1);
        let first = first.clone();
        let producer = std::thread::spawn(move || {
            let mut expect = |reply: &str| {
                let mut line = String::new();
                out.read_line(&mut line).unwrap();
                assert_eq!(line, reply);
            };
            input.write_all(b"chunks\n3\nabc2\nde0\n").unwrap();
            expect("ok\n");
            let saved = fs::read(&first).unwrap();
            if recover {
                input.write_all(b"chunks\n65536\n").unwrap();
                input.write_all(&[0xff; 65536]).unwrap();
                input.write_all(b"1\nx0\n").unwrap();
                expect("ok\n");
                input.write_all(b"done\n").unwrap();
                expect("done\n");
                expect("");
                let _ = send.send(Some(input));
            } else {
                input.write_all(b"chunks\n3\nab").unwrap();
                drop(input);
                expect("");
                let _ = send.send(None);
            }
            saved
        });
        let response = receive.recv_timeout(std::time::Duration::from_secs(15));
        if response.is_err() {
            let _ = child.kill();
        }
        let result = child.wait_with_output().unwrap();
        let saved = producer.join().unwrap();
        let held = response.expect("Inspector stream timed out");
        assert_eq!(held.is_some(), recover);
        (result, saved)
    };

    let (err, saved) = exchange(false);
    let mut data = Vec::new();
    flate2::read::GzDecoder::new(saved.as_slice())
        .read_to_end(&mut data)
        .unwrap();
    assert_eq!(data, b"abcde");
    assert_eq!(err.status.code(), Some(1));
    assert_eq!(
        err.stderr,
        b"lean-report-materials: truncated material frame\n"
    );
    assert_eq!(fs::read(&second).unwrap(), b"prior");
    assert!(!spool.join("1.statement.gz.tmp").exists());

    let (result, recovered) = exchange(true);
    assert!(result.status.success(), "{result:?}");
    assert!(result.stderr.is_empty());
    assert_eq!(recovered, saved);
    assert_eq!(fs::read(&first).unwrap(), saved);
    data.clear();
    flate2::read::GzDecoder::new(fs::File::open(&second).unwrap())
        .read_to_end(&mut data)
        .unwrap();
    assert_eq!(&data[..65536], &[0xff; 65536]);
    assert_eq!(&data[65536..], b"x");
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn inspector_materials_preserve_output_on_file_limit_and_reject_directory_stdin() {
    for program in [PUBLISHER, COMPANION] {
        stream_errors(program);
    }
}

fn stream_errors(program: &str) {
    use std::io::Read;
    use std::net::Shutdown;
    use std::os::fd::OwnedFd;
    use std::os::unix::net::UnixStream;
    use std::os::unix::process::CommandExt;
    let root = std::env::temp_dir().join(format!("statement-{}", uuid::Uuid::new_v4()));
    fs::create_dir(&root).unwrap();
    let spool = root.join("spool");
    let writer = || {
        let mut cmd = Command::new(program);
        cmd.env_clear()
            .env("PATH", &root)
            .arg("inspector-materials-stream")
            .arg(&spool)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        cmd
    };
    // The input descriptor is checked before the argument count.
    for mut cmd in [writer(), {
        let mut extra = writer();
        extra.arg("extra");
        extra
    }] {
        let result = cmd.stdin(fs::File::open(&root).unwrap()).output().unwrap();
        assert_eq!(result.status.code(), Some(1));
        assert_eq!(
            result.stderr,
            b"lean-report-materials: <stdin> is a directory, cannot continue\n"
        );
        assert!(result.stdout.is_empty());
    }
    assert!(!spool.exists());

    fs::create_dir(&spool).unwrap();
    let dest = spool.join("0.statement.gz");
    let statement = || {
        let mut bytes = Vec::new();
        flate2::read::MultiGzDecoder::new(fs::File::open(&dest).unwrap())
            .read_to_end(&mut bytes)
            .unwrap();
        bytes
    };
    fs::write(&dest, b"previous").unwrap();
    // A concurrent fork can keep a pipe reader alive. Shut down the write
    // side so the acknowledgement fails with EPIPE even with a live reader.
    let (replies, _reader) = UnixStream::pair().unwrap();
    replies.shutdown(Shutdown::Write).unwrap();
    let mut child = writer()
        .stdout(OwnedFd::from(replies))
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"chunks\n1\nx0\nchunks\n1\ny0\ndone\n")
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&result.stderr)
            .starts_with(&format!("lean-report-materials: [Errno {}] ", libc::EPIPE))
    );
    assert_eq!(statement(), b"x");
    assert!(!spool.join("0.statement.gz.tmp").exists());
    assert!(!spool.join("1.statement.gz").exists());
    assert!(!spool.join("1.statement.gz.tmp").exists());
    fs::write(&dest, b"previous").unwrap();
    let mut limited = writer();
    // SAFETY: only change the child's file-size limit before exec.
    unsafe {
        limited.pre_exec(|| {
            let limit = libc::rlimit {
                rlim_cur: 1,
                rlim_max: 1,
            };
            if libc::setrlimit(libc::RLIMIT_FSIZE, &limit) == 0 {
                Ok(())
            } else {
                Err(std::io::Error::last_os_error())
            }
        });
    }
    for (mut cmd, success) in [(limited, false), (writer(), true)] {
        let mut child = cmd.stdin(Stdio::piped()).spawn().unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(b"chunks\n3\nabc0\ndone\n")
            .unwrap();
        let result = child.wait_with_output().unwrap();
        assert!(!spool.join("0.statement.gz.tmp").exists());
        assert_eq!(result.status.success(), success, "{result:?}");
        if success {
            assert_eq!(result.stdout, b"ok\ndone\n");
            assert!(result.stderr.is_empty());
            assert_eq!(statement(), b"abc");
        } else {
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
            assert!(
                String::from_utf8_lossy(&result.stderr)
                    .starts_with(&format!("lean-report-materials: [Errno {}] ", libc::EFBIG))
            );
            assert_eq!(fs::read(&dest).unwrap(), b"previous");
        }
    }
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn report_packer_keeps_the_zip_cause_and_prior_output() {
    for program in [PUBLISHER, COMPANION] {
        packer_errors(program);
    }
}

fn packer_errors(program: &str) {
    let root = std::env::temp_dir().join(format!("zip-cause-{}", uuid::Uuid::new_v4()));
    let modules = root.join(".lake/build/lean-inspector/modules");
    fs::create_dir_all(&modules).unwrap();
    fs::write(root.join("A.lean"), "source").unwrap();
    fs::write(modules.join("A.zip"), "bad zip").unwrap();
    fs::write(modules.join("A.zip.hash"), "0123456789abcdef").unwrap();
    fs::write(
        modules.join("A.zip.trace"),
        br#"{"outputs":"0123456789abcdef.zip","depHash":"fedcba9876543210"}"#,
    )
    .unwrap();
    let out = root.join(SHARD_ASSET);
    fs::write(&out, "prior").unwrap();
    let req = json!({
        "root":root, "output":out, "members":["A"], "fingerprint":INPUT,
        "modules":{"A":{"source":"A.lean","build":"build","report":true}}
    });
    // Validate all requested names before decoding even the first selected row.
    // Once they are valid, check artifacts in first-occurrence order.
    let mut ordered = req.clone();
    ordered["modules"]["Z"] = Value::Null;
    for (members, error) in [
        (json!([]), "empty module shard"),
        (json!(["Z", "Z", "Missing", "A/B"]), "'Missing'"),
        (json!(["Z", "A/B", "Missing"]), "invalid Report module path"),
    ] {
        ordered["members"] = members;
        rejects(
            run_json(program, "pack-report-shard", &[], &ordered),
            1,
            error,
        );
        assert_eq!(fs::read(&out).unwrap(), b"prior");
    }
    ordered["modules"]["Z"] = req["modules"]["A"].clone();
    ordered["members"] = json!(["Z", "A", "Z"]);
    rejects(
        run_json(program, "pack-report-shard", &[], &ordered),
        1,
        "missing module report, hash or trace: Z",
    );
    let invoke = |req: &Value| {
        let result = run_json(program, "pack-report-shard", &[], req);
        assert_eq!(result.status.code(), Some(1));
        assert_eq!(result.stderr, b"invalid report ZIP for A\n");
        assert_eq!(fs::read(&out).unwrap(), b"prior");
        result.stdout
    };
    let detail = b"{\"bad_zip_file\":\"File is not a zip file\"}\n";
    ordered["members"] = json!(["A", "Z", "A"]);
    assert_eq!(invoke(&ordered), detail);
    assert_eq!(invoke(&req), detail);
    // The trace is checked first. Repairing it must expose the ZIP error again.
    let trace = modules.join("A.zip.trace");
    let saved = fs::read(&trace).unwrap();
    fs::write(&trace, [0xff]).unwrap();
    let invalid = run_json(program, "pack-report-shard", &[], &req);
    assert_eq!(invalid.status.code(), Some(1));
    assert_eq!(invalid.stdout, b"{\"trace_bytes\":[255]}\n");
    assert_eq!(fs::read(&out).unwrap(), b"prior");
    fs::write(&trace, saved).unwrap();
    assert_eq!(invoke(&req), detail);
    // An intact, stored inner directory cannot repair the outer trailer.
    let mut nested = Vec::from(*b"PK\x05\x06");
    nested.resize(22, 0);
    let mut zip = zip::ZipWriter::new(std::io::Cursor::new(Vec::new()));
    let stored =
        zip::write::SimpleFileOptions::default().compression_method(zip::CompressionMethod::Stored);
    zip.start_file("raw-lean-report.json.materials.zip", stored)
        .unwrap();
    zip.write_all(&nested).unwrap();
    let data = zip.finish().unwrap().into_inner();
    fs::write(modules.join("A.zip"), &data[..data.len() - 4]).unwrap();
    assert_eq!(invoke(&req), detail);
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn lake_members_match_the_prebuilt_report_request() {
    for program in [PUBLISHER, COMPANION] {
        member_contract(program);
    }
}

fn member_contract(program: &str) {
    let members = |request: Value| run_json(program, "report-facet-members", &[], &request);
    let check = |request, expected: &[u8]| {
        let out = members(request);
        assert!(out.status.success(), "{out:?}");
        assert!(out.stderr.is_empty());
        assert_eq!(out.stdout, expected);
    };
    check(
        json!([["Z", "A", "A"], ["M", "A", "M"]]),
        br#"{"reports": ["A", "Z"], "inputs": ["A", "M", "Z"], "prebuilt": true}"#,
    );
    check(
        json!([["😀", "A.α"], ["中", "Q\"\\\n"]]),
        br#"{"reports": ["A.\u03b1", "\ud83d\ude00"], "inputs": ["A.\u03b1", "Q\"\\\n", "\u4e2d", "\ud83d\ude00"], "prebuilt": true}"#,
    );
    check(
        json!([["\u{10000}", "\u{e000}", "\u{7f}"], []]),
        br#"{"reports": ["\u007f", "\ue000", "\ud800\udc00"], "inputs": ["\u007f", "\ue000", "\ud800\udc00"], "prebuilt": true}"#,
    );
    // Distinct module spellings must survive sorting and repeated overlaps.
    check(
        json!([["M.é", "M.e\u{301}", "M.é"], ["M.é", "M", "M.e", "M.e\u{301}", "M"]]),
        br#"{"reports": ["M.e\u0301", "M.\u00e9"], "inputs": ["M", "M.e", "M.e\u0301", "M.\u00e9"], "prebuilt": true}"#,
    );
    for request in [json!([["A"], [1]]), json!([["A"]]), json!([[], ["input"]])] {
        let out = members(request);
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        assert!(!out.stderr.is_empty());
    }
    check(
        json!([["Z"], ["A", "Z"]]),
        br#"{"reports": ["Z"], "inputs": ["A", "Z"], "prebuilt": true}"#,
    );
}

fn release_request() -> Value {
    let version = format!("lean-modules-{COMMIT}");
    json!({
        "version": version,
        "source": COMMIT,
        "kind": "compiler",
        "release": {
            "tag_name": version,
            "draft": false,
            "prerelease": false,
            "assets": [
                {"id": 11, "name": "index.json", "label": "verified-compiler-index"},
                {"id": 12, "name": "compiler-plan-v2.json"},
                {"id": 13, "name": SHARD_ASSET},
            ],
        },
        "reference": {
            "ref": format!("refs/tags/{version}"),
            "object": {"type": "commit", "sha": COMMIT},
        }
    })
}

#[test]
fn promotes_only_the_regular_release_at_the_addressed_commit() {
    let request = release_request();
    let assets = admitted(run("release", &[], &request));
    assert_eq!(assets[SHARD_ASSET]["id"], 13);

    for (pointer, substitute) in [
        ("/release/tag_name", json!("different-tag")),
        ("/release/draft", json!(true)),
        ("/release/prerelease", json!(true)),
        ("/reference/ref", json!("refs/tags/different-tag")),
        ("/reference/object/type", json!("tag")),
        ("/reference/object/sha", json!(OTHER)),
    ] {
        let mut changed = request.clone();
        *changed.pointer_mut(pointer).unwrap() = substitute;
        rejects(
            run("release", &[], &changed),
            1,
            "release does not identify the published source",
        );
    }

    let mut changed = request.clone();
    changed["release"]["assets"][0]["label"] = json!("verified-report-index");
    rejects(
        run("release", &[], &changed),
        2,
        "promotion requires the rolling publication reader",
    );

    let mut changed = request.clone();
    changed["release"]["assets"]
        .as_array_mut()
        .unwrap()
        .remove(1);
    rejects(
        run("release", &[], &changed),
        2,
        "publication does not supply a compiler DAG",
    );

    let mut changed = request.clone();
    changed["release"]["assets"][2]["name"] = json!("index.json");
    rejects(run("release", &[], &changed), 1, "duplicate release asset");

    let mut report = request;
    let version = format!("lean-modules-{COMMIT}-report");
    report["version"] = json!(version);
    report["kind"] = json!("report");
    report["release"]["tag_name"] = json!(version);
    report["release"]["assets"] = json!([
        {"id": 15, "name":"index.json", "label":"verified-report-index"}
    ]);
    report["reference"]["ref"] = json!(format!("refs/tags/{version}"));
    assert_eq!(
        admitted(run("release", &[], &report))["index.json"]["id"],
        15
    );
}

struct Fixture {
    directory: PathBuf,
    request: Value,
    index: Value,
    plan: Value,
}

impl Fixture {
    fn new() -> Self {
        let directory =
            std::env::temp_dir().join(format!("lean-publication-fixture-{}", std::process::id()));
        fs::create_dir(&directory).unwrap();

        let version = format!("lean-modules-{COMMIT}");
        let environment = json!(["fixture-lean", [format!("{OTHER}/linux-x64")], ""]);
        let header = json!({
            "schema": "lean-module-shards-v1",
            "kind": "compiler",
            "source": COMMIT,
            "version": version,
            "mathlib": OTHER,
        });
        let mut index = header.clone();
        index["targets"] = json!({MODULE: {"key": INPUT, "shard": "partition-7"}});
        index["shards"] = json!({"partition-7": {
            "version": version,
            "asset": SHARD_ASSET,
            "sha256": INPUT,
            "bytes": 42,
        }});
        let mut plan = header;
        plan["targets"] = json!({MODULE: {"key": INPUT, "deps": []}});
        plan["compiler_dag"] = json!({
            "environment": environment,
            "modules": {MODULE: ["trureturing", SOURCE, ".", [], false, [], false]},
        });
        let request = json!({
            "module": MODULE,
            "version": version,
            "assets": {SHARD_ASSET: {"name": SHARD_ASSET, "id": 13}},
            "checkout": {
                "source": COMMIT,
                "environment": environment,
                "input": {"source": SOURCE, "compiler_input": INPUT},
            },
        });
        Self {
            directory,
            request,
            index,
            plan,
        }
    }

    fn run(&self, index: &Value, plan: &Value, request: &Value) -> Output {
        let index_path = self.directory.join("index.json");
        let plan_path = self.directory.join("plan.json");
        fs::write(&index_path, serde_json::to_vec(index).unwrap()).unwrap();
        fs::write(&plan_path, serde_json::to_vec(plan).unwrap()).unwrap();
        run("compiler", &[&index_path, &plan_path], request)
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.directory).unwrap();
    }
}

#[test]
fn selects_the_named_compiler_shard_with_current_inputs() {
    let fixture = Fixture::new();
    let selected = admitted(fixture.run(&fixture.index, &fixture.plan, &fixture.request));
    assert_eq!(selected["asset"]["id"], 13);
    assert_eq!(selected["sha256"], INPUT);
    assert_eq!(selected["bytes"], 42);
    assert_eq!(
        selected["plan"]["compiler_dag"]["environment"],
        fixture.request["checkout"]["environment"]
    );

    let mut index = fixture.index.clone();
    index["targets"][MODULE]["key"] = json!("legacy-target-key");
    index["targets"][MODULE]["compiler_input"] = json!(INPUT);
    admitted(fixture.run(&index, &fixture.plan, &fixture.request));

    for (field, value) in [
        ("schema", json!("different-schema")),
        ("kind", json!("report")),
        ("source", json!(OTHER)),
        ("version", json!("different-version")),
        ("mathlib", json!(COMMIT)),
    ] {
        let mut plan = fixture.plan.clone();
        plan[field] = value;
        rejects(
            fixture.run(&fixture.index, &plan, &fixture.request),
            1,
            "compiler publication identity mismatch",
        );
    }

    let mut plan = fixture.plan.clone();
    plan["compiler_dag"]["environment"][2] = json!("changed-elan");
    rejects(
        fixture.run(&fixture.index, &plan, &fixture.request),
        1,
        "compiler inputs do not match the published plan",
    );
    let mut plan = fixture.plan.clone();
    plan["targets"][MODULE]["key"] = json!("different-transitive-key");
    rejects(
        fixture.run(&fixture.index, &plan, &fixture.request),
        1,
        "compiler inputs do not match the published plan",
    );
    let mut index = fixture.index.clone();
    index["targets"].as_object_mut().unwrap().remove(MODULE);
    rejects(
        fixture.run(&index, &fixture.plan, &fixture.request),
        1,
        "compiler inputs do not match the published plan",
    );

    let mut plan = fixture.plan.clone();
    plan["targets"][MODULE]["deps"] = json!(["D5.Imported"]);
    rejects(
        fixture.run(&fixture.index, &plan, &fixture.request),
        2,
        "module has dependency or backend obligations",
    );
    for (slot, value) in [
        (0, json!("another-package")),
        (1, json!("D5/Other.lean")),
        (2, json!("another-build")),
        (3, json!(["extra-build"])),
        (4, json!(true)),
        (5, json!(["shared-build"])),
        (6, json!(true)),
    ] {
        let mut plan = fixture.plan.clone();
        plan["compiler_dag"]["modules"][MODULE][slot] = value;
        rejects(
            fixture.run(&fixture.index, &plan, &fixture.request),
            2,
            "module has dependency or backend obligations",
        );
    }

    let mut index = fixture.index.clone();
    index["shards"]["partition-7"]["version"] = json!("different-owner");
    rejects(
        fixture.run(&index, &fixture.plan, &fixture.request),
        2,
        "shard uses a separate publication owner",
    );
    let mut request = fixture.request.clone();
    request["assets"] = json!({});
    rejects(
        fixture.run(&fixture.index, &fixture.plan, &request),
        2,
        "shard uses a separate publication owner",
    );
}

#[test]
fn promotion_follows_both_restores_and_retirement_follows_readback() {
    let valid = vec![
        json!({"observed":"staged","tag":"current","bytes":100}),
        json!({"observed":"draft","tag":"current","draft":true,"id":7}),
        json!({"observed":"scoped","bytes":10,"modules":2,"identical":true}),
        json!({"observed":"restored","installed":true}),
        json!({"observed":"published","tag":"current","draft":false,"confirmed":true,"physical":true,"previous":"previous"}),
    ];
    let exercise = |observations: &[Value]| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .arg("--verification-write-sequence")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        // Refusal closes stdin immediately. Send the small fixture as a single pipe write.
        let mut input = Vec::new();
        for item in observations {
            writeln!(&mut input, "{item}").unwrap();
        }
        child.stdin.take().unwrap().write_all(&input).unwrap();
        let result = child.wait_with_output().unwrap();
        (
            result.status.success(),
            String::from_utf8(result.stdout).unwrap(),
        )
    };
    assert_eq!(
        exercise(&valid),
        (
            true,
            "upload-draft\nrestore-scoped\nrestore-full\npromote\nretire\n".into()
        )
    );
    for (step, key, value, refused) in [
        (1, "tag", json!("other"), "restore-scoped"),
        (1, "id", json!(0), "restore-scoped"),
        (1, "draft", json!(false), "restore-scoped"),
        (2, "bytes", json!(100), "restore-full"),
        (2, "identical", json!(false), "restore-full"),
        (3, "installed", json!(false), "promote"),
        (4, "confirmed", json!(false), "retire"),
        (4, "tag", json!("other"), "retire"),
    ] {
        let mut rows = valid.clone();
        rows[step][key] = value;
        let (success, commands) = exercise(&rows);
        assert!(
            !success && !commands.lines().any(|s| s == refused),
            "{commands}"
        );
    }
    for (key, value) in [("previous", json!("")), ("physical", json!(false))] {
        let mut rows = valid.clone();
        rows[4][key] = value;
        let (success, commands) = exercise(&rows);
        assert!(success && commands.ends_with("finish\n"));
    }
}

#[test]
fn public_preflight_preserves_source_and_package_precedence_without_tools() {
    let root = std::env::temp_dir().join(format!("public-preflight-test-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let manifest = root.join("lake-manifest.json");
    let reason = |reference: &str| {
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .current_dir(&root)
            .env("STRATALINT_CACHE_REPO", "The-Omega-Institute/TRURETURING")
            .env("TRURETURING_MAINTENANCE_LOG_DIR", root.join("journal"))
            .env("PATH", root.join("no-tools"))
            .env_remove("TRURETURING_REG_CONFIG_DIR")
            .args(["public-production-preflight", ".", reference, ""])
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(2), "{result:?}");
        let line = String::from_utf8(result.stdout).unwrap();
        let receipt: Value =
            serde_json::from_str(line.trim().strip_prefix("LEAN_CACHE_PUBLISH ").unwrap()).unwrap();
        assert_eq!(receipt["status"], "failed");
        receipt["reason"].as_str().unwrap().to_owned()
    };
    assert_eq!(
        reason("refs/heads/dev"),
        "explicit source parameters require verification mode"
    );
    assert!(!root.join("build").exists());
    fs::create_dir(root.join("Meta")).unwrap();
    fs::write(root.join("Meta/tools-release.json"), "{}").unwrap();
    fs::write(&manifest, r#"{"packages":[null]}"#).unwrap();
    assert_eq!(reason(""), "manifest packages must be an array of objects");
    assert!(root.join("build/tools-releases/install.lock").is_file());
    fs::write(
        &manifest,
        json!({"packages":[{}, {"name":"mathlib","rev":"0".repeat(40)}]}).to_string(),
    )
    .unwrap();
    assert_eq!(
        reason(""),
        "shared Lean cache publication requires Cache Release Publish"
    );
    fs::write(
        &manifest,
        json!({"packages":[{"name":"mathlib","rev":"A".repeat(40)}]}).to_string(),
    )
    .unwrap();
    assert_eq!(
        reason(""),
        "manifest requires exactly one mathlib package with a resolved 40-hex revision"
    );
    let records = fs::read_to_string(root.join("journal/lean-cache-publish.jsonl")).unwrap();
    assert_eq!(records.lines().count(), 16);
    let rows: Vec<Value> = records
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    for run in rows.chunks_exact(4) {
        assert_eq!(run[0]["event"], "run_started");
        assert_eq!(run[1]["event"], "operation_started");
        assert_eq!(run[2]["event"], "operation_finished");
        assert_eq!(run[3]["event"], "run_finished");
        assert_eq!(run[3]["exit_code"], 2);
        assert_eq!(run[3]["reason_code"], "ValueError");
        assert_eq!(run[0]["run_id"].as_str().unwrap().len(), 32);
        assert!(run.iter().all(|r| r["run_id"] == run[0]["run_id"]));
    }
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn public_preflight_lock_precedes_source_and_recovers_without_python() {
    use std::os::unix::fs::{PermissionsExt, symlink};
    let root = std::env::temp_dir().join(format!("preflight-guard-{}", std::process::id()));
    let config = root.join("config");
    let cache = root.join("build/tools-releases");
    fs::create_dir_all(&config).unwrap();
    fs::write(config.join("reg-workspace.toml"), "").unwrap();
    fs::create_dir_all(&cache).unwrap();
    let journal = root.join("logs");
    let check = |destination: &str, source: &str| {
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .current_dir(&root)
            .env("PATH", root.join("no-tools"))
            .env("STRATALINT_CACHE_REPO", destination)
            .env("TRURETURING_REG_CONFIG_DIR", &config)
            .env("TRURETURING_MAINTENANCE_LOG_DIR", &journal)
            .env("TRURETURING_MAINTENANCE_LOG_DIAGNOSTICS", "1")
            .env("TRURETURING_MAINTENANCE_RUN_ID", "outer")
            .args(["public-production-preflight", ".", "", source])
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(2), "{result:?}");
        let text = String::from_utf8(result.stdout).unwrap();
        assert!(
            text.starts_with("LEAN_CACHE_PUBLISH {\"status\":\"failed\",\"reason\":"),
            "{text}"
        );
        let value: Value =
            serde_json::from_str(text.trim_start_matches("LEAN_CACHE_PUBLISH ")).unwrap();
        (
            value["reason"].as_str().unwrap().to_owned(),
            String::from_utf8(result.stderr).unwrap(),
        )
    };
    let lock = cache.join("install.lock");
    let owner = fs::File::create(&lock).unwrap();
    owner.lock().unwrap();
    assert_eq!(
        check("other", "source").0,
        "tools installation guard is busy"
    );
    // A concurrent child can still hold a duplicate descriptor before exec.
    owner.unlock().unwrap();
    drop(owner);
    assert_eq!(
        check("other", "source").0,
        "public production preflight requires the shared destination"
    );
    let shared = "the-omega-institute/trureturing";
    assert!(check(shared, "").0.contains("lake-manifest.json"));
    let path = journal.join("lean-cache-publish.jsonl");
    assert_eq!(
        fs::metadata(&path).unwrap().permissions().mode() & 0o777,
        0o600
    );
    let log = fs::read_to_string(&path).unwrap();
    let end: Value = serde_json::from_str(log.lines().last().unwrap()).unwrap();
    assert_eq!(end["parent_run_id"], "outer");
    assert_eq!(end["reason_code"], "FileNotFoundError");
    let held = fs::OpenOptions::new().append(true).open(&path).unwrap();
    held.lock().unwrap();
    let (busy, diagnostic) = check(shared, "ref");
    assert_eq!(busy, "explicit source parameters require verification mode");
    assert!(diagnostic.contains("MAINTENANCE_LOG_WARNING event=run_started"));
    assert_eq!(fs::read_to_string(&path).unwrap(), log);
    held.unlock().unwrap();
    drop(held);
    assert_eq!(check(shared, "ref").0, busy);
    assert_eq!(fs::read_to_string(&path).unwrap().lines().count(), 16);
    fs::create_dir(root.join("lake-manifest.json")).unwrap();
    assert!(check(shared, "").0.contains("regular lake-manifest.json"));
    fs::remove_dir(root.join("lake-manifest.json")).unwrap();
    for (body, expected) in [
        (
            "{",
            "Expecting property name enclosed in double quotes: line 1 column 2 (char 1)",
        ),
        ("", "Expecting value: line 1 column 1 (char 0)"),
        (
            "{\n  \"packages\": }",
            "Expecting value: line 2 column 15 (char 16)",
        ),
        (
            "{\"\u{03b1}\":?}",
            "Expecting value: line 1 column 6 (char 5)",
        ),
    ] {
        fs::write(root.join("lake-manifest.json"), body).unwrap();
        assert_eq!(check(shared, "").0, expected);
    }
    fs::remove_file(&lock).unwrap();
    symlink(config.join("reg-workspace.toml"), &lock).unwrap();
    assert!(check(shared, "ref").0.contains("install.lock"));
    fs::remove_file(&lock).unwrap();
    let fifo = std::ffi::CString::new(lock.as_os_str().as_encoded_bytes()).unwrap();
    // SAFETY: the NUL-terminated name remains live throughout mkfifo.
    assert_eq!(unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) }, 0);
    assert!(check(shared, "ref").0.contains("install.lock"));
    fs::remove_file(&lock).unwrap();
    assert_eq!(check(shared, "ref").0, busy);
    fs::remove_dir_all(&cache).unwrap();
    symlink(&config, &cache).unwrap();
    assert!(check(shared, "ref").0.contains("unexpected symbolic link"));
    fs::remove_file(&cache).unwrap();
    fs::remove_dir_all(&journal).unwrap();
    fs::write(&journal, "occupied").unwrap();
    let (reason, error) = check(shared, "ref");
    assert_eq!(
        reason,
        "explicit source parameters require verification mode"
    );
    assert!(error.contains("MAINTENANCE_LOG_WARNING event=initialize"));
    assert_eq!(fs::read_to_string(&journal).unwrap(), "occupied");
    fs::remove_dir_all(root).unwrap();
}

fn v4_exchange(command: &str, words: &[&str]) -> (bool, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
        .arg(command)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    for word in words {
        writeln!(input, "{}", json!(word)).unwrap();
    }
    drop(input);
    let output = child.wait_with_output().unwrap();
    (
        output.status.success(),
        String::from_utf8(output.stdout).unwrap(),
    )
}

#[test]
fn custom_v4_publication_observes_promotion_and_readback_before_retention() {
    let exchange = |words: &[&str]| v4_exchange("--custom-v4-sequence", words);
    let sequence = [
        "source",
        "missing",
        "packed",
        "created",
        "uploaded",
        "promoted",
        "confirmed",
    ];
    assert_eq!(
        exchange(&sequence),
        (
            true,
            "inspect-release\npack\ncreate\nupload\npromote\nread-back\nprune\n".into()
        )
    );
    assert_eq!(
        exchange(&["source", "existing", "validated"]),
        (true, "inspect-release\nvalidate-existing\nexists\n".into())
    );
    assert_eq!(
        exchange(&["source", "draft"]),
        (true, "inspect-release\nrefuse-draft\n".into())
    );
    for (i, code) in [2, 0, 2, 0, 0, 0, 0].into_iter().enumerate() {
        let mut failures = sequence[..i].to_vec();
        failures.push("failed");
        let (ok, commands) = exchange(&failures);
        assert!(ok);
        assert_eq!(commands.lines().last(), Some(code.to_string().as_str()));
        failures.pop();
        failures.push("confirmed");
        let (ok, commands) = exchange(&failures);
        if i < 6 {
            assert!(!ok && !commands.lines().any(|line| line == "prune"));
        }
    }
}

#[test]
fn candidate_v4_requires_a_newly_installed_snapshot() {
    let exchange = |words: &[&str]| v4_exchange("--candidate-v4-sequence", words);
    let facts = [
        "source",
        "missing",
        "packed",
        "created",
        "uploaded",
        "promoted",
        "installed",
    ];
    assert_eq!(
        exchange(&facts),
        (
            true,
            "inspect-release\npack\ncreate\nupload\npromote\nrecover\nfinish\n".into()
        )
    );
    assert_eq!(
        exchange(&["source", "existing"]),
        (true, "inspect-release\nrefuse-existing\n".into())
    );
    for count in 0..facts.len() {
        let mut prefix = facts[..count].to_vec();
        prefix.push("failed");
        let (ok, commands) = exchange(&prefix);
        assert!(ok && commands.ends_with("1\n") && !commands.lines().any(|word| word == "finish"));
        prefix.pop();
        prefix.push("confirmed");
        assert!(!exchange(&prefix).0);
    }
}

#[test]
fn cold_support_skips_an_absent_compile_action() {
    let root = std::env::temp_dir().join(format!("cold-support-test-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let output_path = root.join("output");
    fs::write(&output_path, "existing=1\n").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
        .args(["cold-compiler-support", "--sparse-consumer", COMMIT])
        .env("GITHUB_OUTPUT", &output_path)
        .env_remove("GITHUB_REPOSITORY")
        .current_dir(&root)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fs::read_to_string(output_path).unwrap(), "existing=1\n");
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn catalog_requires_no_python_and_never_creates_on_interruption() {
    use std::os::unix::fs::PermissionsExt;
    let root = std::env::temp_dir().join(format!("catalog-{}", uuid::Uuid::new_v4()));
    fs::create_dir(&root).unwrap();
    let script = |name: &str, text: &str| {
        let file = root.join(name);
        fs::write(&file, text).unwrap();
        fs::set_permissions(&file, fs::Permissions::from_mode(0o700)).unwrap();
    };
    script("git", "#!/bin/sh\necho \"$SHA\"\n");
    script(
        "curl",
        r#"#!/bin/sh
set -eu
[ -z "${GH_TOKEN-}${GITHUB_TOKEN-}" ] 2>/dev/null || exit 2
case "$*" in *fixture-secret*) exit 3;; esac
IFS= read -r authorization
[ "$authorization" = 'Authorization: Bearer fixture-secret' ] || exit 4
case "$*" in
    *"--request POST"*) method=POST ;;
    *"--request GET"*) method=GET ;;
    *) exit 5 ;;
esac
echo "$method" >> requests
case "$CASE" in
    interrupted) exit 18 ;;
    denied) printf 'HTTP/2 403\r\n\r\n{"message":"denied"}' ;;
    new)
        if [ "$method" = GET ]; then
            printf 'HTTP/2 404\r\n\r\n{"status":"404"}'
        else
            printf 'HTTP/2 201\r\n\r\n%s' "$RELEASE"
        fi ;;
    *) exit 6 ;;
esac
"#,
    );
    let mut command = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
    command
        .env_clear()
        .current_dir(&root)
        .env("PATH", &root)
        .env("SHA", COMMIT)
        .env("GH_TOKEN", "fixture-secret")
        .env("GITHUB_TOKEN", "lower-precedence")
        .env(
            "RELEASE",
            json!({"id":7,"tag_name":format!("lean-modules-{COMMIT}"),"draft":false,"assets":[]})
                .to_string(),
        )
        .args(["open-release-catalog", "--repository", "."]);
    for (case, code, trace, reason) in [
        ("interrupted", 1, "GET\n", "GitHub connection interrupted"),
        ("denied", 1, "GET\n", "HTTP 403"),
        ("new", 0, "GET\nPOST\n", ""),
    ] {
        let output = command.env("CASE", case).output().unwrap();
        assert_eq!(output.status.code(), Some(code), "{case}: {output:?}");
        assert_eq!(fs::read_to_string(root.join("requests")).unwrap(), trace);
        fs::remove_file(root.join("requests")).unwrap();
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(
            stderr.contains(reason) && !stderr.contains("fixture-secret"),
            "{stderr}"
        );
        assert_eq!(output.stdout.is_empty(), code != 0);
    }
    fs::remove_dir_all(root).unwrap();
}

mod compiler_progress {
    use super::{COMMIT, Command, OTHER, PathBuf, Value, fs, json};
    use sha2::{Digest, Sha256};
    use std::time::{Duration, UNIX_EPOCH};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const HASH: &str = "0123456789abcdef";
    const TRACE: &str = "reg/lib/lean/Example.trace";
    const PRODUCTS: [&str; 3] = [
        "reg/lib/lean/Example.olean",
        "reg/lib/lean/Example.ilean",
        "reg/ir/Example.c",
    ];
    const EMPTY: &str = "LEAN_REPORT_PROGRESS groups=0 bytes=0\n";

    struct Progress {
        root: PathBuf,
        build: PathBuf,
        directory: PathBuf,
    }

    impl Drop for Progress {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    impl Progress {
        fn new() -> Result<Self> {
            let root = std::env::temp_dir().join(format!("progress-{}", uuid::Uuid::new_v4()));
            fs::create_dir(&root)?;
            let fixture = Self {
                build: root.join(".lake/build"),
                directory: root.join("runner/progress"),
                root,
            };
            fs::create_dir_all(&fixture.build)?;
            fs::create_dir(fixture.root.join("runner"))?;
            fs::create_dir(fixture.root.join("empty-bin"))?;
            Ok(fixture)
        }

        fn baseline(&self) -> PathBuf {
            self.root.join("runner/report-preparation-baseline.json")
        }

        fn run(&self, op: &str, code: i32, overrides: &[(&str, &str)]) -> Result<String> {
            let output = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
                .env_clear()
                .env("HOME", &self.root)
                .env("PATH", self.root.join("empty-bin"))
                .env("GITHUB_REPOSITORY", "the-omega-institute/trureturing")
                .env("GITHUB_REF", "refs/heads/dev")
                .env("GITHUB_SHA", COMMIT)
                .env("GITHUB_RUN_ID", "123")
                .env("RUNNER_OS", "Linux")
                .env("RUNNER_ARCH", "ARM64")
                .env("PROJECT_SEED", "project")
                .env("DEPENDENCY_SEED", "dependency")
                .envs(overrides.iter().copied())
                .current_dir(self.root.join("runner"))
                .args(["compiler-progress", op])
                .arg(&self.root)
                .arg(&self.directory)
                .output()?;
            assert_eq!(output.status.code(), Some(code), "{op}: {output:?}");
            if code == 0 {
                assert!(output.stderr.is_empty(), "{op}: {output:?}");
                Ok(String::from_utf8(output.stdout)?)
            } else {
                assert!(output.stdout.is_empty(), "{op}: {output:?}");
                Ok(String::from_utf8(output.stderr)?)
            }
        }

        fn write(&self, name: &str, data: &str, second: u64) -> Result<()> {
            let path = self.build.join(name);
            fs::create_dir_all(path.parent().ok_or("missing build directory")?)?;
            fs::write(&path, data)?;
            fs::File::open(path)?.set_modified(UNIX_EPOCH + Duration::from_secs(second))?;
            Ok(())
        }

        fn module(&self) -> Result<()> {
            for name in PRODUCTS {
                self.write(name, name, 100)?;
                self.write(&format!("{name}.hash"), HASH, 100)?;
            }
            let outputs = json!({
                "o": [format!("{HASH}.olean")],
                "i": format!("{HASH}.ilean"),
                "c": format!("{HASH}.c")
            });
            self.write(TRACE, &json!({"outputs": outputs}).to_string(), 100)
        }

        fn checkpoint(&self) -> Result<Vec<u8>> {
            assert_eq!(self.run("mark", 0, &[])?, "");
            self.module()?;
            let saved = self.run("save", 0, &[])?;
            let bytes = fs::read(self.directory.join("outputs.tar.gz"))?;
            assert_eq!(
                saved,
                format!(
                    "LEAN_REPORT_PROGRESS groups=1 files=7 bytes={}\n",
                    bytes.len()
                )
            );
            Ok(bytes)
        }
    }

    #[test]
    fn checkpoint_excludes_writers_in_the_same_checkout_across_homes() -> Result<()> {
        let f = Progress::new()?;
        f.checkpoint()?;
        let before = fs::read(f.baseline())?;
        let other = Progress::new()?;
        let different = [("HOME", other.root.to_str().unwrap())];
        let owner = fs::File::open(&f.root)?;
        owner.try_lock()?;
        for op in ["mark", "save", "restore"] {
            for environment in [&[][..], &different[..]] {
                let error = f.run(op, 1, environment)?;
                assert!(error.contains("busy"), "{op}: {error}");
            }
        }
        assert_eq!(before, fs::read(f.baseline())?);
        assert_eq!(other.run("mark", 0, &[])?, "");
        assert!(
            f.run("restore", 1, &[("GITHUB_SHA", OTHER)])?
                .contains("different source")
        );
        assert!(
            f.run("restore", 0, &[("PROJECT_SEED", "other")])?
                .contains("native-seed-changed")
        );
        owner.unlock()?;

        owner.try_lock_shared()?;
        assert_eq!(f.run("mark", 0, &different)?, "");
        assert_eq!(f.run("save", 0, &different)?, EMPTY);
        f.write(PRODUCTS[0], "untouched", 101)?;
        assert!(f.run("restore", 1, &different)?.contains("busy"));
        assert_eq!(fs::read_to_string(f.build.join(PRODUCTS[0]))?, "untouched");
        owner.unlock()?;
        assert!(f.run("restore", 0, &different)?.contains("restored=7"));
        assert_eq!(fs::read_to_string(f.build.join(PRODUCTS[0]))?, PRODUCTS[0]);
        assert!(!f.root.join(".cache").exists());
        assert!(!other.root.join(".cache").exists());
        Ok(())
    }

    #[test]
    fn checkpoint_needs_neither_a_home_cache_nor_an_existing_lake_directory() -> Result<()> {
        let f = Progress::new()?;
        fs::remove_dir_all(f.root.join(".lake"))?;
        fs::write(f.root.join(".cache"), "user file")?;
        for invalid in ["", "Mark", "save ", "restored"] {
            assert!(f.run(invalid, 2, &[])?.contains("usage: compiler-progress"));
        }
        assert!(!f.baseline().exists());
        assert_eq!(f.run("mark", 0, &[])?, "");
        assert!(!f.root.join(".lake").exists());
        f.module()?;
        assert!(f.run("save", 0, &[])?.contains("files=7"));
        let archive = f.directory.join("outputs.tar.gz");
        let bytes = fs::read(&archive)?;
        fs::write(&archive, "damage")?;
        assert!(f.run("restore", 1, &[])?.contains("digest mismatch"));
        let owner = fs::File::open(&f.root)?;
        owner.try_lock()?;
        owner.unlock()?;
        fs::write(archive, bytes)?;
        assert!(f.run("restore", 0, &[])?.contains("restored=7"));
        assert_eq!(fs::read(f.root.join(".cache"))?, b"user file");
        Ok(())
    }

    #[test]
    fn restores_only_finished_changes_since_mark() -> Result<()> {
        use std::os::unix::fs::MetadataExt;

        let f = Progress::new()?;
        f.write("bin/seed", "original", 99)?;
        f.write("bin/seed.hash", HASH, 99)?;
        f.write("bin/seed.trace", &format!(r#"{{"outputs":"{HASH}"}}"#), 100)?;
        let bytes = f.checkpoint()?;
        let trace = fs::metadata(f.build.join("bin/seed.trace"))?;
        let baseline: Value = serde_json::from_slice(&fs::read(f.baseline())?)?;
        assert_eq!(
            baseline,
            json!({"bin/seed.trace": [trace.ino(), trace.len(), 100_000_000_000u64]})
        );
        let manifest: Value =
            serde_json::from_slice(&fs::read(f.directory.join("manifest.json"))?)?;
        assert_eq!(
            manifest,
            json!({
                "identity": {
                    "GITHUB_REPOSITORY": "the-omega-institute/trureturing",
                    "GITHUB_REF": "refs/heads/dev", "GITHUB_SHA": COMMIT,
                    "GITHUB_RUN_ID": "123", "RUNNER_OS": "Linux", "RUNNER_ARCH": "ARM64"
                },
                "seeds": {"PROJECT_SEED": "project", "DEPENDENCY_SEED": "dependency"},
                "sha256": format!("{:x}", Sha256::digest(&bytes)), "files": 7, "groups": 1
            })
        );
        let original = fs::read(f.build.join(TRACE))?;
        fs::remove_dir_all(f.build.join("reg"))?;
        f.write(PRODUCTS[0], "replace me", 101)?;
        f.write("bin/seed", "keep me", 101)?;
        assert_eq!(
            f.run("restore", 0, &[])?,
            format!("LEAN_REPORT_PROGRESS restored=7 bytes={}\n", bytes.len())
        );
        assert_eq!(fs::read(f.build.join(TRACE))?, original);
        for name in PRODUCTS {
            assert_eq!(fs::read_to_string(f.build.join(name))?, name);
            assert_eq!(
                fs::read_to_string(f.build.join(format!("{name}.hash")))?,
                HASH
            );
        }
        assert_eq!(fs::read_to_string(f.build.join("bin/seed"))?, "keep me");
        Ok(())
    }

    #[test]
    fn unchanged_and_incomplete_groups_preserve_the_previous_checkpoint() -> Result<()> {
        let f = Progress::new()?;
        let archive = f.checkpoint()?;
        let record = f.directory.join("manifest.json");
        let manifest = fs::read(&record)?;
        assert_eq!(f.run("mark", 0, &[])?, "");
        let unchanged = || -> Result<()> {
            assert_eq!(f.run("save", 0, &[])?, EMPTY);
            assert_eq!(fs::read(&record)?, manifest);
            assert_eq!(fs::read(f.directory.join("outputs.tar.gz"))?, archive);
            Ok(())
        };
        unchanged()?;
        f.write("bin/broken.trace", "{", 101)?;
        let trace = fs::read_to_string(f.build.join(TRACE))?;
        f.write(TRACE, &trace, 101)?;
        f.write("reg/ir/Example.c.hash", "ffffffffffffffff", 101)?;
        unchanged()?;
        f.write("reg/ir/Example.c.hash", HASH, 102)?;
        unchanged()?;
        f.write(TRACE, &trace, 102)?;

        fs::write(f.baseline(), "{")?;
        assert!(!f.run("save", 1, &[])?.is_empty());
        assert_eq!(fs::read(record)?, manifest);
        assert_eq!(fs::read(f.directory.join("outputs.tar.gz"))?, archive);
        Ok(())
    }

    #[test]
    fn identity_precedes_seed_skip_and_archive_validation() -> Result<()> {
        let f = Progress::new()?;
        f.checkpoint()?;
        f.write(PRODUCTS[0], "local", 101)?;
        let archive = f.directory.join("outputs.tar.gz");
        fs::write(&archive, "damaged")?;
        for seed in ["PROJECT_SEED", "DEPENDENCY_SEED"] {
            assert_eq!(
                f.run("restore", 0, &[(seed, "another")])?,
                "LEAN_REPORT_PROGRESS restored=0 reason=native-seed-changed\n"
            );
        }
        for (key, value) in [
            ("GITHUB_REPOSITORY", "other/repository"),
            ("GITHUB_REF", "refs/heads/other"),
            ("GITHUB_SHA", OTHER),
            ("GITHUB_RUN_ID", "456"),
            ("RUNNER_OS", "macOS"),
            ("RUNNER_ARCH", "X64"),
        ] {
            let error = f.run("restore", 1, &[(key, value), ("PROJECT_SEED", "another")])?;
            assert!(
                error.contains("different source, run or platform"),
                "{key}: {error}"
            );
        }
        let error = f.run("restore", 1, &[])?;
        assert!(error.contains("checkpoint digest mismatch"), "{error}");
        assert_eq!(fs::read_to_string(f.build.join(PRODUCTS[0]))?, "local");
        assert_eq!(fs::read_to_string(archive)?, "damaged");
        Ok(())
    }

    #[test]
    fn rejected_restore_leaves_existing_outputs_and_checkpoint_intact() -> Result<()> {
        let f = Progress::new()?;
        let archive = f.checkpoint()?;
        let record = f.directory.join("manifest.json");
        let manifest = fs::read(&record)?;
        let mut bad: Value = serde_json::from_slice(&manifest)?;
        bad["files"] = json!(8);
        fs::write(&record, serde_json::to_vec(&bad)?)?;
        let first = f.build.join("reg/ir/Example.c");
        fs::write(&first, "local")?;
        let error = f.run("restore", 1, &[])?;
        assert!(error.contains("incomplete or damaged"), "{error}");
        assert_eq!(fs::read_to_string(&first)?, "local");

        // The conflict sorts after the existing C output in the archive.
        fs::write(&record, &manifest)?;
        let conflict = f.build.join(TRACE);
        fs::remove_file(&conflict)?;
        fs::create_dir(&conflict)?;
        fs::write(conflict.join("keep"), "untouched")?;
        assert!(!f.run("restore", 1, &[])?.is_empty());
        assert_eq!(fs::read_to_string(&first)?, "local");
        assert_eq!(fs::read_to_string(conflict.join("keep"))?, "untouched");
        assert_eq!(fs::read(record)?, manifest);
        assert_eq!(fs::read(f.directory.join("outputs.tar.gz"))?, archive);
        Ok(())
    }
}
