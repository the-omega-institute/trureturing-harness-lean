//! Select a final lane from installed package metadata without launching either operand.
#![cfg(not(verus_keep_ghost))]

use super::cases::NAME;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::Path,
    process::{Command, Stdio},
};

const RUNTIME: &str = "TRURETURING_REPORT_WORKER_RUNTIME";
const COMPANION: &str = "trureturing-compiler-publication";
const WORKER_TARGET: &str = "trureturing-report-worker";
const COMPANION_TARGET: &str = "trureturing-report-companion";
const WORKER: &[u8] = b"\0worker";
const READER: &[u8] = b"\0reader";
const FILES: &[u8] = b"tools/lean-inspector/Inspector.lean\n";

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn program(target: &str, bytes: &[u8], input: &str) -> Value {
    json!({
        "target": target, "sha256": digest(bytes), "inputs": [input],
        "lock_sha256": digest(b"lock"), "manifest_sha256": digest(b"manifest")
    })
}

fn dedicated() -> Value {
    let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let issued = match platform.as_str() {
        "linux-x86_64" => "eab6fd85d35e24a061450107b7f94675abb31cf7addd5da909fadf7aa56ac96a",
        "linux-aarch64" => "bbbc149f39840ec6b75ceeaaddaf8dc24a30452bf63ab7365c0377b2a1013ca3",
        "macos-aarch64" => "1944c47a2a958f5c7d59d7390c969e1e15bfaf2ed8c7e2eaf9ed01189ddd6672",
        _ => panic!("unsupported Report package platform: {platform}"),
    };
    json!({
        "source_tree": "b4ee9da5d9e5d1ab6a47faaf0ffcd8a7ee80a8d9",
        "platform": platform,
        "issued_sha256": issued,
        "runtime_files_sha256": digest(FILES),
        "programs": {
            (NAME): program(WORKER_TARGET, WORKER, "tools/compiled-judge-runtime/src/report_worker.rs"),
            (COMPANION): program(COMPANION_TARGET, READER, "compiler-cache/src/bin/trureturing-report-companion.rs")
        }
    })
}

// #757, #834 and #858 used the same installed filenames as #1305.
fn legacy_pairs() -> [Value; 3] {
    // Only the field sets and executable digests participate in pair selection.
    let first = json!({
        "source": "fixture", "revision": "46ede580147cee8cf0cf0f717e274ee7b7e017a7",
        "managed_project": "fixture.csproj", "dotnet_sdk": "10.0.103",
        "report_reader": {}, "build_launcher": {}, "cache_regeneration": {},
        "inspector": {}, "shard_reader": {},
        "native_sha256": {(NAME): digest(WORKER), (COMPANION): digest(READER)}
    });
    let mut yaml = first.clone();
    yaml["yaml_dotnet"] = json!({});
    let mut facets = yaml.clone();
    facets["facet_reader"] = json!({});
    [first, yaml, facets]
}

fn operand(install: &Path, worker: &Path) -> Command {
    let mut command = Command::new(install.join(NAME));
    command
        .env_clear()
        .current_dir(worker.parent().unwrap())
        .arg("report-final-operand")
        .env("INPUT_OPERATION", "finalize-lane")
        .env(RUNTIME, worker)
        .stdin(Stdio::null());
    command
}

fn expect(command: &mut Command, reply: Option<&[u8]>) {
    let out = command.output().unwrap();
    match reply {
        Some(line) => {
            assert!(out.status.success(), "{command:?}: {out:?}");
            assert_eq!(out.stdout, line, "{command:?}: {out:?}");
        }
        None => {
            assert!(
                out.status.code().is_some_and(|code| code != 0) && out.stdout.is_empty(),
                "{command:?}: {out:?}"
            );
        }
    }
}

fn reuse(install: &Path, worker: &Path, temp: &Path) {
    let output = temp.join("outputs");
    fs::write(&output, b"earlier=1\n").unwrap();
    let plans = temp.join("report-progress");
    fs::create_dir(&plans).unwrap();
    let plan = plans.join("report-plan.json");
    fs::write(&plan, b"{}").unwrap();
    let run = || {
        let mut cmd = Command::new(install.join(NAME));
        cmd.env_clear().current_dir(temp).arg("report-reuse")
           .env("GITHUB_REPOSITORY","the-omega-institute/trureturing")
           .env("GITHUB_WORKFLOW_REF","the-omega-institute/trureturing/.github/workflows/report-release-publish.yml@refs/heads/dev")
           .env("GITHUB_EVENT_NAME","workflow_dispatch").env("GITHUB_REF","refs/heads/dev")
           .env("GITHUB_REF_PROTECTED","true").env("STRATALINT_CACHE_WRITES","true")
           .env("GITHUB_RUN_ID","123").env("GITHUB_RUN_ATTEMPT","1")
           .env("RUNNER_TEMP",temp).env("GITHUB_WORKSPACE",temp)
           .env("SOURCE","a".repeat(40)).env("GITHUB_OUTPUT",&output)
           .env("INPUT_OPERATION","reuse").env(RUNTIME,worker)
           .stdin(Stdio::null());
        cmd
    };
    expect(run().env_remove("GITHUB_RUN_ID"), None);
    expect(run().env_remove("GITHUB_RUN_ATTEMPT"), None);
    expect(run().env("INPUT_OPERATION", "publish"), None);
    expect(run().env("GITHUB_REF_PROTECTED", "false"), None);
    expect(run().env_remove(RUNTIME), None);
    assert_eq!(fs::read(&output).unwrap(), b"earlier=1\n");
    expect(&mut run(), Some(b""));
    fs::write(&plan, b"{\"reuse\":{}}").unwrap();
    expect(&mut run(), None);
    // A blocked read models a transfer that cannot run a Rust destructor.
    // Wait for its reader before signalling only the outer process.
    use rustix::process::{kill_process, Pid, Signal};
    use std::{
        os::unix::{fs::OpenOptionsExt, process::ExitStatusExt},
        time::{Duration, Instant},
    };
    fs::remove_file(&plan).unwrap();
    assert!(Command::new("mkfifo")
        .arg(&plan)
        .status()
        .unwrap()
        .success());
    let tmp = temp.join("temporary");
    fs::create_dir(&tmp).unwrap();
    let neighbor = tmp.join("other");
    fs::write(&neighbor, b"keep").unwrap();
    for signal in [Signal::TERM, Signal::INT] {
        let mut child = run().env("TMPDIR", &tmp).spawn().unwrap();
        let until = Instant::now() + Duration::from_secs(10);
        let writer = loop {
            assert!(child.try_wait().unwrap().is_none());
            if let Ok(stream) = fs::OpenOptions::new()
                .write(true)
                .custom_flags(libc::O_NONBLOCK)
                .open(&plan)
            {
                break stream;
            }
            if Instant::now() >= until {
                let _ = child.kill();
                let _ = child.wait();
                panic!("reuse did not open the plan");
            }
            std::thread::sleep(Duration::from_millis(10));
        };
        kill_process(Pid::from_child(&child), signal).unwrap();
        while child.try_wait().unwrap().is_none() {
            if Instant::now() >= until {
                drop(writer);
                let _ = child.kill();
                let _ = child.wait();
                panic!("reuse did not cancel the blocked read");
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        assert_eq!(child.wait().unwrap().signal(), Some(signal.as_raw()));
        assert_eq!(fs::read_dir(&tmp).unwrap().count(), 1);
        assert_eq!(fs::read(&neighbor).unwrap(), b"keep");
        assert_eq!(fs::read(&output).unwrap(), b"earlier=1\ncomplete=false\n");
    }
}

pub(super) fn check(install: &Path) {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap().join("worker package");
    fs::create_dir(&root).unwrap();
    let worker = root.join(NAME);
    let companion = root.join(COMPANION);
    let receipt = root.join("provenance.json");
    // Executable mode, but neither byte sequence is a program or a script.
    for (path, bytes) in [(&worker, WORKER), (&companion, READER)] {
        fs::write(path, bytes).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }
    fs::write(root.join("runtime-files.txt"), FILES).unwrap();
    let check = |reply: Option<&[u8]>| expect(&mut operand(install, &worker), reply);
    let write = |doc: &Value| fs::write(&receipt, serde_json::to_vec_pretty(doc).unwrap()).unwrap();

    check(None);
    fs::write(&receipt, b"{").unwrap();
    check(None);
    let pair = dedicated();
    write(&pair);
    reuse(install, &worker, temp.path());
    check(Some(b"native\n"));
    expect(operand(install, &worker).arg("extra"), None);
    expect(
        operand(install, &worker).env_remove("INPUT_OPERATION"),
        None,
    );
    expect(
        operand(install, &worker).env("INPUT_OPERATION", "publish"),
        None,
    );
    expect(operand(install, &worker).env_remove(RUNTIME), None);
    expect(operand(install, &worker).env(RUNTIME, NAME), None);

    let [old, yaml, facets] = legacy_pairs();
    for (doc, expected) in [(&pair, &b"native\n"[..]), (&old, &b"script\n"[..])] {
        write(doc);
        for (path, bytes) in [(&worker, WORKER), (&companion, READER)] {
            let mut changed = bytes.to_vec();
            changed[1] ^= 1;
            fs::write(path, changed).unwrap();
            check(None);
            fs::write(path, bytes).unwrap();
            fs::set_permissions(path, fs::Permissions::from_mode(0o644)).unwrap();
            check(None);
            fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
            let absent = path.with_extension("absent");
            fs::rename(path, &absent).unwrap();
            check(None);
            fs::rename(absent, path).unwrap();
            check(Some(expected));
        }
    }

    let alias = root.with_file_name("linked");
    std::os::unix::fs::symlink(&root, &alias).unwrap();
    expect(&mut operand(install, &alias.join(NAME)), None);

    let wrong_name = root.join("other-launcher");
    fs::rename(&worker, &wrong_name).unwrap();
    expect(&mut operand(install, &wrong_name), None);
    fs::rename(&wrong_name, &worker).unwrap();

    write(&pair);
    let link = root.join("copy");
    fs::hard_link(&companion, &link).unwrap();
    check(None);
    fs::remove_file(&companion).unwrap();
    std::os::unix::fs::symlink(&link, &companion).unwrap();
    check(None);
    fs::remove_file(&companion).unwrap();
    fs::rename(link, &companion).unwrap();
    check(Some(b"native\n"));

    let manifest = root.join("runtime-files.txt");
    fs::write(&manifest, b"changed\n").unwrap();
    check(None);
    fs::remove_file(&manifest).unwrap();
    check(None);
    fs::write(&manifest, FILES).unwrap();
    check(Some(b"native\n"));

    let mut changed = pair.clone();
    changed["platform"] = json!(if cfg!(target_os = "macos") {
        "linux-aarch64"
    } else {
        "macos-aarch64"
    });
    write(&changed);
    check(None);
    for key in ["source_tree", "issued_sha256", "runtime_files_sha256"] {
        let mut incomplete = pair.clone();
        incomplete.as_object_mut().unwrap().remove(key);
        write(&incomplete);
        check(None);
    }
    for key in ["inputs", "lock_sha256", "manifest_sha256"] {
        let mut incomplete = pair.clone();
        incomplete["programs"][COMPANION]
            .as_object_mut()
            .unwrap()
            .remove(key);
        write(&incomplete);
        check(None);
    }

    for (key, invalid) in [
        ("revision", json!("0".repeat(40))),
        ("source", json!("")),
        ("managed_project", json!({})),
        ("shard_reader", json!("reader")),
        ("build_launcher", Value::Null),
    ] {
        let mut malformed = old.clone();
        malformed[key] = invalid;
        write(&malformed);
        check(None);
    }
    let mut unknown = old.clone();
    unknown["facet_reader"] = json!({});
    write(&unknown);
    check(None);

    let mut mixed = pair.clone();
    mixed["native_sha256"] = old["native_sha256"].clone();
    write(&mixed);
    check(None);
    for (name, wrong) in [(NAME, COMPANION_TARGET), (COMPANION, WORKER_TARGET)] {
        let mut changed = pair.clone();
        changed["programs"][name]["target"] = json!(wrong);
        write(&changed);
        check(None);

        let entry = &pair["programs"][name];
        changed["programs"][name] = json!([
            entry["target"],
            entry["sha256"],
            entry["lock_sha256"],
            entry["manifest_sha256"],
            entry["inputs"]
        ]);
        write(&changed);
        check(None);
        changed["programs"][name] = entry.clone();
        for inputs in [
            json!([]),
            json!(["/a"]),
            json!(["../b"]),
            json!(["a/../b"]),
            json!(["a/./b"]),
            json!(["a//b"]),
            json!(["a/"]),
            json!(["a\0b"]),
            json!(["a\nb"]),
            json!(["a\rb"]),
            json!(["a", "a"]),
            json!(["b", "a"]),
        ] {
            changed["programs"][name]["inputs"] = inputs;
            write(&changed);
            check(None);
        }
        write(&pair);
        check(Some(b"native\n"));
    }
    let wire = pair.to_string();
    fs::write(&receipt, wire.replacen('{', r#"{"programs":{},"#, 1)).unwrap();
    check(None);

    // A repaired install and a rollback must be observed at the same path.
    write(&pair);
    check(Some(b"native\n"));
    for receipt in [facets, yaml, old] {
        write(&receipt);
        check(Some(b"script\n"));
    }
}
