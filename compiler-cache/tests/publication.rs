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

fn run(command: &str, paths: &[&Path], request: &Value) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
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
fn probes_the_runnable_bundle_before_returning_its_path() {
    use std::os::unix::fs::PermissionsExt;
    let directory = std::env::temp_dir().join(format!("compiler-probe-{}", std::process::id()));
    fs::create_dir(&directory).unwrap();
    let bundle = directory.join("compiler producer");
    let probe = |status: &str, message: &str| {
        Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .arg("probe-producer")
            .arg(&bundle)
            .env("PATH", &directory)
            .env("PROBE_STATUS", status)
            .env("PROBE_MESSAGE", message)
            .output()
            .unwrap()
    };
    let fallback = |result: Output, reason: &str| {
        assert!(result.status.success());
        assert!(result.stdout.is_empty());
        assert_eq!(
            String::from_utf8(result.stderr).unwrap(),
            format!("JUDGE_LEAN_PRODUCER fallback reason={reason}\n")
        );
    };
    let expected = "LEAN_PRODUCER_FAILED expected lean-utility-input, ensure-cache, with-cache-reader or with-cache-writer";
    fallback(probe("2", expected), "bundle-absent");
    fs::create_dir(&bundle).unwrap();
    for suffix in ["dll", "deps.json", "runtimeconfig.json"] {
        fallback(probe("2", expected), "bundle-incomplete");
        fs::write(bundle.join(format!("StrataLint.Lean.{suffix}")), []).unwrap();
    }
    fallback(probe("2", expected), "bundle-not-runnable");
    let host = directory.join("dotnet");
    fs::write(
        &host,
        "#!/bin/sh\n[ \"$#\" -eq 1 ] && [ -f \"$1\" ] || exit 1\nprintf '%s\\n' \"$PROBE_MESSAGE\" >&2\nexit \"$PROBE_STATUS\"\n",
    )
    .unwrap();
    fs::set_permissions(host, fs::Permissions::from_mode(0o755)).unwrap();
    fallback(probe("0", expected), "bundle-not-runnable");
    fallback(probe("2", "unexpected diagnostic"), "bundle-not-runnable");
    let accepted = probe("2", expected);
    assert!(accepted.status.success());
    assert_eq!(accepted.stderr, b"JUDGE_LEAN_PRODUCER reused\n");
    assert_eq!(
        String::from_utf8(accepted.stdout).unwrap(),
        format!(
            "{}\n",
            bundle
                .canonicalize()
                .unwrap()
                .join("StrataLint.Lean.dll")
                .display()
        )
    );
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn selects_the_compiler_reader_only_for_its_own_parent() {
    use sha2::{Digest, Sha256};
    use std::os::unix::fs::PermissionsExt;
    let root = std::env::temp_dir().join(format!("compiler-parent-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let git = |args: &[&str]| {
        let result = Command::new("git")
            .args(args)
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        String::from_utf8(result.stdout).unwrap().trim().to_owned()
    };
    git(&["init", "--quiet"]);
    git(&[
        "-c",
        "user.name=fixture",
        "-c",
        "user.email=fixture@example.com",
        "-c",
        "commit.gpgSign=false",
        "commit",
        "--quiet",
        "--allow-empty",
        "-m",
        "parent",
    ]);
    let source = git(&["rev-parse", "HEAD"]);
    let bundle = root.join("compiler producer");
    fs::create_dir(&bundle).unwrap();
    fs::create_dir(root.join("Meta")).unwrap();
    let lock = root.join("Meta/tools-release.json");
    let write_lock = |sha: &str| fs::write(&lock, json!({"sha256":sha}).to_string()).unwrap();
    write_lock(INPUT);
    let fields = [
        ("source", source.as_str()),
        ("tools-pin", INPUT),
        ("parent-run", "491"),
        ("parent-attempt", "2"),
    ];
    for (name, value) in fields {
        fs::write(bundle.join(name), format!("{value}\n")).unwrap();
    }
    let dll = bundle.join("StrataLint.Lean.dll");
    for file in [
        "StrataLint.Lean.dll",
        "StrataLint.Lean.deps.json",
        "StrataLint.Lean.runtimeconfig.json",
    ] {
        fs::write(bundle.join(file), b"reader").unwrap();
    }

    // The coordinator adds parent-attempt after the builder writes its manifest.
    let sums: String = fs::read_dir(&bundle)
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            if path.ends_with("parent-attempt") {
                return String::new();
            }
            let name = path.file_name().unwrap().to_str().unwrap();
            format!("{:x}  ./{name}\n", Sha256::digest(fs::read(&path).unwrap()))
        })
        .collect();
    let manifest = bundle.join("SHA256SUMS");
    fs::write(&manifest, &sums).unwrap();
    let dotnet = root.join("dotnet");
    fs::write(&dotnet, "#!/bin/sh\necho invoked >> \"$PROBE_CALLS\"\necho 'LEAN_PRODUCER_FAILED expected lean-utility-input, ensure-cache, with-cache-reader or with-cache-writer' >&2\nexit 2\n").unwrap();
    fs::set_permissions(dotnet, fs::Permissions::from_mode(0o755)).unwrap();
    let prior = std::env::var_os("PATH").unwrap();
    let path =
        std::env::join_paths(std::iter::once(root.clone()).chain(std::env::split_paths(&prior)))
            .unwrap();
    let calls = root.join("calls");
    let select = |run: &str, attempt: &str| {
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .arg("admit-parent-producer")
            .arg(&bundle)
            .arg(&root)
            .args([run, attempt])
            .env("PATH", &path)
            .env("PROBE_CALLS", &calls)
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        result.stdout
    };
    let expected = format!("{}\n", dll.canonicalize().unwrap().display());
    assert_eq!(select("491", "2"), expected.as_bytes());
    for (name, original) in fields {
        fs::write(bundle.join(name), "mismatch\n").unwrap();
        assert!(select("491", "2").is_empty(), "{name}");
        fs::write(bundle.join(name), format!("{original}\n")).unwrap();
    }
    fs::write(&dll, b"changed").unwrap();
    assert!(select("491", "2").is_empty());
    fs::write(&dll, b"reader").unwrap();
    fs::remove_file(&manifest).unwrap();
    assert!(select("491", "2").is_empty());
    fs::write(&manifest, &sums).unwrap();
    // An independently dispatched attempt cannot inherit a different attempt's reader.
    fs::write(bundle.join("parent-attempt"), "").unwrap();
    assert!(select("491", "").is_empty());
    fs::write(bundle.join("parent-attempt"), "2\n").unwrap();
    fs::remove_file(&lock).unwrap();
    fs::remove_file(bundle.join("tools-pin")).unwrap();
    assert!(select("491", "2").is_empty());
    write_lock("");
    fs::write(bundle.join("tools-pin"), "").unwrap();
    assert!(select("491", "2").is_empty());
    assert_eq!(fs::read_to_string(calls).unwrap(), "invoked\n");
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn worker_selection_checks_profiles_and_preserves_the_child_contract() {
    use std::os::unix::fs::PermissionsExt;
    let root = std::env::temp_dir().join(format!("worker-selection-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let root = root.canonicalize().unwrap();
    let parent = root.join("parent profile");
    let runtime = root.join("runtime profile");
    let selector = root.join("selector profile");
    let dll = root.join("StrataLint.Lean.dll");
    fs::write(&dll, []).unwrap();
    let calls = root.join("mise-calls");
    let platform = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => "linux-x64",
        ("linux", "aarch64") => "linux-arm64",
        ("macos", "aarch64") => "macos-arm64",
        _ => panic!("unsupported test platform"),
    };
    let producer_tool = "http:trureturing-compiler-producer";
    let runtime_tool = "http:trureturing-compiled-judge-runtime";
    let pin = |tool: &str, checksum: &str| {
        format!(
            "[tools.\"{tool}\"]\nversion = \"1.2.3\"\n[tools.\"{tool}\".platforms.{platform}]\nchecksum = \"{checksum}\"\n"
        )
    };
    let checksum = format!("sha256:{INPUT}");
    for (directory, tool) in [
        (&parent, producer_tool),
        (&runtime, runtime_tool),
        (&selector, runtime_tool),
    ] {
        fs::create_dir(directory).unwrap();
        fs::write(directory.join("mise.toml"), pin(tool, &checksum)).unwrap();
    }
    // The Mise fixture checks each profile invocation and resolves separate
    // payload fixtures that exercise the child output and failure contracts.
    let script = |path: &Path, contents: &str| {
        fs::write(path, contents).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    };
    script(
        &root.join("mise"),
        r#"#!/bin/sh
set -eu
[ "$1" = -C ]
profile="$2"
[ "$MISE_OVERRIDE_CONFIG_FILENAMES" = mise.toml ]
[ "$MISE_CEILING_PATHS" = "${profile%/*}" ]
[ "$MISE_TRUSTED_CONFIG_PATHS" = "$profile" ]
printf '%s %s\n' "${profile##*/}" "$3" >> "$CALLS"
case "$profile" in
    "$PARENT") tool=http:trureturing-compiler-producer; binary=trureturing-compiler-publication ;;
    "$RUNTIME"|"$SELECTOR") tool=http:trureturing-compiled-judge-runtime; binary=trureturing-compiled-judge-runtime ;;
    *) exit 9 ;;
esac
case "$3" in
    install)
        [ "$#" = 4 ] && [ "$4" = "$tool" ]
        echo install-progress
        if [ "$INSTALL_FAIL" = yes ]; then echo bad-checksum >&2; exit 1; fi
        ;;
    which)
        [ "$#" = 6 ] && [ "$4" = "$binary" ] && [ "$5" = --tool ] && [ "$6" = "$tool" ]
        printf '%s\n' "$profile/payload"
        ;;
    *) exit 9 ;;
esac
"#,
    );
    script(
        &parent.join("payload"),
        r#"#!/bin/sh
set -eu
[ "$#" = 5 ] && [ "$1" = admit-parent-producer ]
[ "$2" = "$BUNDLE" ] && [ "$3" = "$REPOSITORY" ] && [ "$4" = 491 ] && [ "$5" = 2 ]
case "$CHILD_MODE" in
    hit) printf '%s\n' "$DLL" ;;
    miss) ;;
    unknown) echo unknown-command >&2; exit 2 ;;
    broken) echo child-failed >&2; exit 1 ;;
    multiline) printf '%s\n%s\n' "$DLL" unexpected ;;
    blank) printf '\n' ;;
esac
"#,
    );
    script(&runtime.join("payload"), "#!/bin/sh\nexit 9\n");
    script(
        &selector.join("payload"),
        r#"#!/bin/sh
set -eu
[ "$#" = 3 ] && [ "$1" = managed-lean-path ] && [ "$2" = --runtime ] && [ "$3" = "$RUNTIME/payload" ]
case "$CHILD_MODE" in
    hit) printf '%s\n' "$DLL" ;;
    miss) ;;
    unknown) echo unknown-command >&2; exit 2 ;;
    broken) echo child-failed >&2; exit 1 ;;
    multiline) printf '%s\n%s\n' "$DLL" unexpected ;;
esac
"#,
    );
    let path = std::env::join_paths(
        std::iter::once(root.clone())
            .chain(std::env::split_paths(&std::env::var_os("PATH").unwrap())),
    )
    .unwrap();
    let run = |managed: bool, mode: &str, fail: bool| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
        if managed {
            command
                .arg("select-worker-managed")
                .arg(&runtime)
                .arg(&selector);
        } else {
            command
                .arg("select-worker-parent")
                .arg(&parent)
                .arg(root.join("bundle"))
                .arg(&root)
                .args(["491", "2"]);
        }
        command
            .env("PATH", &path)
            .env("CALLS", &calls)
            .env("PARENT", &parent)
            .env("RUNTIME", &runtime)
            .env("SELECTOR", &selector)
            .env("DLL", &dll)
            .env("BUNDLE", root.join("bundle"))
            .env("REPOSITORY", &root)
            .env("CHILD_MODE", mode)
            .env("INSTALL_FAIL", if fail { "yes" } else { "no" })
            .output()
            .unwrap()
    };
    for managed in [false, true] {
        let result = run(managed, "hit", false);
        assert!(result.status.success(), "{result:?}");
        assert_eq!(result.stdout, format!("{}\n", dll.display()).as_bytes());
        assert!(String::from_utf8_lossy(&result.stderr).contains("install-progress"));
        for mode in ["unknown", "broken", "multiline"] {
            let result = run(managed, mode, false);
            assert!(!result.status.success(), "{mode}: {result:?}");
            assert!(result.stdout.is_empty(), "{mode}: {result:?}");
            if mode == "unknown" {
                assert!(String::from_utf8_lossy(&result.stderr).contains("unknown-command"));
            }
        }
        let result = run(managed, "miss", false);
        assert_eq!(result.status.success(), !managed, "{result:?}");
        assert!(result.stdout.is_empty());
        let result = run(managed, "hit", true);
        assert!(!result.status.success());
        assert!(result.stdout.is_empty());
        assert!(String::from_utf8_lossy(&result.stderr).contains("bad-checksum"));
    }
    assert!(!run(false, "blank", false).status.success());
    for (directory, tool, managed) in [
        (&parent, producer_tool, false),
        (&runtime, runtime_tool, true),
        (&selector, runtime_tool, true),
    ] {
        let file = directory.join("mise.toml");
        for contents in [
            None,
            Some("not TOML [".to_owned()),
            Some("[tools]\n".to_owned()),
            Some(pin(tool, "")),
            Some(pin(tool, &format!("sha256:{}", "A".repeat(64)))),
            Some(pin(tool, &format!("sha256:{}", "a".repeat(63)))),
            Some(pin(tool, &format!("sha256:{}", "g".repeat(64)))),
            Some(pin(tool, &checksum).replace(platform, "unrelated-platform")),
        ] {
            if let Some(contents) = contents {
                fs::write(&file, contents).unwrap();
            } else {
                fs::remove_file(&file).unwrap();
            }
            fs::write(&calls, []).unwrap();
            let result = run(managed, "hit", false);
            assert!(!result.status.success(), "{directory:?}: {result:?}");
            assert!(result.stdout.is_empty());
            assert!(
                fs::read(&calls).unwrap().is_empty(),
                "invalid profile must fail before any install"
            );
        }
        fs::write(file, pin(tool, &checksum)).unwrap();
    }
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn the_managed_worker_requires_a_declared_platform_checksum() {
    let dir = std::env::temp_dir().join(format!("managed-profile-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("mise.toml"), b"[tools]\n").unwrap();
    let selection = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
        .arg("select-worker-managed")
        .arg(&dir)
        .arg(&dir)
        .output()
        .unwrap();
    assert!(!selection.status.success());
    assert!(selection.stdout.is_empty());
    assert!(
        String::from_utf8(selection.stderr)
            .unwrap()
            .contains("pin a SHA-256")
    );
    fs::remove_dir_all(dir).unwrap();
}
