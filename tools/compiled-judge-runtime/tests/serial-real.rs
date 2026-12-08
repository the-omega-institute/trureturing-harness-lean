#![cfg(not(verus_keep_ghost))]

use flate2::read::GzDecoder;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::env;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const RUNTIME: &str = "trureturing-compiled-judge-runtime";
const REG_WORKSPACE: &str = "tools/lean-inspector-reg/lake-manifest.json";
const LOCK: &str = "Meta/tools-release.json";
const STAMP: &str = "tools/.release-sha256";
const LAUNCHER: &str = "tools/scripts/worktree/lean-cache-run.sh";
const A: &str = "D5/A.lean";
const SOURCE: &str = "def serialA : Nat := 1\n";
const OLEANS: &str = ".lake/build/lib/lean/D5";

fn input(name: &str) -> PathBuf {
    PathBuf::from(env::var_os(name).unwrap_or_else(|| panic!("set {name}")))
        .canonicalize()
        .unwrap()
}

fn write(root: &Path, path: &str, bytes: impl AsRef<[u8]>) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, bytes).unwrap();
}

fn output(command: &mut Command) -> Output {
    command
        .output()
        .unwrap_or_else(|error| panic!("{command:?}: {error}"))
}

fn run(root: &Path, program: &str, args: &[&str]) {
    let command = &mut Command::new(program);
    command
        .args(args)
        .current_dir(root)
        .env("GIT_ALLOW_PROTOCOL", "file")
        .env("LAKE_CACHE_DIR", "")
        .env("LAKE_ARTIFACT_CACHE", "false");
    let result = output(command);
    assert!(result.status.success(), "{command:?}: {result:?}");
}

fn prepare_cache(root: &Path, revision: &str) {
    run(root, "lake", &["build", "Seed"]);
    let dependency = root.join(".lake/packages/mathlib/.lake/build/lib/lean");
    fs::create_dir_all(&dependency).unwrap();
    fs::copy(
        root.join(".lake/build/lib/lean/Seed.olean"),
        dependency.join("Seed.olean"),
    )
    .unwrap();
    let platform = if cfg!(target_os = "macos") {
        "darwin"
    } else {
        "linux"
    };
    let architecture = if cfg!(target_arch = "aarch64") {
        "arm64"
    } else {
        "x64"
    };
    write(
        root,
        ".lake/.stratalint-lean-cache-stamp.json",
        json!({"schema": "stratalint-lean-cache-v2", "mathlib_revision": revision,
               "os": platform, "arch": architecture})
        .to_string(),
    );
}

fn invoke(package: &Path, reg_config: &Path, root: &Path, code: i32, expected: &str) -> String {
    let result = output(
        Command::new("timeout")
            .args(["--kill-after=1", "120"])
            .arg(package.join(RUNTIME))
            .arg("--host-root")
            .arg(root)
            .args(["serial-build", "30"])
            .env("FULL_BUILD", "1")
            .env("GIT_ALLOW_PROTOCOL", "file")
            .env("LAKE_CACHE_DIR", "")
            .env("LAKE_ARTIFACT_CACHE", "false")
            .env("TRURETURING_REG_CONFIG_DIR", reg_config)
            .env("MISE_TRUSTED_CONFIG_PATHS", reg_config)
            .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
            .env_remove("STRATALINT_CI_COMPUTE_BUDGET")
            .env_remove("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY")
            .env_remove("TRURETURING_INTERFACE_INVENTORY")
            .env_remove("TRURETURING_REG_MANIFEST"),
    );
    let stdout = String::from_utf8(result.stdout.clone()).unwrap();
    assert_eq!(result.status.code(), Some(code), "{expected}: {result:?}");
    assert!(
        stdout
            .lines()
            .any(|line| line == format!("SERIAL_LEAN {expected} tree={}", root.display())),
        "{expected}: {result:?}"
    );
    let receipt = stdout
        .lines()
        .find_map(|line| line.strip_prefix("LEAN_CACHE "))
        .unwrap();
    let receipt: Value = serde_json::from_str(receipt).unwrap();
    assert_eq!(receipt["status"], "present");
    assert_eq!(receipt["archive_status"], "not_attempted");
    assert_eq!(receipt["worktree"], root.to_str().unwrap());
    println!("{expected}");
    stdout
}

#[test]
#[ignore = "requires the packaged runtime, pinned Reg profile, and Lean v4.35.0"]
fn serial_real_git_lake_and_managed_cache() {
    let package = input("COMPILED_JUDGE_TEST_PAYLOAD");
    let reg_config = input("COMPILED_JUDGE_SERIAL_REG_CONFIG");
    let pin = fs::read(input("COMPILED_JUDGE_SERIAL_TOOLS_PIN")).unwrap();
    let scratch = tempfile::tempdir().unwrap();
    let scratch = scratch.path().canonicalize().unwrap();
    let main = scratch.join("main");
    fs::create_dir(&main).unwrap();

    // The native provider checks the archived Inspector Reg lock against the host locks.
    // This fixture uses those same records with a Lake config that requires no deps.
    let inspector: Value =
        serde_json::from_reader(File::open(package.join(REG_WORKSPACE)).unwrap()).unwrap();
    let mut reg_rows: Vec<_> = inspector["packages"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|entry| entry["type"] == "git")
        .cloned()
        .collect();
    let revision = reg_rows
        .iter()
        .find(|entry| entry["name"] == "mathlib")
        .unwrap()["rev"]
        .as_str()
        .unwrap()
        .to_owned();
    let root_rows: Vec<_> = reg_rows
        .iter()
        .cloned()
        .map(|mut entry| {
            entry["inherited"] = json!(false);
            entry
        })
        .collect();
    for (name, dir) in [
        ("trureturing", ".."),
        (
            "leanInspectorInterface",
            "../tools/lean-inspector-interface",
        ),
    ] {
        reg_rows.push(json!({"name": name, "type": "path", "scope": "", "dir": dir,
                             "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json", "inherited": false}));
    }
    write(
        &main,
        "lake-manifest.json",
        json!({"name": "trureturing", "version": "1.3.0",
          "packagesDir": ".lake/packages", "packages": root_rows})
        .to_string(),
    );
    write(
        &main,
        "Reg/lake-manifest.json",
        json!({"name": "reg", "version": "1.3.0",
          "packagesDir": "../.lake/packages", "packages": reg_rows})
        .to_string(),
    );
    write(
        &main,
        "Reg/lakefile.toml",
        "name = \"reg\"\npackagesDir = \"../.lake/packages\"\n",
    );
    write(
        &main,
        "lakefile.toml",
        r#"name = "trureturing"
defaultTargets = ["D5"]
[[lean_lib]]
name = "D5"
globs = ["D5.+"]
[[lean_lib]]
name = "Seed"
"#,
    );
    write(&main, "lean-toolchain", "leanprover/lean4:v4.35.0\n");
    write(&main, "Makefile", "lean-cache-ensure:\n\t@exit 97\n");
    write(&main, A, SOURCE);
    write(&main, "D5/B.lean", "def serialB : Nat := 2\n");
    write(&main, "Seed.lean", "def serialSeed : Nat := 0\n");

    run(&main, "git", &["init", "-q"]);
    run(&main, "git", &["add", "."]);
    run(
        &main,
        "git",
        &[
            "-c",
            "user.name=Serial Build Fixture",
            "-c",
            "user.email=serial@invalid",
            "-c",
            "commit.gpgSign=false",
            "commit",
            "-qm",
            "Track two D5 sources",
        ],
    );
    let root = scratch.join("host with spaces");
    run(
        &main,
        "git",
        &[
            "worktree",
            "add",
            "-q",
            "--detach",
            root.to_str().unwrap(),
            "HEAD",
        ],
    );
    prepare_cache(&root, &revision);

    write(&root, LOCK, &pin);
    assert!(!root.join("tools").exists());
    invoke(
        &package,
        &reg_config,
        &root,
        0,
        "status=complete built=2 failed=0 missing=2 stale_built=0",
    );
    assert!(root.join(OLEANS).join("A.olean").is_file());
    assert!(root.join(OLEANS).join("B.olean").is_file());
    assert_eq!(fs::read(root.join(LOCK)).unwrap(), pin);
    assert!(!root.join(STAMP).exists());

    fs::remove_file(root.join(LOCK)).unwrap();
    write(&root, A, "def serialA : Nat := 3\n");
    invoke(
        &package,
        &reg_config,
        &root,
        0,
        "status=complete built=0 failed=0 missing=0 stale_built=1",
    );
    write(&root, A, "def serialA : Nat := invalidFixtureName\n");
    let failure = invoke(
        &package,
        &reg_config,
        &root,
        1,
        "status=partial built=0 failed=2 missing=0 stale_built=0",
    );
    assert!(failure.contains("SERIAL_LEAN_FAILED target=D5.A\n"));
    assert!(failure.contains("SERIAL_LEAN_FAILED stale-targets-made-no-progress pass=1\n"));
    assert_eq!(
        fs::read_to_string(root.join(A)).unwrap(),
        "def serialA : Nat := invalidFixtureName\n"
    );
    write(&root, A, SOURCE);
    match fs::remove_file(root.join(OLEANS).join("A.olean")) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => panic!("{error}"),
    }
    invoke(
        &package,
        &reg_config,
        &root,
        0,
        "status=complete built=1 failed=0 missing=1 stale_built=0",
    );
    run(
        &root,
        "git",
        &[
            "diff",
            "--exit-code",
            "--",
            "D5",
            "Reg",
            "lakefile.toml",
            "lake-manifest.json",
        ],
    );
    println!("compiled judge runtime serial real Git, Lake and managed cache controls passed");

    if env::var_os("COMPILED_JUDGE_SERIAL_AGGREGATE").is_some() {
        let archive = fs::read(input("COMPILED_JUDGE_SERIAL_AGGREGATE")).unwrap();
        let digest = format!("{:x}", Sha256::digest(&archive));
        let issuer: Value = serde_json::from_slice(&pin).unwrap();
        assert_eq!(issuer["sha256"], digest);
        let installed = scratch.join("installed host");
        run(
            &main,
            "git",
            &[
                "worktree",
                "add",
                "-q",
                "--detach",
                installed.to_str().unwrap(),
                "HEAD",
            ],
        );
        prepare_cache(&installed, &revision);
        tar::Archive::new(GzDecoder::new(archive.as_slice()))
            .unpack(&installed)
            .unwrap();
        write(&installed, LOCK, &pin);
        write(&installed, STAMP, format!("{digest}\n"));
        let launcher = fs::read(installed.join(LAUNCHER)).unwrap();
        invoke(
            &package,
            &reg_config,
            &installed,
            0,
            "status=complete built=2 failed=0 missing=2 stale_built=0",
        );
        assert_eq!(fs::read(installed.join(LAUNCHER)).unwrap(), launcher);
        assert_eq!(
            fs::read_to_string(installed.join(STAMP)).unwrap(),
            format!("{digest}\n")
        );
        run(&installed, "git", &["diff", "--exit-code"]);
        println!("compiled judge runtime serial installed aggregate controls passed");
    }
}
