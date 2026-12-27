//! Installed-package regressions. Verus records the external inputs while
//! Cargo runs the assertions against the assembled candidate.

#[cfg(not(verus_keep_ghost))]
#[allow(dead_code)]
#[path = "../src/operation_budget.rs"]
mod operation_budget;

#[cfg(verus_keep_ghost)]
#[verifier::external]
fn catalog_sources() -> [&'static [u8]; 2] {
    [
        include_bytes!("catalog/replay.rs"),
        include_bytes!("fixtures/package_commands.rs"),
    ]
}

#[cfg(not(verus_keep_ghost))]
#[path = "catalog/replay.rs"]
mod catalog;

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn sparse_drivers() -> [(&'static str, &'static [u8]); 2] {
    [
        ("sparse_package.py", include_bytes!("sparse_package.py")),
        (
            "fixtures/sparse_release_gh.py",
            include_bytes!("fixtures/sparse_release_gh.py"),
        ),
    ]
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn catalog_record() -> &'static [u8] {
    include_bytes!("catalog/original.json")
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn approved_seed_drivers() -> [(&'static str, &'static [u8]); 2] {
    [
        (
            "approved_seed_route.py",
            include_bytes!("approved_seed_route.py"),
        ),
        (
            "tests/approved_seed_inputs.py",
            include_bytes!("approved_seed_inputs.py"),
        ),
    ]
}

#[cfg(not(verus_keep_ghost))]
mod installed {
    use super::*;
    use std::env;
    use std::ffi::OsString;
    use std::fs;
    use std::path::PathBuf;
    use std::process::Command;

    struct Drivers(PathBuf);

    impl Drivers {
        fn stage(name: &str, files: &[(&str, &[u8])]) -> Self {
            let root =
                env::temp_dir().join(format!("compiler-package-{name}-{}", std::process::id()));
            fs::create_dir(&root).unwrap();
            let drivers = Self(root);
            for (relative, bytes) in files {
                let path = drivers.0.join(relative);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                fs::write(path, bytes).unwrap();
            }
            drivers
        }

        fn run(&self, script: &str, arguments: &[OsString]) {
            let status = Command::new("python3")
                .arg("-B")
                .arg(self.0.join(script))
                .args(arguments)
                .status()
                .unwrap();
            assert!(status.success(), "{script}: {status}");
        }
    }

    impl Drop for Drivers {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn package() -> PathBuf {
        PathBuf::from(env::var_os("COMPILER_CACHE_PACKAGE").expect("set COMPILER_CACHE_PACKAGE"))
            .canonicalize()
            .unwrap()
    }

    fn publication() -> OsString {
        package()
            .join("bin/trureturing-compiler-publication")
            .into()
    }

    #[test]
    #[ignore = "requires the assembled compiler package"]
    fn approved_seed() {
        let drivers = Drivers::stage("approved-seed", &approved_seed_drivers());
        fs::copy(
            package().join("bin/approved_seed_inputs.py"),
            drivers.0.join("approved_seed_inputs.py"),
        )
        .unwrap();
        drivers.run("tests/approved_seed_inputs.py", &[]);
        drivers.run("approved_seed_route.py", &[package().into()]);
    }

    fn shard_checkout(name: &str) -> Drivers {
        let fixture = Drivers::stage(name, &[
            ("lean-toolchain", b"leanprover/lean4:v4.35.0"),
            ("lakefile.toml", b"name = 'fixture'"),
            ("Meta/FILEMAP.toml", br#"files = [{pattern = "Meta/ci-cache-paths.json"}]"#),
            ("Meta/ci-cache-paths.json", br#"{"schema_version":1,"layers":{"dependency":[".lake/packages"],"project":[".lake/build/lib"]}}"#),
            ("lake-manifest.json", br#"{"packages":[{"name":"mathlib","rev":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}]}"#),
            ("lean-report-inputs.json", br#"{"report_execution":{"environment":["LEAN_OPTS"]}}"#),
        ]);
        let root = &fixture.0;
        for args in [
            vec!["init", "--quiet"],
            vec!["add", "."],
            vec![
                "-c",
                "user.name=fixture",
                "-c",
                "user.email=fixture@localhost",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "--quiet",
                "-m",
                "fixture",
            ],
        ] {
            assert!(
                Command::new("git")
                    .current_dir(root)
                    .args(args)
                    .status()
                    .unwrap()
                    .success()
            );
        }
        fixture
    }

    #[test]
    #[ignore = "requires the assembled compiler package and pinned Lake"]
    fn checkpoint() {
        use std::os::unix::fs::PermissionsExt;

        let fixture = shard_checkout("checkpoint");
        let root = &fixture.0;
        for (dir, name, build) in [
            ("Reg", "reg", "../.lake/build/reg"),
            (
                "tools/lean-inspector-reg",
                "inspectorReg",
                "../../.lake/build/regInspector",
            ),
            (
                "tools/lean-inspector-interface",
                "interface",
                "../../.lake/build/interface",
            ),
        ] {
            fs::create_dir_all(root.join(dir)).unwrap();
            fs::write(
                root.join(dir).join("lakefile.toml"),
                format!("name = \"{name}\"\nbuildDir = \"{build}\"\n"),
            )
            .unwrap();
        }
        fs::create_dir(root.join("D5")).unwrap();
        fs::write(root.join("D5/A.lean"), "def a := 1\n").unwrap();
        let git = |args: &[&str]| {
            let out = Command::new("git")
                .current_dir(root)
                .args(args)
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            String::from_utf8(out.stdout).unwrap().trim().to_owned()
        };
        git(&["add", "D5", "Reg", "tools"]);
        git(&[
            "-c",
            "user.name=fixture",
            "-c",
            "user.email=fixture@localhost",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            "checkpoint sources",
        ]);
        let commit = git(&["rev-parse", "HEAD"]);
        let build = root.join(".lake/build");
        let module = build.join("lib/lean/D5/A.olean");
        fs::create_dir_all(module.parent().unwrap()).unwrap();
        assert!(
            Command::new("lean")
                .current_dir(root)
                .arg("-o")
                .arg(&module)
                .arg("D5/A.lean")
                .status()
                .unwrap()
                .success()
        );
        let compiled = fs::read(&module).unwrap();
        assert!(!compiled.is_empty());
        let extra = build.join("lib/fixture.bin");
        fs::write(&extra, b"progress").unwrap();
        fs::set_permissions(&extra, fs::Permissions::from_mode(0o640)).unwrap();

        let output = root.join("outputs");
        let repo = "the-omega-institute/trureturing";
        let branch = "refs/heads/integration-ci-checkpoint-tests";
        let command = |run: &str, attempt: &str, op: &str, directory: &str| {
            let mut cmd = Command::new(publication());
            cmd.current_dir(root).env_clear();
            for key in ["PATH", "HOME", "ELAN_HOME"] {
                if let Some(value) = env::var_os(key) {
                    cmd.env(key, value);
                }
            }
            cmd.env("GITHUB_RUN_ID", run)
                .env("GITHUB_RUN_ATTEMPT", attempt)
                .env("GITHUB_REPOSITORY", repo)
                .env("GITHUB_REF", branch)
                .env("GITHUB_REF_PROTECTED", "true")
                .env("GITHUB_EVENT_NAME", "workflow_dispatch")
                .env(
                    "GITHUB_WORKFLOW_REF",
                    format!("{repo}/.github/workflows/ci-publication-verify.yml@{branch}"),
                )
                .env("STRATALINT_CACHE_SOURCE_REF", branch)
                .env("STRATALINT_CACHE_SOURCE_COMMIT", &commit)
                .env("STRATALINT_CACHE_CHECKED_OUT_SHA", &commit)
                .env("STRATALINT_CACHE_SOURCE_VALIDATED", "true")
                .env("STRATALINT_CACHE_WRITES", "true")
                .env("STRATALINT_SHARD_VERIFICATION", "release-none")
                .env("GITHUB_OUTPUT", &output)
                .args([op, "--state", "resume", "--artifact-directory", directory]);
            cmd
        };
        let check = |cmd: &mut Command, expected| {
            let out = cmd.output().unwrap();
            assert_eq!(out.status.code(), Some(expected), "{cmd:?} {out:?}");
        };
        let index = |dir: &str| -> serde_json::Value {
            serde_json::from_slice(&fs::read(root.join(dir).join("index.json")).unwrap()).unwrap()
        };
        let pack = ["--anchor", &commit];
        let previous = ["--previous-run", "17", "--previous-attempt", "1"];
        check(command("17", "1", "checkpoint-pack", "first").args(pack), 0);
        let first = index("first");
        assert_eq!(first["binding"]["source_commit"], commit);
        assert_eq!(first["entries"].as_object().unwrap().len(), 2);
        let restore = |attempt: &str| {
            let mut cmd = command("17", attempt, "checkpoint-restore", "first");
            cmd.args(previous);
            cmd
        };
        fs::write(&module, b"local").unwrap();
        let wrong = "b".repeat(40);
        check(&mut restore("1"), 1);
        check(restore("2").env("GITHUB_EVENT_NAME", "push"), 1);
        check(restore("2").env("GITHUB_REF_PROTECTED", "false"), 1);
        check(
            restore("2")
                .env("STRATALINT_CACHE_SOURCE_COMMIT", &wrong)
                .env("STRATALINT_CACHE_CHECKED_OUT_SHA", &wrong),
            1,
        );
        assert_eq!(fs::read(&module).unwrap(), b"local");
        let digest = first["entries"]["extras"].as_str().unwrap();
        let payload = root.join(format!("first/payload/{digest}.tar.gz"));
        let bytes = fs::read(&payload).unwrap();
        fs::remove_file(&payload).unwrap();
        check(&mut restore("2"), 1);
        fs::write(&payload, b"damaged").unwrap();
        check(&mut restore("2"), 1);
        assert_eq!(fs::read(&module).unwrap(), b"local");
        assert_eq!(fs::read_to_string(&output).unwrap(), "available=2\n");

        fs::write(payload, bytes).unwrap();
        fs::remove_dir_all(&build).unwrap();
        check(&mut restore("2"), 0);
        assert_eq!(fs::read(&module).unwrap(), compiled);
        assert_eq!(
            fs::metadata(&extra).unwrap().permissions().mode() & 0o777,
            0o640
        );
        fs::remove_dir_all(root.join("first/payload")).unwrap();
        fs::write(&extra, b"more progress").unwrap();
        check(
            command("17", "2", "checkpoint-pack", "next")
                .args(pack)
                .args(["--index", "first/index.json"])
                .args(previous),
            0,
        );
        assert_eq!(index("next")["owner"]["attempt"], "2");
        fs::remove_dir_all(&build).unwrap();
        check(
            command("18", "1", "checkpoint-restore", "next").args([
                "--previous-run",
                "17",
                "--previous-attempt",
                "2",
            ]),
            0,
        );
        assert_eq!(fs::read(&module).unwrap(), compiled);
        assert_eq!(fs::read(&extra).unwrap(), b"more progress");
        assert_eq!(
            fs::read_to_string(output).unwrap(),
            "available=2\n".repeat(4)
        );
    }

    #[test]
    #[ignore = "requires the extracted compiler archive and pinned Lake"]
    fn sparse() {
        let source = env::var_os("COMPILER_CACHE_SOURCE").expect("set COMPILER_CACHE_SOURCE");
        Drivers::stage("sparse", &sparse_drivers())
            .run("sparse_package.py", &[package().into(), source]);
    }

    #[test]
    #[ignore = "requires the installed compiler and authenticated catalog inputs"]
    fn catalog() {
        let driver = Drivers::stage("catalog", &[]);
        super::catalog::replay(&driver.0, &PathBuf::from(publication()));
    }
}
