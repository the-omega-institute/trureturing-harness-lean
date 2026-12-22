//! Drivers for the installed-package regressions. The Python files exercise
//! the shell, GitHub transport and Lake boundaries using the native package.
//! Verus records these external inputs. Cargo runs the regressions.

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn checkpoint_driver() -> &'static [u8] {
    include_bytes!("checkpoint.py")
}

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
fn catalog_drivers() -> [(&'static str, &'static [u8]); 3] {
    [
        ("replay.py", include_bytes!("catalog/replay.py")),
        ("original.json", include_bytes!("catalog/original.json")),
        (
            "transport/sitecustomize.py",
            include_bytes!("catalog/transport/sitecustomize.py"),
        ),
    ]
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn lake_seed_driver() -> &'static [u8] {
    include_bytes!("lake_seed.py")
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

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn actions_shard_index_fixture() -> &'static [u8] {
    include_bytes!("fixtures/actions_shard_index.py")
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn actions_shard_install_fixture() -> &'static [u8] {
    include_bytes!("fixtures/actions_shard_install.py")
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
    #[ignore = "requires the installed compiler-cache package"]
    fn preparation_adoption_help() {
        let command = package().join("bin/trureturing-compiler-publication");
        for flag in ["-h", "--help"] {
            let help = Command::new(&command)
                .args(["adopt-preparation", flag])
                .output()
                .unwrap();
            assert!(
                help.status.success(),
                "{}",
                String::from_utf8_lossy(&help.stderr)
            );
            let text = String::from_utf8(help.stdout).unwrap();
            assert!(text.starts_with("usage: trureturing-compiler-publication adopt-preparation"));
            assert!(text.contains("--require-pr-opt-in"));
            assert!(help.stderr.is_empty());
        }
        let invalid = Command::new(command)
            .args(["adopt-preparation", ".", "--unknown"])
            .output()
            .unwrap();
        assert_eq!(invalid.status.code(), Some(2));
        assert!(invalid.stdout.is_empty());
        assert!(
            String::from_utf8(invalid.stderr)
                .unwrap()
                .contains("unrecognized arguments: --unknown")
        );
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

    fn identity_command(root: &std::path::Path, state: &str) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-cache"));
        cmd.env_clear()
            .current_dir(root)
            .env("PATH", root.join("commands"))
            .env("GITHUB_RUN_ID", "00017")
            .env("GITHUB_RUN_ATTEMPT", "00")
            .env("GITHUB_REF", "refs/heads/dev")
            .args(["actions-shard-identity", ".", state]);
        cmd
    }

    fn tool(root: &std::path::Path, name: &str, body: &str) {
        use std::os::unix::fs::PermissionsExt;
        let commands = root.join("commands");
        fs::create_dir_all(&commands).unwrap();
        let file = commands.join(name);
        fs::write(&file, format!("#!/bin/sh\nset -eu\n{body}\n")).unwrap();
        fs::set_permissions(file, fs::Permissions::from_mode(0o755)).unwrap();
    }

    #[test]
    fn native_identity_reports_the_original_owner_escape_position() {
        use std::os::unix::ffi::OsStrExt;
        let fixture = shard_checkout("native-owner-escape");
        let root = &fixture.0;
        tool(
            root,
            "git",
            "printf 'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\n'",
        );
        // #322 includes os and arch twice in the encoded binding.
        let base = 961
            - if cfg!(target_os = "linux") { 2 } else { 0 }
            - if cfg!(target_arch = "x86_64") { 4 } else { 0 };
        for (reference, offset) in [
            (&b"\xff"[..], 0),
            (b"refs/heads/\x80", 11),
            (b"abc\\\"\x80", 7),
            (b"abc\xf0\x9f\x8d\x89\xff", 15),
        ] {
            let result = identity_command(root, "complete")
                .env("GITHUB_REF", std::ffi::OsStr::from_bytes(reference))
                .output()
                .unwrap();
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
            assert_eq!(
                String::from_utf8(result.stderr).unwrap(),
                format!(
                    "Actions shard identity: lone leading surrogate in hex escape at line 1 column {}\n",
                    base + offset
                )
            );
        }
    }

    #[test]
    fn native_identity_registers_before_locking_and_preserves_empty_interface() {
        let fixture = shard_checkout("native-complete");
        let root = &fixture.0;
        tool(
            root,
            "git",
            r#"test "$*" = "rev-parse --verify HEAD"
printf 'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\n'"#,
        );
        let read = || {
            let out = identity_command(root, "complete").output().unwrap();
            assert!(out.status.success(), "{out:?}");
            assert!(out.stderr.is_empty());
            serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap()
        };
        let original = read();
        assert_eq!(original["owner"]["attempt"], "00");
        assert!(
            original["prefix"]
                .as_str()
                .unwrap()
                .starts_with("lean-shard-index-v2-")
        );
        let config = root.join(".config/mise/conf.d");
        fs::create_dir_all(&config).unwrap();
        fs::write(config.join("reg-interface.toml"), "").unwrap();
        fs::write(config.join("reg-workspace.toml"), "").unwrap();
        fs::create_dir(root.join("Meta/checkpoint-workspace")).unwrap();
        fs::write(root.join("Meta/checkpoint-workspace/mise.toml"), "").unwrap();
        tool(root, "inventory", "printf '{}'");
        tool(
            root,
            "mise",
            r#"case "$3" in
exec)
    test "$9" = register-workspace
    test "$MISE_OVERRIDE_CONFIG_FILENAMES" = mise.toml
    test "$MISE_CEILING_PATHS" = "$PWD/Meta"
    test "$MISE_TRUSTED_CONFIG_PATHS" = "$2:$PWD/.config/mise/conf.d"
    test "$MISE_ACTIVATE_AGGRESSIVE" = 1
    test ! -f build/tools-releases/install.lock
    printf 'registered' > registration ;;
which) printf '%s/commands/inventory\n' "$PWD" ;;
*) exit 1 ;;
esac"#,
        );
        assert_eq!(read(), original);
        assert!(root.join("registration").is_file());
        let lock = fs::File::open(root.join("build/tools-releases/install.lock")).unwrap();
        lock.try_lock().unwrap();
        fs::write(root.join("Meta/tools-release.json"), "{}").unwrap();
        let busy = identity_command(root, "complete")
            .env("GITHUB_RUN_ID", "invalid")
            .output()
            .unwrap();
        assert_eq!(busy.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&busy.stderr).contains("tools installation guard is busy"));
        assert!(busy.stdout.is_empty());
        drop(lock);
        assert_eq!(read(), original);
        let empty = identity_command(root, "complete")
            .env("LEAN_OPTS", "")
            .output()
            .unwrap();
        let changed: serde_json::Value = serde_json::from_slice(&empty.stdout).unwrap();
        assert_ne!(changed["prefix"], original["prefix"]);
    }

    #[test]
    fn native_identity_preserves_registration_output_on_errors_only() {
        let fixture = shard_checkout("native-registration");
        let root = &fixture.0;
        let profile = root.join("Meta/checkpoint-workspace");
        fs::create_dir(&profile).unwrap();
        fs::write(profile.join("mise.toml"), "").unwrap();
        tool(
            root,
            "git",
            "printf 'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\n'",
        );
        tool(
            root,
            "mise",
            r#"printf 'one\n'
printf 'two\n' >&2
printf 'three\n'
printf '%131072s' ''
printf 'end\n' >&2
: > registered
if test -f fail; then exit 7; fi"#,
        );
        let invoke = || identity_command(root, "complete").output().unwrap();
        let ok = invoke();
        assert!(ok.status.success());
        assert!(ok.stderr.is_empty());
        assert!(root.join("registered").is_file());
        let prefix = format!(
            "Actions shard identity: one\ntwo\nthree\n{}end\n",
            " ".repeat(131072)
        );
        let failure = |out: std::process::Output| {
            assert_eq!(out.status.code(), Some(1));
            assert!(out.stdout.is_empty());
            String::from_utf8(out.stderr)
                .unwrap()
                .strip_prefix(&prefix)
                .unwrap()
                .to_owned()
        };
        fs::write(root.join("lake-manifest.json"), r#"{"packages":[]}"#).unwrap();
        let bad = identity_command(root, "complete")
            .env("GITHUB_RUN_ID", "invalid")
            .output()
            .unwrap();
        assert!(failure(bad).contains("exactly one mathlib"));
        fs::write(root.join("fail"), "").unwrap();
        let config = root.join(".config/mise/conf.d");
        fs::create_dir_all(&config).unwrap();
        fs::write(config.join("reg-workspace.toml"), "").unwrap();
        assert!(failure(invoke()).contains("7"));
        assert!(!root.join("build").exists());
    }

    #[test]
    fn native_identity_preserves_environment_bytes_and_invalid_pins() {
        use std::os::unix::ffi::OsStrExt;
        let fixture = shard_checkout("native-env");
        let root = &fixture.0;
        tool(
            root,
            "git",
            "printf 'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\n'",
        );
        let bytes = std::ffi::OsStr::from_bytes(b"abc\xff\xef\xaa");
        let complete = |key: &str, value: &std::ffi::OsStr| {
            identity_command(root, "complete")
                .env(key, value)
                .output()
                .unwrap()
        };
        let observed = complete("LEAN_OPTS", bytes);
        assert!(observed.status.success());
        assert_ne!(
            observed.stdout,
            complete("LEAN_OPTS", r"abc\udcff\udcef\udcaa".as_ref()).stdout
        );
        assert_eq!(complete("GITHUB_REF", bytes).status.code(), Some(1));
        let mut cmd = identity_command(root, "resume");
        cmd.envs([
            ("GITHUB_REF_PROTECTED", "true"),
            ("GITHUB_EVENT_NAME", "push"),
            ("GITHUB_REPOSITORY", "example/checkout"),
            ("STRATALINT_CACHE_WRITES", "true"),
        ])
        .env("LEAN_OPTS", bytes);
        assert!(cmd.output().unwrap().status.success());
        for key in [
            "STRATALINT_RELEASE_SEED_TAG",
            "STRATALINT_RELEASE_SEED_PRODUCER",
            "STRATALINT_SHARD_VERIFICATION",
        ] {
            let out = cmd.env(key, bytes).output().unwrap();
            assert_eq!(out.status.code(), Some(1));
            assert!(out.stdout.is_empty());
            cmd.env_remove(key);
        }
    }

    #[test]
    fn native_identity_tracks_config_only_in_snapshot_and_legacy_addresses() {
        let fixture = shard_checkout("native-config");
        let root = &fixture.0;
        tool(
            root,
            "git",
            "printf 'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\n'",
        );
        let config = root.join(".config/mise/conf.d");
        fs::create_dir_all(&config).unwrap();
        fs::write(config.join("reg-interface.toml"), "").unwrap();
        tool(
            root,
            "mise",
            r#"test "$2" = "$PWD/missing"
test "$MISE_CEILING_PATHS" = "$PWD"
printf '%s/commands/inventory\n' "$PWD""#,
        );
        tool(root, "inventory", r#"printf '{"config_dir":"./Reg/./"}'"#);
        let mut cmd = identity_command(root, "complete");
        cmd.env("TRURETURING_REG_CONFIG_DIR", "missing");
        let read = |out: std::process::Output| {
            assert!(out.status.success(), "{out:?}");
            serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap()
        };
        let before = read(cmd.output().unwrap());
        fs::create_dir(root.join("Reg")).unwrap();
        fs::write(root.join("Reg/lakefile.toml"), "name = 'reg'").unwrap();
        let after = read(cmd.output().unwrap());
        assert_eq!(before["prefix"], after["prefix"]);
        assert_ne!(before["snapshot_prefix"], after["snapshot_prefix"]);
        assert_ne!(before["legacy_prefix"], after["legacy_prefix"]);
        tool(
            root,
            "inventory",
            r#"printf 'inventory observed\n' >&2
printf '{}'"#,
        );
        assert_eq!(read(cmd.output().unwrap()), after);
        tool(root, "git", "printf 'git rejected\\n' >&2\nexit 8");
        let git_error = cmd.output().unwrap();
        assert_eq!(git_error.status.code(), Some(1));
        assert!(git_error.stdout.is_empty());
        assert!(
            git_error
                .stderr
                .starts_with(b"Actions shard identity: inventory observed\ngit rejected\n")
        );
        std::os::unix::fs::symlink("missing", root.join("lakefile.lean")).unwrap();
        let dangling = cmd.output().unwrap();
        assert_eq!(dangling.status.code(), Some(1));
        assert!(
            String::from_utf8_lossy(&dangling.stderr)
                .contains("Lake config is a symlink: lakefile.lean")
        );
    }

    #[test]
    fn native_identity_rejects_invalid_path_registrations_before_git() {
        let fixture = shard_checkout("native-paths");
        let root = &fixture.0;
        tool(root, "git", ": > called");
        let mut cmd = identity_command(root, "resume");
        cmd.envs([
            ("GITHUB_REF_PROTECTED", "true"),
            ("GITHUB_EVENT_NAME", "push"),
            ("GITHUB_REPOSITORY", "example/checkout"),
            ("STRATALINT_CACHE_WRITES", "true"),
        ]);
        let manifest = root.join("Meta/ci-cache-paths.json");
        let valid = fs::read(&manifest).unwrap();
        let mut reject = || {
            let out = cmd.output().unwrap();
            assert_eq!(out.status.code(), Some(1), "{out:?}");
            assert!(out.stdout.is_empty());
            assert!(String::from_utf8_lossy(&out.stderr).contains("cache path registration"));
            assert!(!root.join("called").exists());
        };
        for input in [
            r#"[1,{"dependency":[".lake/packages"],"project":[".lake/build"]}]"#,
            r#"{"schema_version":1,"layers":[[".lake/packages"],[".lake/build"]]}"#,
            r#"{"schema_version":1,"layers":{"dependency":[".lake/packages"],"project":[".lake/build"],"project":[".lake/build"]}}"#,
            r#"{"schema_version":1,"layers":{"dependency":[".lake/packages"],"project":[".lake/build/../lib"]}}"#,
            r#"{"schema_version":1,"layers":{"dependency":[".lake/packages",".lake/packages"],"project":[".lake/build"]}}"#,
        ] {
            fs::write(&manifest, input).unwrap();
            reject();
        }
        fs::write(manifest, valid).unwrap();
        fs::write(
            root.join("Meta/FILEMAP.toml"),
            r#"files = [{pattern = "Meta/ci-cache-paths.json"}, 0]"#,
        )
        .unwrap();
        reject();
    }

    #[test]
    fn native_identity_resume_checks_dispatch_and_observes_head_twice() {
        let fixture = shard_checkout("native-resume");
        let root = &fixture.0;
        tool(
            root,
            "git",
            r#"if test -f seen; then
    printf 'bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\n'
else
    printf 'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\n'
    : > seen
fi"#,
        );
        let rejected = identity_command(root, "resume").output().unwrap();
        assert_eq!(rejected.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&rejected.stderr).contains("authorized protected branch"));
        assert!(!root.join("seen").exists());
        let reference = "refs/heads/integration-ci-resume-tests";
        let mut cmd = identity_command(root, "resume");
        cmd.envs([
            ("GITHUB_REF", reference),
            ("GITHUB_EVENT_NAME", "workflow_dispatch"),
            ("GITHUB_REPOSITORY", "example/checkout"),
            ("GITHUB_REF_PROTECTED", "true"),
            ("STRATALINT_CACHE_WRITES", "true"),
            ("STRATALINT_CACHE_SOURCE_REF", reference),
            ("STRATALINT_CACHE_SOURCE_VALIDATED", "true"),
            ("STRATALINT_SHARD_VERIFICATION", "release-none"),
            (
                "STRATALINT_CACHE_SOURCE_COMMIT",
                "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            ),
            (
                "STRATALINT_CACHE_CHECKED_OUT_SHA",
                "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            ),
            ("STRATALINT_RELEASE_SEED_TAG", "v1"),
        ])
        .env(
            "GITHUB_WORKFLOW_REF",
            format!("example/checkout/.github/workflows/ci-publication-verify.yml@{reference}"),
        );
        let missing = cmd.output().unwrap();
        assert_eq!(missing.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&missing.stderr).contains("both Release pins"));
        assert!(!root.join("seen").exists());
        cmd.env(
            "STRATALINT_RELEASE_SEED_PRODUCER",
            "cccccccccccccccccccccccccccccccccccccccc",
        );
        let good = cmd.output().unwrap();
        assert!(good.status.success(), "{good:?}");
        let result: serde_json::Value = serde_json::from_slice(&good.stdout).unwrap();
        assert_eq!(result["owner"]["commit"], "b".repeat(40));
        assert!(result["legacy_prefix"].is_null());
        assert!(
            result["prefix"]
                .as_str()
                .unwrap()
                .starts_with("lean-shard-index-v1-")
        );
        let invalid = cmd
            .env("STRATALINT_SHARD_VERIFICATION", "scoped-eviction")
            .output()
            .unwrap();
        assert_eq!(invalid.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&invalid.stderr).contains("known scenario"));
    }

    #[test]
    #[ignore = "requires the assembled compiler package"]
    fn actions_shard_identity() {
        use std::os::unix::ffi::OsStrExt;
        let fixture = shard_checkout("shard-identity");
        let root = &fixture.0;
        let package = package();
        let executable = package.join("bin/trureturing-compiler-cache");
        let wire = package.join("lib/checkpoint/tools/scripts/worktree/lean_actions_shards.py");
        let compare =
            |state: &str, run: &str, attempt: &str, expected: i32, opts: Option<&[u8]>| {
                let mut old = Command::new("python3");
                old.arg("-B")
                    .arg(&wire)
                    .args(["identity", "--state", state]);
                let mut new = Command::new(&executable);
                new.arg("actions-shard-identity").arg(root).arg(state);
                let results = [old, new].map(|mut command| {
                    command
                        .current_dir(root)
                        .envs([
                            ("GITHUB_EVENT_NAME", "push"),
                            ("GITHUB_REF_PROTECTED", "true"),
                            (
                                "GITHUB_REF",
                                "refs/heads/integration-ci-shard-identity-tests",
                            ),
                            ("GITHUB_REPOSITORY", "the-omega-institute/trureturing"),
                            ("STRATALINT_CACHE_WRITES", "true"),
                            ("GITHUB_RUN_ID", run),
                            ("GITHUB_RUN_ATTEMPT", attempt),
                        ])
                        .env_remove("STRATALINT_SHARD_VERIFICATION");
                    if let Some(bytes) = opts {
                        command.env("LEAN_OPTS", std::ffi::OsStr::from_bytes(bytes));
                    }
                    let output = command.output().unwrap();
                    assert_eq!(
                        output.status.code(),
                        Some(expected),
                        "{}",
                        String::from_utf8_lossy(&output.stderr)
                    );
                    if expected == 0 {
                        Some(serde_json::from_slice::<serde_json::Value>(&output.stdout).unwrap())
                    } else {
                        None
                    }
                });
                assert_eq!(results[0], results[1]);
            };
        for state in ["complete", "resume"] {
            compare(state, "17", "1", 0, None);
            compare(state, "invalid", "1", 1, None);
            compare(state, "17", "", 1, None);
            compare(state, "17", "1", 0, Some(b"abc\xff\xef\xaa"));
        }
        compare("invalid", "17", "1", 2, None);
        fs::create_dir(root.join("Reg")).unwrap();
        fs::write(root.join("Reg/lakefile.toml"), "name = 'reg'").unwrap();
        for state in ["complete", "resume"] {
            compare(state, "17", "1", 0, None);
        }
    }

    #[test]
    #[ignore = "requires the assembled compiler package"]
    fn actions_shard_plan() {
        let fixture = shard_checkout("shard-plan");
        let root = &fixture.0;
        let package = package();
        let compiler = package.join("bin/trureturing-compiler-cache");
        let oracle = package.join("lib/checkpoint/tools/scripts/worktree/lean_actions_shards.py");
        let generator = root.join("actions_shard_index.py");
        fs::write(&generator, actions_shard_index_fixture()).unwrap();
        let index = root.join("index.json");
        let variables = [
            ("GITHUB_RUN_ID", "17"),
            ("GITHUB_RUN_ATTEMPT", "1"),
            ("GITHUB_REF", "refs/heads/dev"),
        ];
        assert!(
            Command::new("python3")
                .current_dir(root)
                .envs(variables)
                .args(["-I", "-B"])
                .arg(generator)
                .arg(&package)
                .arg(root)
                .arg(&index)
                .status()
                .unwrap()
                .success()
        );
        let compare = |extra: &[&str], expected: i32| {
            let mut historical = Command::new("python3");
            historical
                .arg("-B")
                .arg(&oracle)
                .args(["restore-plan", "--state", "complete"]);
            let mut candidate = Command::new(&compiler);
            candidate
                .arg("actions-shard-restore-plan")
                .arg(root)
                .arg("complete");
            let results = [historical, candidate].map(|mut command| {
                let output = command
                    .current_dir(root)
                    .envs(variables)
                    .arg("--index")
                    .arg(&index)
                    .args(extra)
                    .output()
                    .unwrap();
                assert_eq!(
                    output.status.code(),
                    Some(expected),
                    "{}",
                    String::from_utf8_lossy(&output.stderr)
                );
                if expected == 0 {
                    serde_json::from_slice(&output.stdout).unwrap()
                } else {
                    serde_json::Value::Null
                }
            });
            assert_eq!(results[0], results[1]);
            results.into_iter().next().unwrap()
        };
        let mut record: serde_json::Value =
            serde_json::from_slice(&fs::read(&index).unwrap()).unwrap();
        let mut expected = record["entries"].clone();
        expected.as_object_mut().unwrap().remove("report");
        assert_eq!(compare(&[], 0), expected);
        fs::write(root.join("empty.txt"), "").unwrap();
        assert_eq!(
            compare(&["--targets-file", "empty.txt"], 0),
            serde_json::json!({})
        );
        record["binding"].as_object_mut().unwrap().remove("runtime");
        fs::write(&index, serde_json::to_vec(&record).unwrap()).unwrap();
        assert_eq!(compare(&[], 0), expected);
        record["binding"]["execution"] = serde_json::json!("unexpected");
        fs::write(&index, serde_json::to_vec(&record).unwrap()).unwrap();
        compare(&[], 1);
        compare(
            &["--target", "D5.Example", "--targets-file", "empty.txt"],
            2,
        );
    }

    #[test]
    #[ignore = "requires the assembled compiler package"]
    fn actions_shard_install() {
        let fixture = shard_checkout("shard-install");
        let script = fixture.0.join("install.py");
        fs::write(&script, actions_shard_install_fixture()).unwrap();
        let result = Command::new("python3")
            .current_dir(&fixture.0)
            .env("GITHUB_RUN_ID", "17")
            .env("GITHUB_RUN_ATTEMPT", "1")
            .env(
                "GITHUB_REF",
                "refs/heads/integration-ci-shard-install-tests",
            )
            .env("GITHUB_EVENT_NAME", "push")
            .env("GITHUB_REF_PROTECTED", "true")
            .env("GITHUB_REPOSITORY", "the-omega-institute/trureturing")
            .env("STRATALINT_CACHE_WRITES", "true")
            .env_remove("STRATALINT_SHARD_VERIFICATION")
            .arg("-B")
            .arg(script)
            .arg(package())
            .arg(&fixture.0)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }

    #[test]
    #[ignore = "requires the assembled compiler package and pinned Lake"]
    fn checkpoint() {
        Drivers::stage("checkpoint", &[("checkpoint.py", checkpoint_driver())])
            .run("checkpoint.py", &[publication()]);
    }

    #[test]
    #[ignore = "requires the extracted compiler archive and pinned Lake"]
    fn sparse() {
        let source = env::var_os("COMPILER_CACHE_SOURCE").expect("set COMPILER_CACHE_SOURCE");
        Drivers::stage("sparse", &sparse_drivers())
            .run("sparse_package.py", &[package().into(), source]);
    }

    #[test]
    #[ignore = "requires the assembled compiler package, its two source issuers and pinned Lake"]
    fn lake_seed() {
        let args = |observations, issuer: &str| {
            [
                publication(),
                env::var_os(observations).expect("set issuer observations checkout"),
                env::var_os("PREVIOUS_COMPILER_PUBLICATION")
                    .expect("set PREVIOUS_COMPILER_PUBLICATION"),
                issuer.into(),
            ]
        };
        let drivers = Drivers::stage("lake-seed", &[("lake_seed.py", lake_seed_driver())]);
        drivers.run(
            "lake_seed.py",
            &args(
                "LAKE_SEED_CURRENT",
                "3965a19507e1736dfd1a6239cd9b0d0b4c12df32",
            ),
        );
        drivers.run(
            "lake_seed.py",
            &args(
                "LAKE_SEED_HISTORICAL",
                "2357651bf339ec2e691a62f4a8dc8445a09276d4",
            ),
        );
    }

    #[test]
    #[ignore = "requires the extracted compiler archive and pinned historical tools"]
    fn catalog() {
        let mut arguments = vec![publication()];
        for (variable, flag) in [
            ("COMPILER_CACHE_CATALOG_TOOLS", "--archive"),
            ("COMPILER_CACHE_CATALOG_OBJECTS", "--host-objects"),
        ] {
            if let Some(value) = env::var_os(variable) {
                arguments.extend([flag.into(), value]);
            }
        }
        Drivers::stage("catalog", &catalog_drivers()).run("replay.py", &arguments);
    }
}
