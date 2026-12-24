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

    fn shard_workspace(name: &str) -> Drivers {
        Drivers::stage(name, &[
            ("lean-toolchain", b"leanprover/lean4:v4.35.0"),
            ("lakefile.toml", b"name = 'fixture'"),
            ("Meta/FILEMAP.toml", br#"files = [{pattern = "Meta/ci-cache-paths.json"}]"#),
            ("Meta/ci-cache-paths.json", br#"{"schema_version":1,"layers":{"dependency":[".lake/packages"],"project":[".lake/build/lib"]}}"#),
            ("lake-manifest.json", br#"{"packages":[{"name":"mathlib","rev":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}]}"#),
            ("lean-report-inputs.json", br#"{"report_execution":{"environment":["LEAN_OPTS"]}}"#),
        ])
    }

    fn shard_checkout(name: &str) -> Drivers {
        let fixture = shard_workspace(name);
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
        // A concurrent test may fork while this executable is open for
        // writing. On Linux the inherited writer can cause ETXTBSY. Keep
        // the writable descriptor in a child and wait for it to close.
        let contents = format!("#!/bin/sh\nset -eu\n{body}\n");
        let written = Command::new(env::current_exe().unwrap())
            .current_dir(&commands)
            .args([
                "--exact",
                "installed::fixture_writer_preserves_bytes",
                "--",
                "write-shard-fixture",
            ])
            .env_clear()
            .env("SHARD_FIXTURE", &contents)
            .output()
            .unwrap();
        assert!(written.status.success(), "{written:?}");
        let staged = commands.join("fixture.tmp");
        assert_eq!(fs::read(&staged).unwrap(), contents.as_bytes());
        fs::set_permissions(&staged, fs::Permissions::from_mode(0o755)).unwrap();
        fs::rename(staged, file).unwrap();
    }

    #[test]
    fn fixture_writer_preserves_bytes() {
        if env::args_os().any(|arg| arg == "write-shard-fixture") {
            let contents = env::var("SHARD_FIXTURE").unwrap();
            let mut file = fs::File::create_new("fixture.tmp").unwrap();
            std::io::Write::write_all(&mut file, contents.as_bytes()).unwrap();
            return;
        }
        use std::os::unix::fs::PermissionsExt;
        let fixture = shard_workspace("writer with space");
        let path = fixture.0.join("commands/inventory");
        for data in ["$PWD\n中", r"\000 $$ '"] {
            tool(&fixture.0, "inventory", data);
            assert_eq!(
                fs::read_to_string(&path).unwrap(),
                format!("#!/bin/sh\nset -eu\n{data}\n")
            );
            assert_eq!(
                fs::metadata(&path).unwrap().permissions().mode() & 0o777,
                0o755
            );
        }
    }

    #[test]
    fn native_identity_reads_both_environment_fields_before_list_validation() {
        let fixture = shard_checkout("declaration");
        let root = &fixture.0;
        tool(root, "git", "echo called >> attempts; exit 9");
        for (input, reason) in [
            (&b"{}"[..], "KeyError: 'report_execution'"),
            (br#"{"report_execution": {}}"#, "KeyError: 'environment'"),
            (
                br#"{"report_execution": null}"#,
                "TypeError: 'NoneType' object is not subscriptable",
            ),
            (
                br#"{"report_execution": []}"#,
                "TypeError: list indices must be integers or slices, not str",
            ),
            (
                br#"{"report_execution":{"environment":null}}"#,
                "ValueError: dependency save environment registration is invalid",
            ),
            (
                b"{\r\n",
                "json.decoder.JSONDecodeError: Expecting property name enclosed in double quotes: line 2 column 1 (char 2)",
            ),
            (
                b"\xff",
                "UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 0: invalid start byte",
            ),
        ] {
            fs::write(root.join("lean-report-inputs.json"), input).unwrap();
            let out = identity_command(root, "complete").output().unwrap();
            assert_eq!(out.status.code(), Some(1));
            assert!(out.stdout.is_empty());
            assert_eq!(
                out.stderr,
                format!("Actions shard identity: {reason}\n\n").as_bytes()
            );
        }
        assert!(!root.join("attempts").exists());
    }

    #[test]
    fn native_identity_reports_install_guard_path_before_observing_git() {
        let fixture = shard_checkout("lock-error");
        let root = &fixture.0;
        fs::write(root.join("Meta/tools-release.json"), "{}").unwrap();
        tool(root, "git", "echo early >> attempts; exit 9");
        let cache = root.join("build/tools-releases");
        let lock = cache.join("install.lock");
        let check = |path: &std::path::Path, reason: &str| {
            let output = identity_command(root, "complete").output().unwrap();
            assert_eq!(output.status.code(), Some(1));
            assert!(output.stdout.is_empty());
            let path = path
                .parent()
                .unwrap()
                .canonicalize()
                .unwrap()
                .join(path.file_name().unwrap());
            assert_eq!(
                output.stderr,
                format!("Actions shard identity: {reason}: '{}'\n\n", path.display()).as_bytes()
            );
        };
        fs::create_dir(root.join("build")).unwrap();
        fs::write(&cache, "keep").unwrap();
        check(&cache, "FileExistsError: [Errno 17] File exists");
        assert_eq!(fs::read(&cache).unwrap(), b"keep");
        fs::remove_file(&cache).unwrap();
        fs::create_dir_all(&lock).unwrap();
        check(&lock, "IsADirectoryError: [Errno 21] Is a directory");
        assert!(!root.join("attempts").exists());
        fs::remove_dir(&lock).unwrap();
        tool(root, "git", "echo aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
        assert!(
            identity_command(root, "complete")
                .output()
                .unwrap()
                .status
                .success()
        );
    }

    #[test]
    fn native_identity_preserves_command_failures_without_retry() {
        let fixture = shard_checkout("native-exit");
        let root = &fixture.0;
        tool(root, "git", "echo called >> attempts\nkill -TERM $$");
        let check = |expected: &str| {
            let out = identity_command(root, "complete").output().unwrap();
            assert_eq!(out.status.code(), Some(1));
            assert!(out.stdout.is_empty());
            assert_eq!(
                out.stderr,
                format!("Actions shard identity: {expected}\n\n").as_bytes()
            );
        };
        check(
            "subprocess.CalledProcessError: Command '['git', 'rev-parse', '--verify', 'HEAD']' died with <Signals.SIGTERM: 15>.",
        );
        assert_eq!(
            fs::read_to_string(root.join("attempts")).unwrap(),
            "called\n"
        );
        fs::remove_file(root.join("commands/git")).unwrap();
        check("FileNotFoundError: [Errno 2] No such file or directory: 'git'");
        tool(root, "git", "echo aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
        assert!(
            identity_command(root, "complete")
                .output()
                .unwrap()
                .status
                .success()
        );
    }

    #[test]
    fn native_identity_passes_registration_paths_with_colons_verbatim() {
        let fixture = shard_checkout("native:registration");
        let root = &fixture.0;
        let commands = shard_workspace("registration-command-path");
        fs::create_dir_all(root.join("Meta/checkpoint-workspace")).unwrap();
        fs::write(root.join("Meta/checkpoint-workspace/mise.toml"), "").unwrap();
        tool(
            &commands.0,
            "mise",
            r#"test "$9" = register-workspace
test "$MISE_TRUSTED_CONFIG_PATHS" = "$2:$PWD/.config/mise/conf.d"
echo register >> calls"#,
        );
        tool(
            &commands.0,
            "git",
            "echo git >> calls\necho aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        );
        let out = identity_command(root, "complete")
            .env("PATH", commands.0.join("commands"))
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        assert_eq!(fs::read(root.join("calls")).unwrap(), b"register\ngit\n");
    }

    #[test]
    fn native_identity_decodes_child_text_before_exit_status() {
        let fixture = shard_checkout("child-text");
        let root = &fixture.0;
        let check = |program, script, reason| {
            tool(root, program, script);
            let out = identity_command(root, "complete").output().unwrap();
            assert_eq!(out.status.code(), Some(1));
            assert!(out.stdout.is_empty());
            assert_eq!(out.stderr, format!("Actions shard identity: UnicodeDecodeError: 'utf-8' codec can't decode {reason}\n\n").as_bytes());
        };
        check(
            "git",
            r"printf 'x\r\n\342\202'; exit 8",
            "bytes in position 3-4: unexpected end of data",
        );
        let config = root.join(".config/mise/conf.d");
        fs::create_dir_all(&config).unwrap();
        fs::write(config.join("reg-interface.toml"), "").unwrap();
        check(
            "mise",
            r"printf '\377\n'",
            "byte 0xff in position 0: invalid start byte",
        );
        tool(root, "mise", r#"printf '%s/commands/inventory\r\n' "$PWD""#);
        tool(root, "inventory", "printf '{}'");
        tool(
            root,
            "git",
            r"printf ' aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\034\r\n'",
        );
        let out = identity_command(root, "complete").output().unwrap();
        assert!(out.status.success(), "{out:?}");
        assert!(!out.stdout.contains(&0x1c));
        assert!(!String::from_utf8(out.stdout).unwrap().contains(r"\u001c"));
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
        assert_eq!(
            busy.stderr,
            format!(
                "Actions shard identity: BlockingIOError: [Errno {}] Resource temporarily unavailable\n\n\
                 The above exception was the direct cause of the following exception:\n\n\
                 OSError: tools installation guard is busy\n\n",
                libc::EWOULDBLOCK
            )
            .as_bytes()
        );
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
    fn native_identity_reads_inventory_bytes_and_reports_the_first_invalid_field() {
        let fixture = shard_checkout("native-inventory");
        let root = &fixture.0;
        let config = root.join(".config/mise/conf.d");
        fs::create_dir_all(&config).unwrap();
        fs::write(config.join("reg-interface.toml"), "").unwrap();
        tool(
            root,
            "git",
            "printf 'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\\n'",
        );
        tool(root, "inventory", "/bin/cat reply");
        let run = |input: &[u8]| {
            fs::write(root.join("reply"), input).unwrap();
            identity_command(root, "complete")
                .env(
                    "TRURETURING_INTERFACE_INVENTORY",
                    root.join("commands/inventory"),
                )
                .output()
                .unwrap()
        };
        let reference = run(b"{}");
        assert!(reference.status.success(), "{reference:?}");
        for (input, reason) in [
            (
                b"".as_slice(),
                "json.decoder.JSONDecodeError: Expecting value: line 1 column 1 (char 0)",
            ),
            (
                br#"{"config_dir":"#,
                "json.decoder.JSONDecodeError: Expecting value: line 1 column 15 (char 14)",
            ),
            (
                b"\xff",
                "UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 0: invalid start byte",
            ),
            (
                br#"{"config_dir":"valid","config_dir":null}"#,
                "TypeError: argument should be a str or an os.PathLike object where __fspath__ returns a str, not 'NoneType'",
            ),
            (
                br#"{"config_dir":-0}"#,
                "TypeError: argument should be a str or an os.PathLike object where __fspath__ returns a str, not 'int'",
            ),
            (
                br#"{"config_dir":18446744073709551616}"#,
                "TypeError: argument should be a str or an os.PathLike object where __fspath__ returns a str, not 'int'",
            ),
            (
                br#"{"config_dir":1e400}"#,
                "TypeError: argument should be a str or an os.PathLike object where __fspath__ returns a str, not 'float'",
            ),
            (
                b"\"\\ud800\0\"",
                "json.decoder.JSONDecodeError: Invalid control character at: line 1 column 8 (char 7)",
            ),
            (
                b"\"\\ud800\xed\xa0\x80\"x",
                "json.decoder.JSONDecodeError: Extra data: line 1 column 10 (char 9)",
            ),
            (br#"{"other":1}"#, "KeyError: 'config_dir'"),
            (
                b"{\"config_dir\":\"\xed\xa0\x80\",\"a\":\"\xed\xbf\x81\xff",
                "UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 28: invalid start byte",
            ),
            (
                b"{\"x\":\"\xed\xa0\x80\0\"}",
                "json.decoder.JSONDecodeError: Invalid control character at: line 1 column 8 (char 7)",
            ),
            (
                br#"{"x":"\ud800","y":!}"#,
                "json.decoder.JSONDecodeError: Expecting value: line 1 column 19 (char 18)",
            ),
        ] {
            let failure = run(input);
            assert_eq!(failure.status.code(), Some(1));
            assert!(failure.stdout.is_empty());
            assert_eq!(
                failure.stderr,
                format!("Actions shard identity: {reason}\n\n").as_bytes()
            );
        }
        // An escaped name must never read the internal marker from disk.
        for name in ["\u{e000}d800", "\u{e000}dcfe", "\u{e000}e000"] {
            let dir = root.join(name);
            fs::create_dir(&dir).unwrap();
            fs::write(dir.join("lakefile.lean"), "poison").unwrap();
        }
        let marker = root.join("\u{e000}");
        fs::create_dir(&marker).unwrap();
        fs::write(marker.join("lakefile.lean"), "real").unwrap();
        let direct = run(br#"{"config_dir":"\ue000"}"#);
        assert!(direct.status.success());
        assert_ne!(direct.stdout, reference.stdout);
        let escaped = run(br#"{"config_dir":"\ue000","sources":["\ud800"]}"#);
        assert_eq!(escaped.stdout, direct.stdout);
        assert!(escaped.status.success());
        std::os::unix::fs::symlink(root.join("lean-toolchain"), marker.join("lakefile.toml"))
            .unwrap();
        let failure = run(br#"{"config_dir":"\ue000","unused":"\ud800"}"#);
        assert_eq!(failure.status.code(), Some(1));
        assert_eq!(failure.stderr, "Actions shard identity: ValueError: Lake config is a symlink: \u{e000}/lakefile.toml\n\n".as_bytes());
        for input in [
            br#"{"config_dir":"\ud800"}"#.as_slice(),
            b"{\"config_dir\":\"\xed\xa0\x80\"}",
            b"{\"config_dir\":\"valid\",\"unused\":\"\xed\xb0\x80\"}",
            br#"{"config_dir":"\udcfe"}"#,
            br#"{"config_dir":"valid","source_dir":"\ud800","build":"\udfff"}"#,
            br#"{"config_dir":"valid","source_dir":1e400,"unused":[-Infinity,Infinity,NaN]}"#,
            b"\xef\xbb\xbf{}".as_slice(),
            b"\xff\xfe{\0}\0",
            b"\0{\0}",
            b"\0\0\0{\0\0\0}",
            b"{\0\0\0}\0\0\0",
            br#"{"config_dir":null,"config_dir":"valid","unused":"\ud800"}"#,
            b"{}",
        ] {
            let restored = run(input);
            assert!(restored.status.success(), "{restored:?}");
            assert_eq!(restored.stdout, reference.stdout);
            assert!(restored.stderr.is_empty());
        }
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
        let workspace = root.canonicalize().unwrap();
        assert_eq!(
            failure(invoke()),
            format!(
                "subprocess.CalledProcessError: Command '['mise', '-C', '{0}/Meta/checkpoint-workspace', 'exec', 'http:trureturing-compiled-judge-runtime', '--', 'trureturing-compiled-judge-runtime', '--host-root', '{0}', 'register-workspace']' returned non-zero exit status 7.\n\n",
                workspace.display()
            )
        );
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
        assert_eq!(
            git_error.stderr,
            b"Actions shard identity: inventory observed\ngit rejected\nsubprocess.CalledProcessError: Command '['git', 'rev-parse', '--verify', 'HEAD']' returned non-zero exit status 8.\n\n"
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
        let fixture = shard_workspace("native-paths");
        let root = &fixture.0;
        tool(
            root,
            "git",
            r#"printf '%s\n' "$@" >> called
printf 'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\n'"#,
        );
        let mut cmd = identity_command(root, "resume");
        cmd.envs([
            ("GITHUB_REF_PROTECTED", "true"),
            ("GITHUB_EVENT_NAME", "push"),
            ("GITHUB_REPOSITORY", "example/checkout"),
            ("STRATALINT_CACHE_WRITES", "true"),
        ]);
        let manifest = root.join("Meta/ci-cache-paths.json");
        let filemap = root.join("Meta/FILEMAP.toml");
        let valid = fs::read(&manifest).unwrap();
        let registered = fs::read(&filemap).unwrap();
        let mut reject = |kind: &str, reason: &str| {
            let out = cmd.output().unwrap();
            assert_eq!(out.status.code(), Some(1), "{out:?}");
            assert!(out.stdout.is_empty());
            assert_eq!(
                String::from_utf8(out.stderr).unwrap(),
                format!(
                    "Actions shard identity: {kind}: {reason}\n\nThe above exception was the direct cause of the following exception:\n\nlean_actions.CachePathRegistrationError: cache path registration Meta/ci-cache-paths.json: {reason}\n\n"
                )
            );
            assert!(!root.join("called").exists());
        };
        let schema = "invalid schema or layer";
        for (input, reason) in [
            (
                r#"[1,{"dependency":[".lake/packages"],"project":[".lake/build"]}]"#,
                schema,
            ),
            (
                r#"{"schema_version":1,"layers":[[".lake/packages"],[".lake/build"]]}"#,
                schema,
            ),
            (r#"{"schema_version":2,"layers":{}}"#, schema),
            (
                r#"{"schema_version":NaN,"layers":{"dependency":[".lake/packages"],"project":[".lake/build"]}}"#,
                schema,
            ),
            (r#"{"a":Infinity,"a":-0}"#, "duplicate field: a"),
            (r#"{"schema_version":1,"layers":{"other":[]}}"#, schema),
            (r#"{"schema_version":1,"layers":{},"extra":0}"#, schema),
            (
                r#"{"schema_version":1,"layers":{"dependency":[".lake/packages"],"project":[".lake/build"],"project":[".lake/build"]}}"#,
                "duplicate field: project",
            ),
            (
                r#"{"unknown":{"a":0,"\u0061":1},"later":"#,
                "duplicate field: a",
            ),
            (
                r#"{"schema_version":1,"layers":{"project":[]}}"#,
                "missing paths for dependency",
            ),
            (
                r#"{"schema_version":1,"layers":{"project":[],"dependency":[".lake/packages",".lake/packages"]}}"#,
                "duplicate paths for dependency",
            ),
            (
                r#"{"schema_version":1,"layers":{"project":[],"dependency":[".lake/packages",".lake/packages",false]}}"#,
                "invalid path for dependency: False",
            ),
            (
                "{\r\n!",
                "Expecting property name enclosed in double quotes: line 2 column 1 (char 2)",
            ),
            (
                r#"{"x":1,}"#,
                "Illegal trailing comma before end of object: line 1 column 7 (char 6)",
            ),
            (
                "\u{feff}{}",
                "Unexpected UTF-8 BOM (decode using utf-8-sig): line 1 column 1 (char 0)",
            ),
        ] {
            fs::write(&manifest, input).unwrap();
            let kind = if reason.contains("(char ") {
                "json.decoder.JSONDecodeError"
            } else {
                "ValueError"
            };
            reject(kind, reason);
        }
        for (project, reason) in [
            ("null", "missing paths for project"),
            ("[]", "missing paths for project"),
            (
                r#"[".lake/build",".lake/build"]"#,
                "duplicate paths for project",
            ),
            (
                r#"[".lake/build/../lib"]"#,
                "invalid path for project: '.lake/build/../lib'",
            ),
            (r#"["a'b"]"#, r#"invalid path for project: "a'b""#),
            (r#"["x\ny"]"#, r"invalid path for project: 'x\ny'"),
            ("[1]", "invalid path for project: 1"),
            (
                "[900719925474099312345]",
                "invalid path for project: 900719925474099312345",
            ),
            (
                r#"[{"a":0,"b":-0}]"#,
                "invalid path for project: {'a': 0, 'b': 0}",
            ),
            ("[NaN]", "invalid path for project: nan"),
            ("[Infinity]", "invalid path for project: inf"),
            ("[1e400]", "invalid path for project: inf"),
            (
                r#"[".lake/build/NaN",[-0.0,-Infinity,"1e400",-900719925474099312345]]"#,
                "invalid path for project: [-0.0, -inf, '1e400', -900719925474099312345]",
            ),
            ("[true]", "invalid path for project: True"),
            (r#"["\ud800"]"#, r"invalid path for project: '\ud800'"),
            (r#"["\udcfe"]"#, r"invalid path for project: '\udcfe'"),
            ("[null]", "invalid path for project: None"),
            (
                r#"[{"z":2,"a":["x",false,null]}]"#,
                "invalid path for project: {'z': 2, 'a': ['x', False, None]}",
            ),
        ] {
            fs::write(&manifest, format!(r#"{{"schema_version":1,"layers":{{"dependency":[".lake/packages"],"project":{project}}}}}"#)).unwrap();
            reject("ValueError", reason);
        }
        // FILEMAP is checked before even opening the missing manifest.
        fs::remove_file(&manifest).unwrap();
        let literal = "manifest must have one literal FILEMAP entry";
        for (input, reason) in [
            ("", literal),
            (r#"files = [{pattern = "Meta/*.json"}]"#, literal),
            (
                r#"files = [{pattern = "Meta/ci-cache-paths.json"}, {pattern = "Meta/ci-cache-paths.json"}]"#,
                literal,
            ),
            (
                r#"files = [{pattern = "Meta/ci-cache-paths.json"}, 0]"#,
                "'int' object has no attribute 'get'",
            ),
            ("files = true", "'bool' object is not iterable"),
            ("files = [", "Invalid value (at end of document)"),
            (
                "[[files]]\npattern = ?",
                "Invalid value (at line 2, column 11)",
            ),
        ] {
            fs::write(&filemap, input).unwrap();
            let kind = match reason {
                "'int' object has no attribute 'get'" => "AttributeError",
                "'bool' object is not iterable" => "TypeError",
                _ if reason == literal => "ValueError",
                _ => "tomllib.TOMLDecodeError",
            };
            reject(kind, reason);
        }
        for (path, original) in [(&filemap, registered), (&manifest, valid)] {
            fs::write(path, [0xff]).unwrap();
            reject(
                "UnicodeDecodeError",
                "'utf-8' codec can't decode byte 0xff in position 0: invalid start byte",
            );
            let absolute = path.canonicalize().unwrap();
            fs::remove_file(path).unwrap();
            reject(
                "FileNotFoundError",
                &format!(
                    "[Errno 2] No such file or directory: '{}'",
                    absolute.display()
                ),
            );
            fs::create_dir(path).unwrap();
            reject(
                "IsADirectoryError",
                &format!("[Errno 21] Is a directory: '{}'", absolute.display()),
            );
            fs::remove_dir(path).unwrap();
            fs::write(path, original).unwrap();
        }
        let recovered = cmd.output().unwrap();
        assert!(recovered.status.success(), "{recovered:?}");
        assert!(recovered.stderr.is_empty());
        let identity: serde_json::Value = serde_json::from_slice(&recovered.stdout).unwrap();
        assert_eq!(identity["owner"]["commit"], "a".repeat(40));
        assert_eq!(
            fs::read_to_string(root.join("called")).unwrap(),
            "rev-parse\n--verify\nHEAD\n".repeat(2)
        );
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
    fn native_plan_observes_arguments_before_registration_and_skips_owner() {
        let fixture = shard_checkout("native-plan");
        let root = &fixture.0;
        let profile = root.join("Meta/checkpoint-workspace");
        fs::create_dir(&profile).unwrap();
        fs::write(profile.join("mise.toml"), "").unwrap();
        tool(
            root,
            "mise",
            "test \"$9\" = register-workspace\n: > registered",
        );
        tool(root, "git", ": > read-owner\nexit 1");
        let invoke = |args: &[&str], status: i32, reason: &str| {
            let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-cache"))
                .env_clear()
                .current_dir(root)
                .env("PATH", root.join("commands"))
                .env("GITHUB_RUN_ID", "17")
                .env("GITHUB_RUN_ATTEMPT", "1")
                .args(["actions-shard-restore-plan", ".", "complete"])
                .args(args)
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(status), "{out:?}");
            assert!(out.stdout.is_empty());
            assert!(
                String::from_utf8_lossy(&out.stderr)
                    .trim_end()
                    .ends_with(reason),
                "{out:?}"
            );
            assert!(!root.join("read-owner").exists());
        };
        invoke(&[], 2, "the following arguments are required: --index");
        invoke(&["--help"], 1, "expected value at line 1 column 1");
        invoke(
            &["--index", "i", "--tar", "A"],
            2,
            "ambiguous option: --tar could match --target, --targets-file",
        );
        invoke(
            &["--targets-file", "bad", "--target", "A"],
            2,
            "argument --target: not allowed with argument --targets-file",
        );
        invoke(
            &["--index=i", "--targets-f=bad"],
            1,
            "No such file or directory: 'bad'",
        );
        assert!(!root.join("registered").exists());
        invoke(
            &["--ind", "i", "--target=A"],
            1,
            "Actions shard index missing",
        );
        assert!(root.join("registered").is_file());
    }

    #[test]
    fn native_plan_keeps_non_utf8_paths_distinct_from_replacement_characters() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;

        let fixture = shard_checkout("native-plan-paths");
        let root = &fixture.0;
        let profile = root.join("Meta/checkpoint-workspace");
        fs::create_dir(&profile).unwrap();
        fs::write(profile.join("mise.toml"), "").unwrap();
        tool(root, "mise", ": > registered");
        fs::write(root.join("index\u{fffd}"), b"invalid").unwrap();
        fs::write(root.join("scope\u{fffd}"), b"").unwrap();

        let raw = OsStr::from_bytes;
        for (index, targets) in [
            (
                vec![raw(b"--index"), raw(b"index\xff")],
                vec![raw(b"--targets-file"), raw(b"scope\xff")],
            ),
            (
                vec![raw(b"--index=index\xff")],
                vec![raw(b"--targets-file=scope\xff")],
            ),
        ] {
            let run = |extra: &[&OsStr]| {
                let mut command = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-cache"));
                command
                    .env_clear()
                    .current_dir(root)
                    .env("PATH", root.join("commands"))
                    .env("GITHUB_RUN_ID", "17")
                    .env("GITHUB_RUN_ATTEMPT", "1")
                    .args(["actions-shard-restore-plan", ".", "complete"])
                    .args(&index)
                    .args(extra);
                let out = command.output().unwrap();
                assert_eq!(out.status.code(), Some(1), "{out:?}");
                assert!(out.stdout.is_empty());
                String::from_utf8(out.stderr).unwrap()
            };
            // Targets are opened before registration, the index after it.
            assert_eq!(
                run(&targets),
                "FileNotFoundError: [Errno 2] No such file or directory: 'scope\\udcff'\n"
            );
            assert!(!root.join("registered").exists());
            let missing = run(&[]);
            assert_eq!(missing, "ValueError: Actions shard index missing\n");
            fs::remove_file(root.join("registered")).unwrap();
        }
    }

    fn shard_scope_workspace(root: &std::path::Path) -> String {
        use serde_json::json;
        use std::os::unix::fs::PermissionsExt;

        for (dir, name, build) in [
            ("Reg", "reg", "../.lake/build/reg"),
            (
                "tools/lean-inspector-reg",
                "regInspector",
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
                format!("name='{name}'\nbuildDir='{build}'\n"),
            )
            .unwrap();
        }
        fs::create_dir(root.join("D5")).unwrap();
        let mut query = String::from("arg --deps-json\narg --stdin\n");
        let mut headers = Vec::new();
        for (name, dependency) in [
            ("Example", "D5.Middle"),
            ("Leaf", ""),
            ("Middle", "D5.Leaf"),
            ("Other", ""),
            ("Peer", ""),
            ("Side", ""),
        ] {
            let path = format!("D5/{name}.lean");
            let mut imports = vec![
                json!({"module": "Init", "isMeta": false}),
                json!({"module": "Init", "isMeta": true}),
            ];
            let mut source = String::new();
            if !dependency.is_empty() {
                source = format!("import {dependency}\n");
                imports.push(json!({"module": dependency}));
            }
            fs::write(root.join(&path), source).unwrap();
            headers.push(json!({"errors": [], "result": {"imports": imports}}));
            query.push_str(&path);
            query.push('\n');
        }
        // The package replay runs before the workflow installs Lean.
        fs::write(
            root.join("headers.json"),
            json!({"imports": headers}).to_string(),
        )
        .unwrap();
        let lean = root.join("lean");
        fs::write(
            &lean,
            r#"#!/bin/sh
set -eu
printf 'arg %s\n' "$@" >> queries
cat >> queries
cat headers.json
"#,
        )
        .unwrap();
        fs::set_permissions(lean, fs::Permissions::from_mode(0o755)).unwrap();
        query
    }

    fn shard_scope_group(
        record: &mut serde_json::Value,
        group: &[&[&str]],
        payload: &str,
    ) -> String {
        use serde_json::json;
        use sha2::{Digest, Sha256};

        let key = format!("{:x}", Sha256::digest(serde_json::to_vec(group).unwrap()));
        for &name in group.iter().copied().flatten() {
            record["sources"][name] = json!("e".repeat(64));
        }
        record["layout"][&key] = json!(group);
        record["entries"][&key] = json!(payload.repeat(64));
        record["fingerprints"][&key] = json!("f".repeat(64));
        key
    }

    #[test]
    #[ignore = "requires the assembled compiler package"]
    fn actions_shard_plan() {
        use serde_json::{Value, json};

        let fixture = shard_checkout("shard-plan");
        let root = &fixture.0;
        let query = shard_scope_workspace(root);
        let queries = root.join("queries");
        let path = format!("{}:{}", root.display(), env::var("PATH").unwrap());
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
        let compare = |extra: &[&str], expected: Result<Value, (i32, &str)>, trace: &str| {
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
            for (label, mut command) in [("script", historical), ("package", candidate)] {
                fs::write(&queries, "").unwrap();
                let output = command
                    .current_dir(root)
                    .envs(variables)
                    .env("PATH", &path)
                    .arg("--index")
                    .arg(&index)
                    .args(extra)
                    .output()
                    .unwrap();
                let stderr = String::from_utf8_lossy(&output.stderr);
                let context = format!("{label} {extra:?}: {stderr}");
                assert_eq!(
                    output.status.code(),
                    Some(expected.as_ref().err().map_or(0, |e| e.0)),
                    "{context}"
                );
                assert_eq!(fs::read_to_string(&queries).unwrap(), trace, "{context}");
                match &expected {
                    Ok(plan) => {
                        assert!(stderr.is_empty(), "{context}");
                        assert_eq!(
                            serde_json::from_slice::<Value>(&output.stdout).unwrap(),
                            *plan,
                            "{context}"
                        );
                        if label == "package" {
                            assert_eq!(output.stdout, format!("{plan}\n").as_bytes(), "{context}");
                        }
                    }
                    Err((_, diagnostic)) => {
                        assert!(output.stdout.is_empty(), "{context}");
                        if label == "package" && output.status.code() == Some(1) {
                            assert_eq!(stderr, format!("{diagnostic}\n"), "{context}");
                        } else {
                            // The standalone script runs as __main__. The #296 binary
                            // imports its exception from lean_actions_shards.
                            let suffix = diagnostic
                                .strip_prefix("lean_actions_shards.")
                                .unwrap_or(diagnostic);
                            assert!(stderr.trim_end().ends_with(suffix), "{context}");
                        }
                    }
                }
            }
        };
        let mut record: Value = serde_json::from_slice(&fs::read(&index).unwrap()).unwrap();
        let example = record["layout"]
            .as_object()
            .unwrap()
            .keys()
            .next()
            .unwrap()
            .clone();
        let shared =
            shard_scope_group(&mut record, &[&["D5.Side"], &["D5.Peer", "D5.Middle"]], "a");
        // Two physical groups can refer to the same payload.
        let leaf = shard_scope_group(&mut record, &[&["D5.Leaf"]], "b");
        let other = shard_scope_group(&mut record, &[&["D5.Other"]], "9");
        let entries = record["entries"].clone();
        assert_eq!(entries[&example], entries[&leaf]);
        let selected = |groups: &[&str]| {
            let mut plan = json!({"extras": entries["extras"]});
            for &key in groups {
                plan[key] = entries[key].clone();
            }
            Ok(plan)
        };
        let save = |record: &Value| fs::write(&index, serde_json::to_vec(record).unwrap()).unwrap();
        save(&record);
        let all: [&str; 4] = [&example, &shared, &leaf, &other];
        compare(&[], selected(&all), "");
        // Linux permits raw byte names that macOS rejects at creation.
        #[cfg(target_os = "linux")]
        {
            use std::ffi::OsStr;
            use std::os::unix::ffi::OsStrExt;

            let raw = OsStr::from_bytes;
            fs::copy(&index, root.join(raw(b"index\xff"))).unwrap();
            fs::write(root.join(raw(b"scope\xff")), "").unwrap();
            fs::write(root.join("index\u{fffd}"), "invalid").unwrap();
            fs::write(root.join("scope\u{fffd}"), "D5.Unknown").unwrap();
            let out = Command::new(&compiler)
                .current_dir(root)
                .envs(variables)
                .arg("actions-shard-restore-plan")
                .arg(root)
                .args(["complete", "--index"])
                .arg(raw(b"index\xff"))
                .arg(raw(b"--targets-file=scope\xff"))
                .output()
                .unwrap();
            assert!(out.status.success(), "{out:?}");
            assert!(out.stderr.is_empty());
            assert_eq!(out.stdout, b"{}\n");
        }
        fs::write(root.join("empty.txt"), "").unwrap();
        compare(
            &["--index=./index.json/", "--targets-file=empty.txt/."],
            Ok(json!({})),
            "",
        );
        compare(&["--targets-file", "empty.txt"], Ok(json!({})), "");
        fs::write(root.join("targets"), " \n\t\u{3000}").unwrap();
        compare(&["--targets-file", "targets"], Ok(json!({})), "");
        compare(
            &["--target", "D5.Example"],
            selected(&[&example, &shared, &leaf]),
            &query,
        );
        // Neither a sibling shard nor a sibling module pulls in Middle's imports.
        for target in ["D5.Side", "D5.Peer"] {
            compare(&["--target", target], selected(&[&shared]), &query);
        }
        compare(
            &[
                "--target",
                "D5.Middle",
                "--target",
                "D5.Other",
                "--target",
                "D5.Middle",
            ],
            selected(&[&shared, &leaf, &other]),
            &query,
        );
        fs::write(
            root.join("targets"),
            "D5.Middle\u{3000}D5.Other\r\nD5.Middle\t",
        )
        .unwrap();
        compare(
            &["--targets-file", "targets"],
            selected(&[&shared, &leaf, &other]),
            &query,
        );
        compare(&["--target", ""], Err((1, "KeyError: ''")), &query);
        compare(
            &["--target", "D5.Unknown", "--target", "D5.Last"],
            Err((1, "KeyError: 'D5.Last'")),
            &query,
        );
        record["binding"].as_object_mut().unwrap().remove("runtime");
        save(&record);
        compare(&[], selected(&all), "");
        for field in ["entries", "fingerprints"] {
            record[field].as_object_mut().unwrap().remove(&leaf);
        }
        save(&record);
        compare(&["--target", "D5.Leaf"], selected(&[]), &query);
        let headers = root.join("headers.json");
        let mut broken: Value = serde_json::from_slice(&fs::read(&headers).unwrap()).unwrap();
        broken["imports"][3]["errors"] = json!(["parse"]);
        fs::write(headers, broken.to_string()).unwrap();
        compare(
            &["--target", "D5.Unknown"],
            Err((
                1,
                "ValueError: invalid Lean module header for D5.Other: ['parse']",
            )),
            &query,
        );
        fs::rename(&index, root.join("previous.json")).unwrap();
        compare(
            &["--target", "D5.Unknown"],
            Err((1, "ValueError: Actions shard index missing")),
            "",
        );
        record["binding"]["execution"] = json!("unexpected");
        save(&record);
        let incompatible = Err((
            1,
            "lean_actions_shards.IncompatibleShardBinding: incompatible Actions shard index binding",
        ));
        compare(&[], incompatible.clone(), "");
        compare(&["--targets-file", "empty.txt"], incompatible.clone(), "");
        compare(&["--target", "D5.Unknown"], incompatible, "");
        compare(
            &["--targets-file", "missing.txt"],
            Err((
                1,
                "FileNotFoundError: [Errno 2] No such file or directory: 'missing.txt'",
            )),
            "",
        );
        compare(
            &["--target", "D5.Example", "--targets-file", "missing.txt"],
            Err((
                2,
                "argument --targets-file: not allowed with argument --target",
            )),
            "",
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

    // Match the independent #205 reference before executing any of its Python.
    // The package being tested contains adapted readers, so use the recovered
    // issuer and copy only its declared scripts into the fresh driver directory.
    fn stage_catalog_reference(drivers: &Drivers) {
        use sha2::{Digest, Sha256};

        let root = PathBuf::from(env::var_os("LAKE_SEED_CURRENT").expect("set LAKE_SEED_CURRENT"));
        // Both a source checkout and a recovered issuer supply the same scripts.
        let manifest = include_str!("../lake-seed-inputs.sha256");
        assert_eq!(
            format!("{:x}", Sha256::digest(manifest.as_bytes())),
            "b5129cc4c46bc493aa37927cb23d8abea29285ae8a9fcc570eec6f4169b8713c",
            "wrong catalog issuer manifest"
        );
        for row in manifest.lines() {
            let (digest, name) = row.split_once("  ").unwrap();
            if !name.starts_with("tools/scripts/") {
                continue;
            }
            let path = root.join(name);
            assert!(fs::symlink_metadata(&path).unwrap().is_file(), "{name}");
            let bytes = fs::read(path).unwrap();
            assert_eq!(format!("{:x}", Sha256::digest(&bytes)), digest, "{name}");
            let staged = drivers.0.join(name);
            fs::create_dir_all(staged.parent().unwrap()).unwrap();
            fs::write(staged, bytes).unwrap();
        }
    }

    #[test]
    #[ignore = "requires the compiler archive and original catalog issuer inputs"]
    fn catalog() {
        let drivers = Drivers::stage("catalog", &catalog_drivers());
        let mut arguments = vec![publication()];
        if let Some(archive) = env::var_os("COMPILER_CACHE_CATALOG_TOOLS") {
            arguments.extend(["--archive".into(), archive]);
        } else {
            stage_catalog_reference(&drivers);
        }
        if let Some(objects) = env::var_os("COMPILER_CACHE_CATALOG_OBJECTS") {
            arguments.extend(["--host-objects".into(), objects]);
        }
        drivers.run("replay.py", &arguments);
    }
}
