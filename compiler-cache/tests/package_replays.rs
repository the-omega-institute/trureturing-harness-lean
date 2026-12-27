//! Installed-package regressions. Verus records the external inputs while
//! Cargo runs the assertions against the assembled candidate.

#[cfg(not(verus_keep_ghost))]
#[allow(dead_code)]
#[path = "../src/operation_budget.rs"]
mod operation_budget;

#[cfg(verus_keep_ghost)]
#[verifier::external]
fn publication_sources() -> [&'static [u8]; 3] {
    [
        include_bytes!("catalog/replay.rs"),
        include_bytes!("fixtures/package_commands.rs"),
        include_bytes!("fixtures/pin_commands.rs"),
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

#[cfg(not(verus_keep_ghost))]
mod installed {
    use super::*;
    use std::env;
    use std::ffi::OsString;
    use std::fs;
    use std::path::PathBuf;
    use std::process::Command;

    fn restrict_file_size(cmd: &mut Command, max: usize) {
        use std::os::unix::process::CommandExt;
        let limit = libc::rlimit {
            rlim_cur: max as libc::rlim_t,
            rlim_max: max as libc::rlim_t,
        };
        // SAFETY: the child uses only signal and setrlimit before exec.
        unsafe {
            cmd.pre_exec(move || {
                if libc::signal(libc::SIGXFSZ, libc::SIG_DFL) == libc::SIG_ERR
                    || libc::setrlimit(libc::RLIMIT_FSIZE, &limit) != 0
                {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
    }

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

        fn pin_command(&self) -> Command {
            let commands = env::var_os("REPLAY_COMMANDS").expect("set REPLAY_COMMANDS");
            let bin = self.0.join("bin");
            let temp = self.0.join("runner temp");
            fs::create_dir(&bin).unwrap();
            fs::create_dir(&temp).unwrap();
            for name in ["git", "gh"] {
                std::os::unix::fs::symlink(&commands, bin.join(name)).unwrap();
            }
            let mut cmd = Command::new(publication());
            cmd.current_dir(&self.0)
                .env_clear()
                .env("PATH", bin)
                .env("RUNNER_TEMP", temp)
                .env("GITHUB_OUTPUT", self.0.join("output"))
                .env("GITHUB_WORKSPACE", &self.0)
                .env("GITHUB_REPOSITORY", "the-omega-institute/trureturing")
                .env("GITHUB_SERVER_URL", "https://github.com")
                .env("GH_TOKEN", "local-fixture");
            cmd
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

    #[test]
    #[ignore = "requires the installed compiler and staged replay commands"]
    fn compiler_pin() {
        use std::time::{Duration, Instant};

        let [published, oldest, preferred, tip] = ["a", "b", "c", "d"].map(|s| s.repeat(40));
        let publish = "upload=true";
        let prior = "x=1\n";
        let done = "upload=false\nalready_published=true";
        let stale = "upload=false\nsuperseded=true";
        let queued = "upload=false\nsuperseded=true\nskipped_unpinned=true";
        for (case, attempt, workflow, pin) in [
            ("short-source", 1, &tip, None),
            ("short-output", 1, &tip, None),
            ("tip", 1, &tip, Some((tip.as_str(), publish))),
            ("truncated", 1, &tip, None),
            ("broken-release", 1, &tip, None),
            ("absent-release", 1, &tip, Some((&preferred, publish))),
            ("oldest", 1, &tip, Some((&oldest, publish))),
            ("preferred", 1, &tip, Some((&preferred, publish))),
            // Both runs lack an artifact. Only the queued run skipped pinning.
            ("queued", 2, &oldest, Some(("", queued))),
            ("lost", 2, &oldest, None),
            ("expired", 2, &oldest, None),
            ("failed-download", 2, &oldest, None),
            ("restored", 3, &oldest, Some((&oldest, "upload=false"))),
            ("published", 2, &published, Some((&published, done))),
            ("superseded", 2, &preferred, Some(("", stale))),
        ] {
            let resume = if case == "preferred" {
                preferred.as_str()
            } else {
                ""
            };
            let dir = Drivers::stage(case, &[("output", prior.as_bytes())]);
            let root = &dir.0;
            let temp = root.join("runner temp");
            let output = root.join("output");
            let mut cmd = dir.pin_command();
            cmd.arg("pin-compiler")
                .env("GITHUB_WORKFLOW_SHA", workflow)
                .env("GITHUB_RUN_ID", "97123")
                .env("GITHUB_RUN_ATTEMPT", attempt.to_string())
                .env("COMPILER_RESUME_SOURCE", resume)
                .env(
                    "PIN_CASE",
                    if matches!(case, "short-output" | "short-source") {
                        "tip"
                    } else {
                        case
                    },
                );
            if matches!(case, "short-output" | "short-source") {
                let cap = if case == "short-source" {
                    tip.len()
                } else {
                    prior.len() + format!("source={tip}\n").len()
                };
                restrict_file_size(&mut cmd, cap);
            }
            let until = Instant::now() + Duration::from_secs(15);
            let out = operation_budget::output_until(&mut cmd, until).unwrap();
            if let Ok(error) = fs::read_to_string(root.join("unexpected")) {
                panic!("{case}: {error}");
            }
            assert_eq!(
                out.status.code(),
                Some(if pin.is_some() { 0 } else { 1 }),
                "{case}: {out:?}"
            );
            if pin.is_none() {
                assert!(!out.stderr.is_empty(), "{case}: silent rejection");
            }
            if matches!(case, "queued" | "lost") {
                assert!(root.join("prior-job").is_file(), "{case}");
            }
            if matches!(case, "absent-release" | "broken-release") {
                assert!(root.join("observed-404").is_file());
            }
            if case == "truncated" {
                assert!(root.join("second-walk").is_file());
            }
            let fields = pin
                .map(|(source, flags)| format!("source={source}\n{flags}\n"))
                .unwrap_or_default();
            assert_eq!(
                fs::read_to_string(&output).unwrap(),
                format!("{prior}{fields}"),
                "{case}"
            );
            let file = temp.join("pin/source");
            match pin {
                None | Some(("", _)) => assert!(!file.try_exists().unwrap(), "{case}"),
                Some((source, _)) => assert_eq!(
                    fs::read_to_string(file).unwrap(),
                    format!("{source}\n"),
                    "{case}"
                ),
            }
            let downloaded = matches!(
                case,
                "failed-download" | "restored" | "published" | "superseded"
            );
            assert_eq!(root.join("download").exists(), downloaded, "{case}");
            if matches!(case, "short-output" | "short-source") {
                let mut retry = Command::new(cmd.get_program());
                retry
                    .args(cmd.get_args())
                    .current_dir(root)
                    .env_clear()
                    .envs(cmd.get_envs().map(|(k, v)| (k, v.unwrap())));
                let retried = operation_budget::output_until(&mut retry, until).unwrap();
                assert!(retried.status.success(), "{retried:?}");
                assert_eq!(
                    fs::read_to_string(temp.join("pin/source")).unwrap(),
                    format!("{tip}\n")
                );
                assert_eq!(
                    fs::read_to_string(&output).unwrap(),
                    format!("{prior}source={tip}\nupload=true\n")
                );
            }
            if case == "failed-download" {
                assert!(fs::read_dir(&temp).unwrap().next().is_none());
            }
        }
    }

    #[test]
    #[ignore = "requires the installed compiler and staged replay commands"]
    fn report_pin() {
        use serde_json::{Value, json};
        use std::time::{Duration, Instant};

        let reader = PathBuf::from(env::var_os("REPLAY_COMMANDS").unwrap())
            .canonicalize()
            .unwrap();
        let source = "a".repeat(40);
        let check = |case: &str,
                     phase: &str,
                     attempt: &str,
                     requested: &str,
                     selection: Option<(&str, Option<u64>)>,
                     extra: &[&str]| {
            let dir = Drivers::stage(
                &format!("report-pin-{case}"),
                &[("output", b"x=1\n"), ("reads", b"")],
            );
            let output = dir.0.join("output");
            let pin = dir.0.join("runner temp/pin/selection.json");
            let mut cmd = dir.pin_command();
            cmd.args(["pin-report-phase", phase])
                .env("GITHUB_RUN_ID", "97123")
                .env("GITHUB_RUN_ATTEMPT", attempt)
                .env("REPORT_BACKFILL_SOURCE", requested)
                .env("TRURETURING_REPORT_PHASE", &reader)
                .env("TRURETURING_REPORT_SESSION", &reader)
                .env(
                    "PIN_CASE",
                    if case == "backfill-staged" {
                        "report-staged"
                    } else if matches!(case, "pending" | "stale") {
                        "report-prefix"
                    } else {
                        "report-verified"
                    },
                );

            // Let the pin fit but reject its Actions fields. A retry must not
            // collide with debris from the failed publication.
            if case == "backfill" {
                let mut limited = Command::new(cmd.get_program());
                limited
                    .args(cmd.get_args())
                    .current_dir(&dir.0)
                    .env_clear()
                    .envs(cmd.get_envs().map(|(k, v)| (k, v.unwrap())))
                    .env("REPORT_PIN_CASE", "backfill-limited");
                let limit = json!({"source":source,"parent_run":null}).to_string().len() + 1;
                restrict_file_size(&mut limited, limit);
                let until = Instant::now() + Duration::from_secs(15);
                let out = operation_budget::output_until(&mut limited, until).unwrap();
                assert_eq!(out.status.code(), Some(1), "{out:?}");
                assert!(out.stdout.is_empty() && !out.stderr.is_empty());
                assert!(dir.0.join("compiler-index").is_file());
                assert!(pin.parent().unwrap().is_dir());
                assert!(!pin.try_exists().unwrap());
                assert_eq!(fs::read(&output).unwrap(), b"x=1\n");
                fs::remove_file(dir.0.join("compiler-index")).unwrap();
                fs::write(dir.0.join("reads"), "").unwrap();
            }
            let mut run = |scenario: &str, success: bool| {
                cmd.env("REPORT_PIN_CASE", scenario);
                let until = Instant::now() + Duration::from_secs(15);
                let out = operation_budget::output_until(&mut cmd, until).unwrap();
                if let Ok(error) = fs::read_to_string(dir.0.join("unexpected")) {
                    panic!("{scenario}: {error}");
                }
                assert_eq!(
                    out.status.code(),
                    Some(if success { 0 } else { 1 }),
                    "{scenario}: {out:?}"
                );
                assert!(out.stdout.is_empty(), "{scenario}: {out:?}");
                assert_eq!(out.stderr.is_empty(), success, "{scenario}: {out:?}");
                if !success {
                    assert_eq!(fs::read(&output).unwrap(), b"x=1\n", "{scenario}");
                    assert!(!pin.try_exists().unwrap(), "{scenario}: incomplete pin");
                }
            };
            if case == "restore" {
                // The failed download wrote plausible JSON. Retry in the same workspace.
                run("partial", false);
                assert!(dir.0.join("partial").is_file());
            }
            if case == "empty-pin" {
                run("array-pin", false);
                assert!(dir.0.join("array-pin").is_file());
            }
            run(case, selection.is_some());
            if matches!(case, "lost" | "retry") {
                assert!(dir.0.join("prior-job").is_file(), "{case}");
            }
            if matches!(case, "restore" | "backfill") {
                let reads = fs::read_to_string(dir.0.join("reads")).unwrap();
                assert!(reads.split_whitespace().any(|s| s == "index"), "{case}");
            }
            match case {
                "empty-current" | "empty-backlog" | "active" | "pending" | "stale"
                | "invalid-reply" | "retry" => {
                    assert!(dir.0.join("reader-done").is_file(), "{case}");
                }
                "backfill" | "backfill-staged" => assert!(dir.0.join("compiler-index").is_file()),
                "restore" => assert!(dir.0.join("restore").is_file()),
                _ => (),
            }
            let Some((selected, parent)) = selection else {
                return;
            };
            let fresh = !matches!(case, "restore" | "empty-pin");
            assert_eq!(pin.try_exists().unwrap(), fresh, "{case}");
            if fresh {
                let data: Value = serde_json::from_slice(&fs::read(&pin).unwrap()).unwrap();
                assert_eq!(data.get("source"), Some(&json!(selected)), "{case}");
                assert_eq!(data.get("parent_run"), Some(&json!(parent)), "{case}");
            }
            let mut expected = vec![
                "x=1".to_owned(),
                format!("source={selected}"),
                format!("upload={fresh}"),
            ];
            expected.extend(extra.iter().map(|s| s.to_string()));
            let fields = fs::read_to_string(&output).unwrap();
            let mut actual: Vec<_> = fields.lines().collect();
            expected.sort_unstable();
            actual.sort_unstable();
            assert_eq!(actual, expected, "{case}");
        };
        let empty = Some(("", None));
        let saved = Some((source.as_str(), None));
        check("empty-current", "current", "1", "", empty, &[]);
        check("empty-pin", "current", "2", "", empty, &[]);
        check("retry", "current", "2", "", empty, &[]);
        check("empty-backlog", "backlog", "1", "", empty, &[]);
        check("extra-reply", "backlog", "1", "", None, &[]);
        check("stale", "backlog", "1", "", None, &[]);
        check(
            "pending",
            "backlog",
            "1",
            "",
            Some((&source, Some(10))),
            &["parent_run=10"],
        );
        check("invalid-reply", "current", "1", "", None, &[]);
        check(
            "active",
            "current",
            "1",
            "",
            Some((&source, Some(10))),
            &["parent_run=10"],
        );
        check(
            "restore",
            "current",
            "2",
            "",
            saved,
            &["already_published=true"],
        );
        for case in ["lost", "expired", "duplicate"] {
            check(case, "current", "2", "", None, &[]);
        }
        check("wrong-phase", "current", "1", &source, None, &[]);
        for case in ["backfill-missing", "backfill-staged"] {
            check(case, "backlog", "1", &source, None, &[]);
        }
        check(
            "backfill",
            "backlog",
            "1",
            &source,
            saved,
            &["already_published=true", &format!("cache_source={source}")],
        );
    }

    #[test]
    #[ignore = "requires the installed compiler and staged replay commands"]
    fn report_publication() {
        use std::time::{Duration, Instant};

        let check = |command: &str, cases: &[(&str, bool, &str)]| {
            // Retry in the same workspace with the original Actions output intact.
            let dir = Drivers::stage(command, &[("output", b"x=1\n")]);
            let mut cmd = dir.pin_command();
            cmd.arg(command).arg("a".repeat(40));
            let reads = dir.0.join("reads");
            for &(case, success, expected) in cases {
                fs::write(&reads, "").unwrap();
                cmd.env("PIN_CASE", case);
                let until = Instant::now() + Duration::from_secs(15);
                let out = operation_budget::output_until(&mut cmd, until).unwrap();
                if let Ok(error) = fs::read_to_string(dir.0.join("unexpected")) {
                    panic!("{case}: {error}");
                }
                assert_eq!(
                    fs::read_to_string(&reads).unwrap().trim(),
                    expected,
                    "{case}: {out:?}"
                );
                assert_eq!(
                    out.status.code(),
                    Some(if success { 0 } else { 1 }),
                    "{case}: {out:?}"
                );
                assert!(out.stdout.is_empty(), "{case}: {out:?}");
                assert_eq!(out.stderr.is_empty(), success, "{case}: {out:?}");
                let output = if success && command == "require-compiler-release" {
                    "x=1\nready=true\n"
                } else {
                    "x=1\n"
                };
                assert_eq!(
                    fs::read_to_string(dir.0.join("output")).unwrap(),
                    output,
                    "{case}"
                );
                assert!(
                    fs::read_dir(dir.0.join("runner temp"))
                        .unwrap()
                        .next()
                        .is_none(),
                    "{case}"
                );
            }
        };
        // The readers still have space for their log. Only the Actions
        // output file has less room than the complete ready field.
        let prior = vec![b'x'; 65536 - 4];
        let dir = Drivers::stage("short-ready", &[("output", &prior), ("reads", b"")]);
        let output = dir.0.join("output");
        let mut cmd = dir.pin_command();
        cmd.arg("require-compiler-release")
            .arg("a".repeat(40))
            .env("PIN_CASE", "compiler-ready");
        let mut limited = Command::new(cmd.get_program());
        limited
            .current_dir(&dir.0)
            .args(cmd.get_args())
            .env_clear()
            .envs(cmd.get_envs().map(|(k, v)| (k, v.unwrap())));
        restrict_file_size(&mut limited, 65536);
        let until = Instant::now() + Duration::from_secs(15);
        let failed = operation_budget::output_until(&mut limited, until).unwrap();
        assert_eq!(failed.status.code(), Some(1), "{failed:?}");
        assert_eq!(fs::read(&output).unwrap(), prior);
        assert_eq!(
            fs::read_to_string(dir.0.join("reads")).unwrap().trim(),
            "branch compare history refs release marker index"
        );
        let restored = operation_budget::output_until(&mut cmd, until).unwrap();
        assert!(restored.status.success(), "{restored:?}");
        assert_eq!(
            fs::read(output).unwrap(),
            [prior.as_slice(), b"ready=true\n"].concat()
        );

        let history = "branch compare history";
        let refs = format!("{history} refs");
        let release = format!("{refs} release");
        let marker = format!("{release} marker");
        let index = format!("{marker} index");
        check(
            "require-compiler-release",
            &[
                ("compiler-off-chain", false, history),
                ("compiler-legacy", false, &index),
                ("compiler-ready", true, &index),
            ],
        );
        check(
            "confirm-report",
            &[
                ("report-unprotected", false, "branch"),
                ("report-prefix", false, &refs),
                ("report-staged", false, &release),
                ("report-foreign-compiler", false, &index),
                ("report-conflict", false, &marker),
                ("report-unconfirmed", false, &marker),
                ("report-receipt", true, &index),
                ("report-marker", true, &index),
                ("report-verified", true, &index),
            ],
        );
    }
}
