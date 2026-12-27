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

        let commands = env::var_os("REPLAY_COMMANDS").expect("set REPLAY_COMMANDS");
        let binary = publication();
        let [published, oldest, preferred, tip] = ["a", "b", "c", "d"].map(|s| s.repeat(40));
        let publish = "upload=true";
        let prior = "x=1\n";
        let done = "upload=false\nalready_published=true";
        let stale = "upload=false\nsuperseded=true";
        let queued = "upload=false\nsuperseded=true\nskipped_unpinned=true";
        for (case, attempt, workflow, pin) in [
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
            let bin = root.join("bin");
            let temp = root.join("runner temp");
            let output = root.join("output");
            fs::create_dir(&bin).unwrap();
            fs::create_dir(&temp).unwrap();
            for name in ["git", "gh"] {
                std::os::unix::fs::symlink(&commands, bin.join(name)).unwrap();
            }
            let mut cmd = Command::new(&binary);
            cmd.arg("pin-compiler")
                .current_dir(root)
                .env_clear()
                .env("PATH", bin)
                .env("RUNNER_TEMP", &temp)
                .env("GITHUB_OUTPUT", &output)
                .env("GITHUB_WORKSPACE", root)
                .env("GITHUB_REPOSITORY", "the-omega-institute/trureturing")
                .env("GITHUB_SERVER_URL", "https://github.com")
                .env("GITHUB_WORKFLOW_SHA", workflow)
                .env("GITHUB_RUN_ID", "97123")
                .env("GITHUB_RUN_ATTEMPT", attempt.to_string())
                .env("GH_TOKEN", "local-fixture")
                .env("COMPILER_RESUME_SOURCE", resume)
                .env(
                    "PIN_CASE",
                    if case == "short-output" { "tip" } else { case },
                );
            if case == "short-output" {
                use std::os::unix::process::CommandExt;
                // Fit the source line after the existing output. Even from offset
                // zero, the new fields must exceed the limit on an append handle.
                let source_len = format!("source={tip}\n").len();
                let cap = (prior.len() + source_len) as libc::rlim_t;
                assert!(prior.len() < "upload=true\n".len());
                let limit = libc::rlimit {
                    rlim_cur: cap,
                    rlim_max: cap,
                };
                // SAFETY: the child uses only signal and setrlimit before exec.
                unsafe {
                    cmd.pre_exec(move || {
                        if libc::signal(libc::SIGXFSZ, libc::SIG_IGN) == libc::SIG_ERR
                            || libc::setrlimit(libc::RLIMIT_FSIZE, &limit) != 0
                        {
                            return Err(std::io::Error::last_os_error());
                        }
                        Ok(())
                    });
                }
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
            if case == "short-output" {
                let mut retry = Command::new(&binary);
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
}
