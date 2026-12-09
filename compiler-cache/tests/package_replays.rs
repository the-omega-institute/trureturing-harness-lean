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

    #[test]
    #[ignore = "requires the assembled compiler package"]
    fn actions_shard_identity() {
        let fixture = Drivers::stage("shard-identity", &[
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
        let package = package();
        let executable = package.join("bin/trureturing-compiler-cache");
        let wire = package.join("lib/checkpoint/tools/scripts/worktree/lean_actions_shards.py");
        let compare = |state: &str, run: &str, attempt: &str, expected: i32| {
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
            compare(state, "17", "1", 0);
            compare(state, "invalid", "1", 1);
            compare(state, "17", "", 1);
        }
        compare("invalid", "17", "1", 2);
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
