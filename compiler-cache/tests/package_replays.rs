//! Drivers for the installed-package regressions. The Python files exercise
//! the shell, GitHub transport and Lake boundaries using the native package.
//! Verus records these external inputs. Cargo runs the regressions.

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

    #[test]
    #[ignore = "requires the assembled compiler package"]
    fn actions_shard_identity() {
        let fixture = shard_checkout("shard-identity");
        let root = &fixture.0;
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
                        assert!(stderr.trim_end().ends_with(diagnostic), "{context}");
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
        fs::write(root.join("empty.txt"), "").unwrap();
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
            Err((1, "invalid Lean module header for D5.Other: ['parse']")),
            &query,
        );
        fs::rename(&index, root.join("previous.json")).unwrap();
        compare(
            &["--target", "D5.Unknown"],
            Err((1, "Actions shard index missing")),
            "",
        );
        record["binding"]["execution"] = json!("unexpected");
        save(&record);
        let incompatible = Err((1, "incompatible Actions shard index binding"));
        compare(&[], incompatible.clone(), "");
        compare(&["--targets-file", "empty.txt"], incompatible.clone(), "");
        compare(&["--target", "D5.Unknown"], incompatible, "");
        compare(
            &["--targets-file", "missing.txt"],
            Err((1, "No such file or directory: 'missing.txt'")),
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
    #[ignore = "requires the installed publisher and Rust command mocks"]
    fn checkpoint() {
        for scenario in ["release-none", "release-partial"] {
            checkpoint_mode(scenario);
        }
    }

    fn checkpoint_mode(scenario: &str) {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let commands = PathBuf::from(env::var_os("REPLAY_COMMANDS").expect("set REPLAY_COMMANDS"));
        assert!(commands.is_absolute() && commands.is_file());
        let fixture = Drivers::stage("checkpoint", &[
            ("lean-toolchain", b"leanprover/lean4:v4.35.0"),
            ("lakefile.toml", b"name = 'fixture'"),
            ("Meta/FILEMAP.toml", br#"files = [{pattern = "Meta/ci-cache-paths.json"}]"#),
            ("Meta/ci-cache-paths.json", br#"{"schema_version":1,"layers":{"dependency":[".lake/packages"],"project":[".lake/build/lib"]}}"#),
            ("lake-manifest.json", br#"{"packages":[{"name":"mathlib","rev":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}]}"#),
            ("lean-report-inputs.json", br#"{"report_execution":{"environment":["LEAN_OPTS"]}}"#),
            ("D5/A.lean", b"def a := 1\n"),
        ]);
        let root = &fixture.0;
        let bin = root.join("bin");
        fs::create_dir(&bin).unwrap();
        for name in ["git", "lean"] {
            symlink(&commands, bin.join(name)).unwrap();
        }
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
        let commit = "c".repeat(40);
        let build = root.join(".lake/build");
        let module = build.join("lib/lean/D5/A.olean");
        fs::create_dir_all(module.parent().unwrap()).unwrap();
        let compiled = b"checkpoint module";
        fs::write(&module, compiled).unwrap();
        let extra = build.join("lib/fixture.bin");
        fs::write(&extra, b"progress").unwrap();
        fs::set_permissions(&extra, fs::Permissions::from_mode(0o640)).unwrap();

        let output = root.join("outputs");
        let repo = "the-omega-institute/trureturing";
        let branch = "refs/heads/integration-ci-checkpoint-tests";
        let command = |run: &str, attempt: &str, op: &str, directory: &str| {
            let mut cmd = Command::new(publication());
            cmd.current_dir(root)
                .env_clear()
                .env("PATH", &bin)
                .env("CHECKPOINT_COMMANDS", "1")
                .env("GITHUB_RUN_ID", run)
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
                .env("STRATALINT_SHARD_VERIFICATION", scenario)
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
        for (flag, diagnostic) in [
            ("CHECKPOINT_HEAD_FAILURE", "fixture HEAD failure"),
            ("CHECKPOINT_HEADER_FAILURE", "fixture header failure"),
        ] {
            let failed = command("17", "1", "checkpoint-pack", "first")
                .args(pack)
                .env(flag, "1")
                .output()
                .unwrap();
            assert_eq!(failed.status.code(), Some(1), "{failed:?}");
            assert!(failed.stdout.is_empty());
            assert!(
                String::from_utf8_lossy(&failed.stderr).contains(diagnostic),
                "{failed:?}"
            );
            assert!(!root.join("first/index.json").exists());
            assert!(!output.exists() || fs::read(&output).unwrap().is_empty());
        }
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
