#[cfg(verus_keep_ghost)]
use crate::policy::{select, Action, Observed};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
// These are the admission decisions used by the cold, warm and refusal controls below.
fn activation_expectations() {
    let cold = select(true, Observed::Absent, false);
    assert(cold is Add);
    let warm = select(true, Observed::Matching, true);
    assert(warm is Keep);
    let deleted = select(true, Observed::Absent, true);
    assert(deleted is Refuse);
    let modified = select(true, Observed::Occupied, true);
    assert(modified is Refuse);
}
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn packager() -> &'static str {
    include_str!("../package.py")
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    controls::run();
}

#[cfg(not(verus_keep_ghost))]
mod controls {
    use std::ffi::OsStr;
    use std::fs::{self, File};
    use std::io::{self, BufRead, BufReader, Write};
    use std::os::unix::fs::{symlink, MetadataExt, PermissionsExt};
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output, Stdio};
    use std::{env, process};

    const RUNTIME: &str = "trureturing-compiled-judge-runtime";
    const DRIVER: &str = "trureturing-compiled-judge";
    const MARKER: &str = "TRURETURING_COMPILED_JUDGE_RUNTIME";
    const CONFIG: &str = "TRURETURING_REG_CONFIG_DIR";
    const FILES: &str = include_str!("../runtime-files.txt");
    const ARCHIVE_INPUTS: &str = include_str!("../archive-inputs.txt");
    const FROZEN_INPUTS: &str = include_str!("../frozen-inputs.txt");
    const CACHE: &str = "build/tools-releases";
    const PROBE: &str = "tools/scripts/worktree/lean-cache-run.sh";
    const GIT_ADAPTER: &str = "tools/scripts/worktree/lean-git/git";
    const BUILD: &str = "tools/scripts/worktree/lean-cache-public-build.sh";
    const CACHE_INPUTS: &str = "tools/lean-inspector/cache_prepare_inputs.py";
    const CACHE_NATIVE: &str = "tools/lean-inspector/cache_prepare_native.py";
    const PLANNER: &str = "trureturing-lake-build-plan";
    const SPACES: [&str; 3] = [
        "tools/lean-inspector",
        "tools/lean-inspector-reg",
        "tools/lean-inspector-interface",
    ];

    struct Fixture {
        _temp: tempfile::TempDir,
        host: PathBuf,
        bin: PathBuf,
        package: PathBuf,
    }

    impl Fixture {
        fn new() -> Self {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path().canonicalize().unwrap();
            let host = root.join("host with spaces");
            let bin = root.join("path with spaces");
            let package = root.join("package");
            for directory in [
                host.join("Reg"),
                host.join("D5"),
                host.join("Meta"),
                host.join("custom mise/config"),
                package.join("managed"),
                bin.clone(),
            ] {
                fs::create_dir_all(directory).unwrap();
            }
            for path in [
                "Makefile",
                "lakefile.toml",
                "lake-manifest.json",
                "lean-toolchain",
            ] {
                fs::write(host.join(path), "live host").unwrap();
            }
            fs::write(host.join("Reg/lake-manifest.json"), "live Reg lock").unwrap();
            fs::write(host.join("D5/untracked.lean"), "live untracked input").unwrap();
            for pin in ["reg-workspace", "reg-interface"] {
                fs::write(host.join(format!("custom mise/config/{pin}.toml")), "pin").unwrap();
            }
            let measured = env::var_os("COMPILED_JUDGE_TEST_PAYLOAD").map(PathBuf::from);
            for name in [
                "StrataLint.Lean.dll",
                "StrataLint.Lean.deps.json",
                "StrataLint.Lean.runtimeconfig.json",
            ] {
                let name = Path::new("managed").join(name);
                if let Some(measured) = &measured {
                    fs::copy(measured.join(&name), package.join(name)).unwrap();
                } else {
                    fs::write(package.join(name), "managed").unwrap();
                }
            }
            for name in FILES
                .lines()
                .chain(FROZEN_INPUTS.lines())
                .chain(ARCHIVE_INPUTS.lines())
                .chain([CACHE_INPUTS, CACHE_NATIVE])
            {
                let path = package.join(name);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                if let Some(measured) = &measured {
                    fs::copy(measured.join(name), &path).unwrap();
                } else {
                    fs::write(&path, name).unwrap();
                }
            }
            for name in [
                "tools/scripts/worktree/lean_generation_facets.py",
                "tools/scripts/worktree/lean_artifact_inventory.py",
            ] {
                let relative = Path::new("workspace").join(name);
                let path = package.join(&relative);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                if let Some(measured) = &measured {
                    fs::copy(measured.join(relative), path).unwrap();
                } else {
                    fs::write(path, format!("shared {name}")).unwrap();
                }
            }
            let archive_binary = measured
                .as_ref()
                .map(|dir| dir.join(RUNTIME))
                .filter(|path| path.is_file());
            fs::copy(
                archive_binary.unwrap_or_else(|| {
                    PathBuf::from(env!("CARGO_BIN_EXE_trureturing-compiled-judge-runtime"))
                }),
                package.join(RUNTIME),
            )
            .unwrap();
            let archived_manifest = measured.as_ref().map(|dir| dir.join("runtime-files.txt"));
            let installed_manifest = package.join("runtime-files.txt");
            if let Some(archived_manifest) = archived_manifest.filter(|path| path.is_file()) {
                fs::copy(archived_manifest, installed_manifest).unwrap();
            } else {
                fs::write(installed_manifest, FILES).unwrap();
            }
            let test = env::current_exe().unwrap();
            for name in [
                "git",
                "mise",
                "trureturing-reg-workspace",
                DRIVER,
                PLANNER,
                "trureturing-frozen-refresh",
                "make",
                "trureturing-interface-inventory",
                "trureturing-reg-manifest",
            ] {
                symlink(&test, bin.join(name)).unwrap();
            }
            Self {
                _temp: temp,
                host,
                bin,
                package,
            }
        }

        fn runtime(&self) -> Command {
            let mut command = Command::new(self.package.join(RUNTIME));
            command
                .env_clear()
                .env("PATH", &self.bin)
                .env("FAKE_HOST", &self.host)
                .env("FAKE_BIN", &self.bin)
                .env("FAKE_PACKAGE", &self.package)
                .env(CONFIG, "custom mise/config")
                .env(MARKER, "inherited marker must be cleared")
                .env("STRATALINT_LEAN_PRODUCER_DLL", "old")
                .env("STRATALINT_NATIVE_DOTNET_CLI", "old")
                .current_dir(self.host.parent().unwrap())
                .arg("--host-root")
                .arg(self.host.file_name().unwrap());
            command
        }

        fn invoke(&self) -> Output {
            self.runtime().output().unwrap()
        }

        fn assert_run(output: Output, code: i32, diagnostic: &str) {
            let stderr = String::from_utf8_lossy(&output.stderr);
            let stdout = String::from_utf8_lossy(&output.stdout);
            assert_eq!(output.status.code(), Some(code), "{stdout}\n{stderr}");
            assert!(
                stderr.contains(diagnostic),
                "missing {diagnostic:?} in {stderr}"
            );
        }
    }

    fn host() -> PathBuf {
        env::var_os("FAKE_HOST").unwrap().into()
    }

    fn env_assert(name: &str, value: impl AsRef<OsStr>) {
        assert_eq!(env::var_os(name).as_deref(), Some(value.as_ref()), "{name}");
    }

    fn mock_mise(args: &[String]) {
        let host = host();
        let tool = args.last().unwrap();
        let config = match tool.as_str() {
            "http:trureturing-frozen-refresh" => host.join("Meta/frozen-refresh"),
            "http:trureturing-lake-build-plan"
                if !host.join("Meta/lake-build-plan/mise.toml").exists() =>
            {
                host.join("Meta/lean-build-workspace")
            }
            "http:trureturing-lake-build-plan" => host.join("Meta/lake-build-plan"),
            _ => host.join("custom mise/config"),
        };
        assert_eq!(&args[..2], ["-C", config.to_str().unwrap()]);
        env_assert("MISE_CEILING_PATHS", config.parent().unwrap());
        let (pin, executable) = match tool.as_str() {
            "http:trureturing-frozen-refresh" => ("mise.toml", Some("trureturing-frozen-refresh")),
            "http:trureturing-lake-build-plan" => ("mise.toml", Some(PLANNER)),
            "http:trureturing-reg-workspace" => {
                ("reg-workspace.toml", Some("trureturing-reg-workspace"))
            }
            "http:trureturing-interface-inventory" => ("reg-interface.toml", None),
            unexpected => panic!("unexpected tool {unexpected}"),
        };
        env_assert("MISE_OVERRIDE_CONFIG_FILENAMES", pin);
        match &args[2..] {
            [install, _] if install == "install" => {}
            [which, name, flag, _] if which == "which" && flag == "--tool" => {
                if let Some(executable) = executable {
                    assert_eq!(name, executable);
                } else {
                    assert!([
                        "trureturing-reg-manifest",
                        "trureturing-interface-inventory"
                    ]
                    .contains(&name.as_str()));
                }
                println!(
                    "{}",
                    PathBuf::from(env::var_os("FAKE_BIN").unwrap())
                        .join(name)
                        .display()
                );
            }
            args => panic!("unexpected mise arguments {args:?}"),
        }
    }

    fn mock_workspace(args: &[String]) {
        assert_eq!(&args[..2], ["prepare", host().to_str().unwrap()]);
        let staging = Path::new(&args[2]);
        assert!(staging.starts_with(host().join(CACHE)));
        for workspace in SPACES {
            let stage = staging.join(workspace.strip_prefix("tools/").unwrap());
            let packaged = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap()).join(workspace);
            assert_eq!(
                fs::read(stage.join("lake-manifest.json")).unwrap(),
                fs::read(packaged.join("lake-manifest.json")).unwrap(),
            );
            fs::create_dir(stage.join(".lake")).unwrap();
            fs::write(
                stage.join(".lake/package-overrides.json"),
                fs::read(host().join("Reg/lake-manifest.json")).unwrap(),
            )
            .unwrap();
            if env::var_os("PREPARE_FAIL").is_some() {
                process::exit(56);
            }
        }
    }

    fn mock_driver(args: &[String]) {
        let host = host();
        assert_eq!(args, ["--host-root", host.to_str().unwrap()]);
        let bin = PathBuf::from(env::var_os("FAKE_BIN").unwrap());
        let package = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap());
        let managed = package.join("managed/StrataLint.Lean.dll");
        env_assert("STRATALINT_LEAN_PRODUCER_DLL", &managed);
        env_assert("STRATALINT_NATIVE_DOTNET_CLI", &managed);
        env_assert(CONFIG, host.join("custom mise/config"));
        env_assert(
            "TRURETURING_INTERFACE_INVENTORY",
            env::var_os("EXPECT_INVENTORY")
                .unwrap_or_else(|| bin.join("trureturing-interface-inventory").into()),
        );
        env_assert(
            "TRURETURING_REG_MANIFEST",
            bin.join("trureturing-reg-manifest"),
        );
        assert_eq!(
            fs::read(host.join("D5/untracked.lean")).unwrap(),
            b"live untracked input"
        );
        assert_eq!(
            fs::read(host.join(PROBE)).unwrap(),
            fs::read(package.join(PROBE)).unwrap()
        );
        for workspace in SPACES {
            assert_eq!(
                fs::read(host.join(workspace).join(".lake/package-overrides.json")).unwrap(),
                fs::read(host.join("Reg/lake-manifest.json")).unwrap(),
            );
        }
        for args in [
            vec!["-C", host.to_str().unwrap(), "lean", "LEAN_TARGETS=example"],
            vec!["unrelated"],
        ] {
            assert!(Command::new("make").args(args).status().unwrap().success());
        }
        if env::var_os("HOLD").is_some() {
            println!("driver-ready");
            let mut release = String::new();
            io::stdin().read_line(&mut release).unwrap();
            assert_eq!(release, "release\n");
        }
        if env::var_os("TERMINATE").is_some() {
            unsafe { libc::raise(libc::SIGTERM) };
        }
        if let Ok(status) = env::var("DRIVER_STATUS") {
            eprintln!("driver diagnostic");
            process::exit(status.parse().unwrap());
        }
    }

    fn mock(name: &str) {
        let args: Vec<_> = env::args().skip(1).collect();
        if name != "make" {
            assert_eq!(env::var_os(MARKER), None, "{name}");
        }
        match name {
            "trureturing-reg-manifest" if env::var_os("FROZEN_CASE").is_some() => {
                let request: serde_json::Value = serde_json::from_reader(std::io::stdin()).unwrap();
                assert_eq!(request["reg_lakefile"], "fixture");
            }
            "trureturing-reg-workspace" if env::var_os("FROZEN_CASE").is_some() => {
                assert_eq!(args, ["check", host().to_str().unwrap()]);
                println!("{{}}");
            }
            "git" if env::var_os("FROZEN_CASE").is_some() => {
                assert_eq!(args, ["rev-parse", "--verify", "HEAD"]);
                println!("{}", fs::read_to_string(".git/HEAD").unwrap());
            }
            "fake lake" => {
                assert!(File::open(host().join(CACHE).join("install.lock"))
                    .unwrap()
                    .try_lock()
                    .is_err());
                let lock = fs::read_dir(host().join(".cache/stratalint-lean-cache-guards"))
                    .unwrap()
                    .next()
                    .unwrap()
                    .unwrap();
                assert!(File::open(lock.path()).unwrap().try_lock().is_err());
                env_assert("LAKE_NO_CACHE", "true");
                env_assert("CURL", "false");
                assert_eq!(args.len(), 7);
                assert_eq!(args[0], "-d");
                assert_eq!(
                    &args[2..5],
                    ["script", "run", "leanInspector/frozenDependencies"]
                );
                let view = Path::new(&args[1]);
                let reg = host().join("tools/lean-inspector-reg");
                assert_eq!(view.parent().unwrap(), reg.parent().unwrap());
                assert_ne!(view, reg);
                assert_eq!(
                    fs::read(view.join("lake-manifest.json")).unwrap(),
                    fs::read(reg.join("lake-manifest.json")).unwrap()
                );
                let config = view.join(".lake/config");
                assert!(config.join("0/lakefile.olean.lock").is_dir());
                assert_eq!(
                    fs::read(config.join("0/lakefile.olean")).unwrap(),
                    b"prebuilt"
                );
                assert!(config.join("1/Custom.olean.trace").is_dir());
                assert!(config.join("2/Extra.olean.lock").is_dir());
                assert_eq!(fs::read(&args[5]).unwrap(), b"request");
                fs::write(&args[6], b"measured").unwrap();
                process::exit(env::var("FROZEN_CASE").unwrap().parse().unwrap());
            }
            "dotnet" => mock_ensure(&args),
            "git" => {
                assert_eq!(&args[..2], ["-C", host().to_str().unwrap()]);
                match &args[2..] {
                    [rev, flag] if rev == "rev-parse" && flag == "--show-prefix" => println!(),
                    [files, full, cached, nul, separator, path]
                        if [files, full, cached, nul, separator, path]
                            == ["ls-files", "--full-name", "--cached", "-z", "--", "tools"] =>
                    {
                        if let Ok(indexed) = env::var("INDEXED") {
                            print!("{indexed}\0");
                        }
                    }
                    _ => panic!("unexpected git arguments {args:?}"),
                }
            }
            "mise" => mock_mise(&args),
            "trureturing-reg-workspace" => mock_workspace(&args),
            "trureturing-frozen-refresh" => {
                assert!(args.is_empty());
                assert_eq!(env::current_dir().unwrap(), host());
                env_assert("PATH", env::var_os("FAKE_BIN").unwrap());
                env_assert("STRATALINT_LEAN_PRODUCER_DLL", "old");
                env_assert("STRATALINT_NATIVE_DOTNET_CLI", "old");
                assert!(host().join(PROBE).is_file());
                let package = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap());
                for input in FROZEN_INPUTS.lines() {
                    assert_eq!(
                        fs::read(host().join(input)).unwrap(),
                        fs::read(package.join(input)).unwrap()
                    );
                }
                for workspace in SPACES {
                    assert!(host()
                        .join(workspace)
                        .join(".lake/package-overrides.json")
                        .is_file());
                }
                let writer = File::options()
                    .append(true)
                    .open(host().join(CACHE).join("install.lock"))
                    .unwrap();
                assert!(matches!(
                    writer.try_lock(),
                    Err(fs::TryLockError::WouldBlock)
                ));
                process::exit(17);
            }
            "python3" => {
                let [no_bytecode, script, action, options @ ..] = args.as_slice() else {
                    panic!("cache preparation argv")
                };
                let expected = if options.is_empty() {
                    "tools/lean-inspector/build_inputs.py"
                } else {
                    env_assert(
                        "STRATALINT_LEAN_REGENERATION_DRIVER",
                        PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap()).join(CACHE_NATIVE),
                    );
                    CACHE_INPUTS
                };
                assert_eq!(
                    (no_bytecode.as_str(), script.as_str(), action.as_str()),
                    ("-B", expected, "prepare-cache")
                );
                assert_eq!(env::current_dir().unwrap(), host());
                assert_eq!(
                    fs::read(host().join(script)).unwrap(),
                    fs::read(PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap()).join(script))
                        .unwrap()
                );
                let expected_dll = if options.is_empty() {
                    env_assert("FULL_BUILD", "0");
                    PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap())
                        .join("managed/StrataLint.Lean.dll")
                } else {
                    assert_eq!(options, ["--regenerate"]);
                    env_assert("FULL_BUILD", "1");
                    PathBuf::from("invalid-override")
                };
                env_assert("STRATALINT_LEAN_PRODUCER_DLL", expected_dll);
                env_assert("STRATALINT_LEAN_BUILD_WORK_FILE", "selected work.json");
                env_assert("GITHUB_RUN_ATTEMPT", "3");
                let writer = File::options()
                    .append(true)
                    .open(host().join(CACHE).join("install.lock"))
                    .unwrap();
                assert!(matches!(
                    writer.try_lock(),
                    Err(fs::TryLockError::WouldBlock)
                ));
                process::exit(41);
            }
            PLANNER => {
                assert_eq!(env::current_dir().unwrap(), host());
                let [root, separator, targets @ ..] = args.as_slice() else {
                    panic!("planner argv")
                };
                assert_eq!(Path::new(root), host());
                assert_eq!(separator, "--");
                if targets.is_empty() {
                    env_assert("FULL_BUILD", "1");
                } else {
                    assert_eq!(targets, ["Reg.Example", "argument with space"]);
                    env_assert("FULL_BUILD", "0");
                }
                let expected = env::var_os("EXPECTED_DLL").unwrap_or_else(|| {
                    PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap())
                        .join("managed/StrataLint.Lean.dll")
                        .into()
                });
                env_assert("STRATALINT_LEAN_PRODUCER_DLL", expected);
                let writer = File::options()
                    .append(true)
                    .open(host().join(CACHE).join("install.lock"))
                    .unwrap();
                assert!(matches!(
                    writer.try_lock(),
                    Err(fs::TryLockError::WouldBlock)
                ));
                match env::var("BUILD_PLAN").as_deref() {
                    Ok("two") => {
                        print!("build\0argument with space\0\0-d\0Reg\0build\0Reg.Example\0\0")
                    }
                    Ok("broken") => print!("build\0\0-d\0Reg\0"),
                    _ => process::exit(73),
                }
            }
            DRIVER => mock_driver(&args),
            "make" => {
                let reader = File::options()
                    .append(true)
                    .open(host().join(CACHE).join("install.lock"))
                    .unwrap();
                reader.try_lock_shared().unwrap();
                env_assert("PATH", env::var_os("FAKE_BIN").unwrap());
                assert_eq!(env::var_os("_TRURETURING_COMPILED_JUDGE_MAKE_ROOT"), None);
                assert_eq!(env::var_os("_TRURETURING_COMPILED_JUDGE_MAKE_PATH"), None);
                match args.as_slice() {
                    [flag, root, target, targets] => {
                        assert_eq!(
                            [flag, root, target, targets],
                            [
                                "-C",
                                host().to_str().unwrap(),
                                "lean",
                                "LEAN_TARGETS=example"
                            ]
                        );
                        env_assert(MARKER, "1");
                    }
                    [target] if target == "unrelated" => assert_eq!(env::var_os(MARKER), None),
                    _ => panic!("unexpected make arguments {args:?}"),
                }
            }
            _ => panic!("unexpected invocation {name}"),
        }
    }

    // Run the actual Python archive writer with ordinary fixture files. External
    // Git and dotnet are only used by the separately registered packaging workflow.
    fn packed_layout() {
        let temp = tempfile::tempdir().unwrap();
        let src = temp.path().join("package.py");
        fs::write(&src, super::packager()).unwrap();
        let payload = temp.path().join("payload");
        fs::create_dir_all(payload.join("managed")).unwrap();
        fs::write(payload.join(RUNTIME), b"native").unwrap();
        fs::set_permissions(payload.join(RUNTIME), fs::Permissions::from_mode(0o750)).unwrap();
        fs::write(payload.join("managed/logic.dll"), b"fixture").unwrap();
        let status = Command::new("python3")
            .args([
                "-I",
                "-B",
                "-c",
                r#"
from pathlib import Path
import runpy, sys, tarfile
root = Path(sys.argv[1])
write = runpy.run_path(str(root / 'package.py'))['package']
first, second = root / 'first.tgz', root / 'second.tgz'
for dest in (first, second):
    write(root / 'payload', dest)
assert first.read_bytes() == second.read_bytes()
with tarfile.open(first) as archive:
    assert archive.getnames() == ['managed/logic.dll', 'trureturing-compiled-judge-runtime']
    for entry, expected, mode in zip(archive, [b'fixture', b'native'], [0o644, 0o755]):
        assert entry.isfile() and entry.mode == mode
        assert entry.mtime == entry.uid == entry.gid == 0
        assert archive.extractfile(entry).read() == expected
"#,
            ])
            .arg(temp.path())
            .status()
            .unwrap();
        assert!(status.success());
    }

    fn private_interface_git() {
        let f = Fixture::new();
        let git = env::split_paths(&env::var_os("PATH").unwrap())
            .map(|dir| dir.join("git"))
            .find(|path| path.is_absolute() && path.is_file())
            .unwrap();
        let proxy = f.host.join("git");
        symlink(f.package.join(RUNTIME), &proxy).unwrap();
        let run = |program: &Path, args: &[&str]| {
            Command::new(program)
                .env("STRATALINT_LEAN_READER_GIT", &git)
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .env_remove("GIT_INDEX_FILE")
                .arg("-C")
                .arg(&f.host)
                .args(args)
                .output()
                .unwrap()
        };
        for args in [
            vec!["init", "-q"],
            vec!["add", "Makefile"],
            vec![
                "-c",
                "user.name=fixture",
                "-c",
                "user.email=test@example.invalid",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "-qm",
                "fixture",
            ],
        ] {
            Fixture::assert_run(run(&git, &args), 0, "");
        }
        let index = f.host.join(".git/index");
        let bytes = fs::read(&index).unwrap();
        let inode = fs::metadata(&index).unwrap().ino();
        let diff = ["diff", "--exit-code", "HEAD"];
        Fixture::assert_run(run(&proxy, &["rev-parse", "HEAD"]), 0, "");
        Fixture::assert_run(run(&proxy, &diff), 0, "");
        fs::write(f.host.join("Makefile"), "changed").unwrap();
        Fixture::assert_run(run(&proxy, &diff), 1, "");
        for args in [
            vec!["checkout", "HEAD", "--", "Makefile"],
            vec!["fetch"],
            vec!["diff", "--output=bad", "HEAD"],
            vec!["remote", "prune", "origin"],
        ] {
            Fixture::assert_run(run(&proxy, &args), 2, "requires read-only Git");
        }
        assert_eq!(fs::read(f.host.join("Makefile")).unwrap(), b"changed");
        assert_eq!(fs::read(&index).unwrap(), bytes);
        assert_eq!(fs::metadata(index).unwrap().ino(), inode);
    }

    fn private_interface_lake() {
        let f = Fixture::new();
        let reg = f.host.join("Reg");
        let manifest = r#"{"packagesDir":"../deps","packages":[]}"#;
        fs::write(reg.join("lake-manifest.json"), manifest).unwrap();
        fs::write(reg.join("lakefile.toml"), "fixture").unwrap();
        fs::create_dir(reg.join(".lake")).unwrap();
        fs::create_dir_all(f.host.join("deps/interface")).unwrap();
        fs::write(reg.join(".lake/package-overrides.json"), "override").unwrap();
        let proxy = f.host.join("lake");
        symlink(f.package.join(RUNTIME), &proxy).unwrap();
        let actual = f.host.join("test lake");
        fs::write(
            &actual,
            r#"#!/bin/sh
set -eu
test "$1" = -d
test "$2" != "$PWD"
test "$6" = "Module Name"
test "$2/lakefile.toml" -ef "$PWD/lakefile.toml"
test "$2/.lake/package-overrides.json" -ef "$PWD/.lake/package-overrides.json"
test "$2/.lake/packages/interface" -ef "$PWD/../deps/interface"
grep -q '"packagesDir":".lake/packages"' "$2/lake-manifest.json"
printf temporary > "$2/.lake/trace"
printf '%s' "$2"
exit 42
"#,
        )
        .unwrap();
        fs::set_permissions(&actual, fs::Permissions::from_mode(0o755)).unwrap();
        let invoke = |target: &str| {
            Command::new(&proxy)
                .current_dir(&reg)
                .env("STRATALINT_LEAN_INVENTORY_LAKE", &actual)
                .args(["script", "run", target, "Module Name"])
                .output()
                .unwrap()
        };
        let result = invoke("leanInspectorInterface/interfacePaths");
        assert_eq!(result.status.code(), Some(42), "{result:?}");
        let view = PathBuf::from(String::from_utf8(result.stdout).unwrap());
        assert_eq!(view.parent(), Some(f.host.as_path()));
        assert!(!view.exists());
        assert!(!reg.join(".lake/trace").exists());
        assert_eq!(
            fs::read_to_string(reg.join("lake-manifest.json")).unwrap(),
            manifest
        );
        Fixture::assert_run(
            invoke("other"),
            1,
            "expected the interface inventory Lake script",
        );
    }

    fn cold_warm_clean() {
        let f = Fixture::new();
        fs::create_dir_all(f.host.join("tools/local")).unwrap();
        fs::write(f.host.join("tools/local/notes"), "unrelated").unwrap();
        symlink("notes", f.host.join("tools/local/reference")).unwrap();
        let exact = f.host.join(PROBE);
        fs::create_dir_all(exact.parent().unwrap()).unwrap();
        fs::copy(f.package.join(PROBE), &exact).unwrap();
        let inode = fs::metadata(&exact).unwrap().ino();
        for _ in 0..2 {
            Fixture::assert_run(
                f.runtime()
                    .env("INDEXED", PROBE)
                    .env("EXPECT_INVENTORY", "/caller inventory")
                    .env("TRURETURING_INTERFACE_INVENTORY", "/caller inventory")
                    .output()
                    .unwrap(),
                0,
                "",
            );
            assert_eq!(fs::metadata(&exact).unwrap().ino(), inode);
            assert_eq!(
                fs::read(f.host.join("tools/local/reference")).unwrap(),
                b"unrelated"
            );
        }
        fs::remove_file(&exact).unwrap();
        Fixture::assert_run(f.invoke(), 0, "");
        assert!(exact.exists());
        assert_eq!(fs::read_dir(f.host.join(CACHE)).unwrap().count(), 1);
    }

    fn refusals_and_recovery() {
        let f = Fixture::new();
        let pin = f.host.join("Meta/tools-release.json");
        symlink("missing", &pin).unwrap();
        Fixture::assert_run(f.invoke(), 1, "Meta/tools-release.json is present");
        fs::remove_file(pin).unwrap();

        let manifest = f.host.join("lake-manifest.json");
        fs::remove_file(&manifest).unwrap();
        Fixture::assert_run(f.invoke(), 1, "lake-manifest.json");
        fs::write(&manifest, "restored").unwrap();

        let cache = f.host.join(CACHE);
        fs::create_dir_all(&cache).unwrap();
        let lock = cache.join("install.lock");
        symlink(&manifest, &lock).unwrap();
        Fixture::assert_run(f.invoke(), 1, "install.lock");
        assert_eq!(fs::read(&manifest).unwrap(), b"restored");
        fs::remove_file(&lock).unwrap();

        Fixture::assert_run(
            f.runtime().env("PREPARE_FAIL", "1").output().unwrap(),
            1,
            "prepare Reg workspace: exit status: 56",
        );
        Fixture::assert_run(
            f.runtime().env("INDEXED", PROBE).output().unwrap(),
            1,
            "restore the indexed host path",
        );
        assert!(!f.host.join("tools").exists());

        let owned = f.host.join(PROBE);
        fs::create_dir_all(owned.parent().unwrap()).unwrap();
        fs::write(&owned, "user change").unwrap();
        Fixture::assert_run(f.invoke(), 1, "runtime file collision");
        assert_eq!(fs::read(&owned).unwrap(), b"user change");
        fs::remove_file(&owned).unwrap();
        symlink(f.package.join(PROBE), &owned).unwrap();
        Fixture::assert_run(f.invoke(), 1, "runtime file collision");
        fs::remove_file(&owned).unwrap();
        fs::copy(f.package.join(PROBE), &owned).unwrap();
        let mode = fs::metadata(&owned).unwrap().permissions().mode();
        fs::set_permissions(&owned, fs::Permissions::from_mode(mode ^ 0o100)).unwrap();
        Fixture::assert_run(f.invoke(), 1, "runtime file collision");
        assert_eq!(
            fs::metadata(&owned).unwrap().permissions().mode(),
            mode ^ 0o100
        );
        fs::remove_file(&owned).unwrap();

        Fixture::assert_run(f.invoke(), 0, "");
        fs::write(
            f.host.join("Reg/lake-manifest.json"),
            "changed live Reg lock",
        )
        .unwrap();
        Fixture::assert_run(f.invoke(), 1, "runtime file collision");
        for workspace in SPACES {
            fs::remove_file(f.host.join(workspace).join(".lake/package-overrides.json")).unwrap();
        }
        Fixture::assert_run(f.invoke(), 0, "");
    }

    fn frozen_entry() {
        let f = Fixture::new();
        let profile = f.host.join("Meta/frozen-refresh");
        let call = || f.runtime().arg("frozen-refresh").output().unwrap();
        Fixture::assert_run(f.runtime().arg("other").output().unwrap(), 2, "--host-root");
        Fixture::assert_run(
            f.runtime()
                .args(["frozen-refresh", "extra"])
                .output()
                .unwrap(),
            2,
            "--host-root",
        );
        Fixture::assert_run(call(), 1, "mise.toml");
        fs::create_dir(&profile).unwrap();
        fs::write(profile.join("mise.toml"), "frozen pin").unwrap();
        Fixture::assert_run(f.invoke(), 0, "");
        assert!(FROZEN_INPUTS
            .lines()
            .all(|input| !f.host.join(input).exists()));

        let project = "tools/StrataLint.Engine/StrataLint.Engine.csproj";
        let project_path = f.host.join(project);
        fs::create_dir_all(project_path.parent().unwrap()).unwrap();
        fs::write(&project_path, "unrelated project edit").unwrap();
        Fixture::assert_run(call(), 1, "runtime file collision");
        assert_eq!(fs::read(&project_path).unwrap(), b"unrelated project edit");
        assert!(!f
            .host
            .join("tools/StrataLint.Engine/packages.lock.json")
            .exists());

        fs::copy(f.package.join(project), &project_path).unwrap();
        let inode = fs::metadata(&project_path).unwrap().ino();
        for _ in 0..2 {
            Fixture::assert_run(call(), 17, "");
            assert_eq!(fs::metadata(&project_path).unwrap().ino(), inode);
        }
        Fixture::assert_run(f.invoke(), 0, "");
        let path = f.host.join(PROBE);
        fs::write(&path, "edited launcher").unwrap();
        Fixture::assert_run(call(), 1, "runtime file collision");
        assert_eq!(fs::read(path).unwrap(), b"edited launcher");
    }

    fn cache_ensure_entries() {
        let f = Fixture::new();
        for entry in ["ensure-cache", "fetch-mathlib"] {
            Fixture::assert_run(
                f.runtime().args([entry, "extra"]).output().unwrap(),
                2,
                "--host-root",
            );
        }
        let ensure = || {
            let mut cmd = f.runtime();
            cmd.arg("ensure-cache")
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                .env("FULL_BUILD", "1")
                .env("TRURETURING_MAINTENANCE_RUN_ID", "parent");
            cmd
        };
        symlink(env::current_exe().unwrap(), f.bin.join("dotnet")).unwrap();
        Fixture::assert_run(
            ensure().env("FULL_BUILD", "0").output().unwrap(),
            2,
            "requires explicit FULL_BUILD=1",
        );
        Fixture::assert_run(
            ensure()
                .env("LEAN_CACHE_RESTORE_DEPENDENCIES", "bad")
                .output()
                .unwrap(),
            2,
            "must be 0 or 1",
        );
        Fixture::assert_run(
            ensure()
                .env("STRATALINT_LEAN_PRODUCER_DLL", "relative")
                .output()
                .unwrap(),
            2,
            "must be an existing absolute path",
        );
        let tools = f.host.join("tools");
        assert!(!tools.exists());
        Fixture::assert_run(ensure().output().unwrap(), 71, "");
        assert!(!tools.join("scripts/worktree/lean-cache-ensure.sh").exists());

        let f = Fixture::new();
        fs::write(
            f.package.join(PROBE),
            "set -eu\n[[ $# == 4 && $1 == lake && $2 == exe && $3 == cache && $4 == get ]] || exit 26\n[[ $PWD == \"$FAKE_HOST\" && $STRATALINT_LEAN_PRODUCER_DLL == \"$FAKE_PACKAGE/managed/StrataLint.Lean.dll\" ]] || exit 24\nexit 71\n",
        ).unwrap();
        Fixture::assert_run(
            f.runtime()
                .arg("fetch-mathlib")
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                .output()
                .unwrap(),
            71,
            "",
        );
    }

    fn installed_cache_ensure() {
        let f = Fixture::new();
        symlink(env::current_exe().unwrap(), f.bin.join("dotnet")).unwrap();
        let pin = f.host.join("Meta/tools-release.json");
        let digest = "b".repeat(64);
        fs::write(&pin, format!(r#"{{"sha256":"{digest}"}}"#)).unwrap();
        let ensure = || {
            let mut cmd = f.runtime();
            cmd.arg("ensure-cache")
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                .env("FULL_BUILD", "1")
                .env("TRURETURING_MAINTENANCE_RUN_ID", "parent");
            cmd
        };
        Fixture::assert_run(
            ensure().output().unwrap(),
            1,
            "missing installed Tools archive stamp",
        );
        let tools = f.host.join("tools");
        assert!(!tools.exists());
        fs::create_dir(&tools).unwrap();
        let stamp = tools.join(".release-sha256");
        fs::write(&stamp, "wrong").unwrap();
        Fixture::assert_run(
            ensure().output().unwrap(),
            1,
            "does not match Meta/tools-release.json",
        );
        fs::write(&stamp, &digest).unwrap();
        let lock = File::options()
            .append(true)
            .open(f.host.join(CACHE).join("install.lock"))
            .unwrap();
        lock.lock().unwrap();
        Fixture::assert_run(
            ensure().output().unwrap(),
            1,
            "tools installation guard is busy",
        );
        lock.unlock().unwrap();
        Fixture::assert_run(ensure().output().unwrap(), 71, "");
        let alternate = f.host.join("custom reader.dll");
        fs::write(&alternate, "override").unwrap();
        Fixture::assert_run(
            ensure()
                .env("STRATALINT_LEAN_PRODUCER_DLL", &alternate)
                .env("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY", "read only donor")
                .env("LEAN_CACHE_RESTORE_DEPENDENCIES", "1")
                .output()
                .unwrap(),
            71,
            "",
        );
        assert_eq!(fs::read_dir(&tools).unwrap().count(), 1);
        assert_eq!(fs::read_to_string(stamp).unwrap(), digest);
    }

    fn mock_ensure(args: &[String]) {
        let root = host();
        let package = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap());
        assert_eq!(env::current_dir().unwrap(), root);
        env_assert("FULL_BUILD", "1");
        env_assert("TRURETURING_MAINTENANCE_SCRIPT", "lean-cache-ensure");
        env_assert("TRURETURING_MAINTENANCE_REPOSITORY", &root);
        env_assert("TRURETURING_MAINTENANCE_PARENT_RUN_ID", "parent");
        assert!(env::var_os("TRURETURING_MAINTENANCE_RUN_ID").is_none());
        if root.join("Meta/tools-release.json").exists() {
            for key in [
                "TRURETURING_CACHE_RUNTIME_HOST",
                "TRURETURING_CACHE_RUNTIME_PACKAGE",
                "TRURETURING_CACHE_RUNTIME_FILES",
            ] {
                assert!(env::var_os(key).is_none());
            }
        } else {
            env_assert("TRURETURING_CACHE_RUNTIME_HOST", &root);
            env_assert("TRURETURING_CACHE_RUNTIME_PACKAGE", &package);
            env_assert("TRURETURING_CACHE_RUNTIME_FILES", FILES);
            for path in [
                "tools/scripts/maintenance_log.py",
                "tools/scripts/worktree/lean-cache-publish.sh",
                "tools/scripts/worktree/lean_module_cache.py",
            ] {
                assert!(root.join(path).is_file());
            }
        }
        let lock = File::options()
            .append(true)
            .open(root.join(CACHE).join("install.lock"))
            .unwrap();
        assert!(matches!(lock.try_lock(), Err(fs::TryLockError::WouldBlock)));
        env_assert("STRATALINT_LEAN_PRODUCER_DLL", &args[0]);
        if env::var_os("LEAN_CACHE_RESTORE_DEPENDENCIES").is_some() {
            assert_eq!(Path::new(&args[0]), root.join("custom reader.dll"));
            assert_eq!(
                args[1..],
                [
                    "ensure-cache",
                    "--donor-repository",
                    "read only donor",
                    "--restore-dependencies"
                ]
            );
        } else {
            assert_eq!(
                Path::new(&args[0]),
                package.join("managed/StrataLint.Lean.dll")
            );
            assert_eq!(args[1..], ["ensure-cache"]);
        }
        process::exit(71);
    }

    fn cache_root_entries() {
        let f = Fixture::new();
        for roots in [
            vec![],
            vec![""],
            vec!["--help"],
            vec!["--repo=foo/bar"],
            vec!["Mathlib.*"],
            vec!["Mathlib/Init.lean"],
            vec!["Mathlib."],
            vec!["Mathlib.Init", "Mathlib. Data"],
            vec!["Mathlib.Init", "--unsafe"],
            vec!["extra"],
        ] {
            Fixture::assert_run(
                f.runtime()
                    .arg("fetch-mathlib-roots")
                    .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                    .args(roots)
                    .output()
                    .unwrap(),
                2,
                "",
            );
        }
        assert!(!f.host.join("tools").exists());
        fs::write(f.package.join(PROBE), r#"set -eu
[[ $PWD == "$FAKE_HOST" && $STRATALINT_LEAN_PRODUCER_DLL == "$FAKE_PACKAGE/managed/StrataLint.Lean.dll" ]] || exit 24
[[ $1 == lake && $2 == exe && $3 == cache && $4 == get ]] || exit 25
shift 4
if [[ $# == 1 && $1 == Mathlib ]]; then exit 71; fi
if [[ $# == 2 && $1 == Mathlib.Tactic && $2 == Mathlib.Analysis.Fourier.Inversion ]]; then exit 72; fi
if [[ $# == 1 && $1 == Mathlib.NoSuchModule ]]; then exit 1; fi
exit 26
"#).unwrap();
        for (roots, code) in [
            (vec!["Mathlib"], 71),
            (
                vec!["Mathlib.Tactic", "Mathlib.Analysis.Fourier.Inversion"],
                72,
            ),
            (vec!["Mathlib.NoSuchModule"], 1),
        ] {
            Fixture::assert_run(
                f.runtime()
                    .arg("fetch-mathlib-roots")
                    .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                    .args(roots)
                    .output()
                    .unwrap(),
                code,
                "",
            );
        }
    }

    fn cache_roots_with_issuer() {
        let f = Fixture::new();
        let pin = f.host.join("Meta/tools-release.json");
        let digest = "a".repeat(64);
        fs::write(&pin, format!(r#"{{"sha256":"{digest}"}}"#)).unwrap();
        let fetch = || {
            f.runtime()
                .env("FULL_BUILD", "1")
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                .args(["fetch-mathlib-roots", "Mathlib.Init"])
                .output()
                .unwrap()
        };
        for other in [
            vec![],
            vec!["fetch-mathlib"],
            vec!["prepare-cache"],
            vec!["frozen-refresh"],
        ] {
            Fixture::assert_run(
                f.runtime().args(other).output().unwrap(),
                1,
                "Meta/tools-release.json is present",
            );
        }

        let tools = f.host.join("tools");
        fs::create_dir(&tools).unwrap();
        let extra = tools.join("unrelated");
        fs::write(&extra, "keep").unwrap();
        let lock_path = f.host.join(CACHE).join("install.lock");
        fs::create_dir_all(lock_path.parent().unwrap()).unwrap();
        let lock = File::options()
            .create_new(true)
            .append(true)
            .open(lock_path)
            .unwrap();
        let installed = f.host.join(PROBE);
        let shipped = f.package.join(PROBE);
        fs::remove_file(&shipped).unwrap();
        Fixture::assert_run(fetch(), 1, PROBE);
        let launcher = r#"set -eu
[[ $PWD == "$FAKE_HOST" && $FULL_BUILD == 0 ]] || exit 24
[[ $# == 5 && $1 == lake && $2 == exe && $3 == cache && $4 == get && $5 == Mathlib.Init ]] || exit 25
exit 71
"#;
        fs::write(&shipped, launcher).unwrap();
        lock.lock_shared().unwrap();
        Fixture::assert_run(
            fetch(),
            1,
            "tools installation guard is busy or unavailable",
        );
        assert!(!installed.exists());
        lock.unlock().unwrap();
        Fixture::assert_run(fetch(), 71, "");
        lock.lock_shared().unwrap();
        Fixture::assert_run(fetch(), 71, "");
        lock.unlock().unwrap();

        let stamp = tools.join(".release-sha256");
        fs::write(&stamp, "wrong").unwrap();
        Fixture::assert_run(fetch(), 1, "does not match Meta/tools-release.json");
        fs::write(&stamp, format!("{digest}\n")).unwrap();
        fs::write(&installed, "exit 99\n").unwrap();
        let adapter = f.package.join(GIT_ADAPTER);
        fs::remove_file(&adapter).unwrap();
        Fixture::assert_run(fetch(), 1, GIT_ADAPTER);
        fs::write(&adapter, "pinned adapter").unwrap();
        Fixture::assert_run(fetch(), 1, "reader Git adapter is not executable");
        fs::set_permissions(&adapter, fs::Permissions::from_mode(0o755)).unwrap();
        let dll = f.package.join("managed/StrataLint.Lean.dll");
        let saved = fs::read(&dll).unwrap();
        fs::remove_file(&dll).unwrap();
        Fixture::assert_run(fetch(), 1, "StrataLint.Lean.dll");
        fs::write(&dll, saved).unwrap();
        let dotnet = f.bin.join("dotnet");
        fs::write(&dotnet, r#"#!/bin/bash
set -eu
[[ $PWD == "$FAKE_HOST" && $FULL_BUILD == 0 ]] || exit 24
[[ $1 == "$STRATALINT_LEAN_PRODUCER_DLL" && $1 == "$FAKE_PACKAGE/managed/StrataLint.Lean.dll" ]] || exit 25
[[ $2 == with-cache-reader && $3 == -- && $4 == lake && $5 == exe && $6 == cache && $7 == get && $8 == Mathlib.Init && $# == 8 ]] || exit 26
[[ $STRATALINT_LEAN_READER_GIT == "$FAKE_BIN/git" && $PATH == "$FAKE_PACKAGE/tools/scripts/worktree/lean-git:$FAKE_BIN" ]] || exit 27
[[ $GIT_CONFIG_COUNT == 1 && $GIT_CONFIG_KEY_0 == diff.autoRefreshIndex && $GIT_CONFIG_VALUE_0 == false ]] || exit 28
exit 72
"#).unwrap();
        fs::set_permissions(dotnet, fs::Permissions::from_mode(0o755)).unwrap();
        lock.lock().unwrap();
        Fixture::assert_run(
            fetch(),
            1,
            "tools installation guard is busy or unavailable",
        );
        lock.unlock().unwrap();
        lock.lock_shared().unwrap();
        Fixture::assert_run(fetch(), 72, "");
        lock.unlock().unwrap();
        assert_eq!(fs::read_to_string(&extra).unwrap(), "keep");
        assert_eq!(fs::read_to_string(&installed).unwrap(), "exit 99\n");
    }

    fn cache_preparation_entry() {
        let f = Fixture::new();
        symlink(env::current_exe().unwrap(), f.bin.join("python3")).unwrap();
        for args in [vec!["--wrong"], vec!["--regenerate", "extra"]] {
            Fixture::assert_run(
                f.runtime()
                    .arg("prepare-cache")
                    .args(args)
                    .output()
                    .unwrap(),
                2,
                "--host-root",
            );
        }
        assert!(!f.host.join("tools").exists());
        for regenerate in [false, true] {
            let mut cmd = f.runtime();
            cmd.arg("prepare-cache")
                .env("GITHUB_RUN_ATTEMPT", "3")
                .env("STRATALINT_LEAN_BUILD_WORK_FILE", "selected work.json");
            if regenerate {
                cmd.arg("--regenerate")
                    .env("FULL_BUILD", "1")
                    .env("STRATALINT_LEAN_PRODUCER_DLL", "invalid-override");
            } else {
                cmd.env("FULL_BUILD", "0")
                    .env_remove("STRATALINT_LEAN_PRODUCER_DLL");
            }
            Fixture::assert_run(cmd.output().unwrap(), 41, "");
            assert!(!f.host.join(BUILD).exists());
            for input in FROZEN_INPUTS.lines() {
                assert_eq!(
                    fs::read(f.host.join(input)).unwrap(),
                    fs::read(f.package.join(input)).unwrap()
                );
            }
        }
        let material = f.host.join(FROZEN_INPUTS.lines().next().unwrap());
        fs::write(&material, "edited input").unwrap();
        Fixture::assert_run(
            f.runtime().arg("prepare-cache").output().unwrap(),
            1,
            "runtime file collision",
        );
        assert_eq!(fs::read(&material).unwrap(), b"edited input");
    }

    fn frozen_dependency_reader() {
        let f = Fixture::new();
        fs::set_permissions(
            f.package.join(GIT_ADAPTER),
            fs::Permissions::from_mode(0o755),
        )
        .unwrap();
        for name in ["fake lake"] {
            symlink(env::current_exe().unwrap(), f.bin.join(name)).unwrap();
        }
        let reg = f.host.join("tools/lean-inspector-reg");
        let config = reg.join(".lake/config/0");
        fs::create_dir_all(&config).unwrap();
        fs::write(config.join("lakefile.olean"), "prebuilt").unwrap();
        fs::write(reg.join("lakefile.toml"), "fixture").unwrap();
        fs::write(f.host.join("Reg/lakefile.toml"), "fixture").unwrap();
        let package = serde_json::json!({"type":"git","name":"mathlib","url":"local","configFile":"Custom.lean",
            "inputRev":null,"subDir":null,"manifestFile":"lake-manifest.json","rev":"a".repeat(40),"inherited":true});
        let checkout = f.host.join(".lake/packages/mathlib/.git");
        fs::create_dir_all(&checkout).unwrap();
        let head = checkout.join("HEAD");
        fs::write(&head, "a".repeat(40)).unwrap();
        fs::write(
            f.host.join("lake-manifest.json"),
            serde_json::json!({"packages":[package]}).to_string(),
        )
        .unwrap();
        let mut entries = vec![package];
        for (name, dir, config, inherited) in [
            ("reg", "../../Reg", "lakefile.toml", false),
            ("leanInspector", "../lean-inspector", "lakefile.lean", false),
            ("trureturing", "../..", "lakefile.toml", true),
            (
                "leanInspectorInterface",
                "../lean-inspector-interface",
                "lakefile.toml",
                true,
            ),
        ] {
            entries.push(
                serde_json::json!({"type":"path","name":name,"dir":dir,"configFile":config,
                "manifestFile":"lake-manifest.json","inherited":inherited}),
            );
        }
        fs::write(
            reg.join("lake-manifest.json"),
            serde_json::json!({"packagesDir":"../../.lake/packages","packages":entries})
                .to_string(),
        )
        .unwrap();
        fs::write(
            reg.join(".lake/package-overrides.json"),
            r#"{"packages":[{"type":"path","dir":"../Example","configFile":"Extra"}]}"#,
        )
        .unwrap();
        let input = f.host.join("module names.json");
        let output = f.host.join("measured response.json");
        fs::write(&input, "request").unwrap();
        let read = |status: &str| {
            f.runtime()
                .arg("read-frozen-dependencies")
                .arg(&input)
                .arg(&output)
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                .env("LAKE_BIN", "fake lake")
                .env("FROZEN_CASE", status)
                .env("HOME", &f.host)
                .env("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY", "unused")
                .output()
                .unwrap()
        };
        Fixture::assert_run(
            f.runtime()
                .arg("read-frozen-dependencies")
                .arg(&input)
                .output()
                .unwrap(),
            2,
            "--host-root",
        );
        Fixture::assert_run(read("37"), 37, "");
        assert!(!output.exists());
        fs::write(&head, "b".repeat(40)).unwrap();
        Fixture::assert_run(read("0"), 1, "not checked out");
        fs::write(&head, "a".repeat(40)).unwrap();
        let locked = fs::read_dir(f.host.join(".cache/stratalint-lean-cache-guards"))
            .unwrap()
            .next()
            .unwrap()
            .unwrap();
        let cache = File::open(locked.path()).unwrap();
        cache.lock_shared().unwrap();
        Fixture::assert_run(read("0"), 1, "cache writer guard is busy");
        cache.unlock().unwrap();
        assert!(!output.exists());
        let writer = File::open(f.host.join(CACHE).join("install.lock")).unwrap();
        writer.lock().unwrap();
        Fixture::assert_run(read("0"), 1, "guard is busy");
        writer.unlock().unwrap();
        Fixture::assert_run(read("0"), 0, "");
        assert_eq!(fs::read(&output).unwrap(), b"measured");
        Fixture::assert_run(read("0"), 1, "already exists");
        assert_eq!(fs::read(&output).unwrap(), b"measured");
        assert_eq!(fs::read_dir(reg.parent().unwrap()).unwrap().count(), 1);
        assert_eq!(fs::read_dir(&config).unwrap().count(), 1);
        fs::remove_file(&output).unwrap();
        let lock = reg.join("lake-manifest.json");
        let good: serde_json::Value = serde_json::from_slice(&fs::read(&lock).unwrap()).unwrap();
        for (index, key) in [
            (0, "inherited"),
            (0, "rev"),
            (1, "dir"),
            (1, "manifestFile"),
        ] {
            let mut wrong = good.clone();
            wrong["packages"][index][key] = serde_json::json!(if key == "rev" {
                "bad revision"
            } else {
                "other"
            });
            fs::write(&lock, wrong.to_string()).unwrap();
            Fixture::assert_run(read("0"), 1, "inspector package agreement failed");
            assert!(!output.exists());
        }
        fs::write(reg.join("lake-manifest.json"), "{}").unwrap();
        Fixture::assert_run(read("0"), 1, "missing package list");
        assert!(!output.exists());
        assert_eq!(fs::read_dir(reg.parent().unwrap()).unwrap().count(), 1);
        fs::remove_file(reg.join("lake-manifest.json")).unwrap();
        Fixture::assert_run(read("0"), 1, "lake-manifest.json");
        assert!(!output.exists());
    }

    fn dependency_reader_entry() {
        let f = Fixture::new();
        fs::set_permissions(
            f.package.join(GIT_ADAPTER),
            fs::Permissions::from_mode(0o755),
        )
        .unwrap();
        let dotnet = f.bin.join("dotnet");
        fs::write(
            &dotnet,
            r#"#!/bin/bash
[[ $PWD == "$FAKE_HOST" && $FULL_BUILD == 0 && $# == 10 ]] || exit 20
[[ $1 == "$FAKE_PACKAGE/managed/StrataLint.Lean.dll" && $2 == with-cache-reader ]] || exit 21
[[ $3 == -- && $4 == lake && $5 == -d && $6 == tools/lean-inspector-reg && $7 == env ]] || exit 22
[[ $8 == "$PWD/.lake/build/lean-inspector/producer/bin/dependencyReadout" ]] || exit 23
[[ $9 == "$PWD/.lake/compiled-dependencies-case 1/request.json" ]] || exit 24
[[ ${10} == "$PWD/.lake/compiled-dependencies-case 1/raw.json" ]] || exit 25
exit 31
"#,
        )
        .unwrap();
        fs::set_permissions(dotnet, fs::Permissions::from_mode(0o755)).unwrap();
        let path = env::join_paths(
            std::iter::once(f.bin.clone()).chain(env::split_paths(&env::var_os("PATH").unwrap())),
        )
        .unwrap();
        let read = |args: &[&str]| {
            f.runtime()
                .arg("read-dependencies")
                .args(args)
                .env("PATH", &path)
                .env_remove("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY")
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                .output()
                .unwrap()
        };
        let name = "compiled-dependencies-case 1";
        let request = f.host.join(".lake").join(name);
        let program = f
            .host
            .join(".lake/build/lean-inspector/producer/bin/dependencyReadout");
        Fixture::assert_run(read(&[]), 2, "--host-root");
        Fixture::assert_run(read(&[name, "extra"]), 2, "--host-root");
        Fixture::assert_run(
            read(&["compiled-dependencies-dir/../other"]),
            1,
            "directory",
        );
        fs::create_dir_all(&request).unwrap();
        fs::write(request.join("request.json"), "{}").unwrap();
        Fixture::assert_run(read(&[name]), 1, "dependencyReadout");
        fs::create_dir_all(program.parent().unwrap()).unwrap();
        fs::write(program, "reader").unwrap();
        let output = request.join("raw.json");
        symlink("absent", &output).unwrap();
        Fixture::assert_run(read(&[name]), 1, "destination already exists");
        fs::remove_file(output).unwrap();
        Fixture::assert_run(read(&[name]), 31, "");
        let digest = "a".repeat(64);
        fs::write(
            f.host.join("Meta/tools-release.json"),
            format!(r#"{{"sha256":"{digest}"}}"#),
        )
        .unwrap();
        Fixture::assert_run(read(&[name]), 1, "missing installed Tools archive stamp");
        fs::write(f.host.join("tools/.release-sha256"), digest).unwrap();
        fs::remove_file(f.host.join(PROBE)).unwrap();
        Fixture::assert_run(read(&[name]), 31, "");
    }

    fn public_build_entry() {
        let f = Fixture::new();
        if env::var_os("COMPILED_JUDGE_TEST_PAYLOAD").is_none() {
            fs::set_permissions(
                f.package.join(GIT_ADAPTER),
                fs::Permissions::from_mode(0o755),
            )
            .unwrap();
        }
        let dotnet = f.bin.join("dotnet");
        fs::write(&dotnet, r#"#!/bin/bash
[[ $PWD == "$FAKE_HOST" && $FULL_BUILD == 0 ]] || exit 24
[[ $1 == "$FAKE_PACKAGE/managed/StrataLint.Lean.dll" && $2 == with-cache-reader && $3 == -- && $4 == lake && $5 == --log-level=error ]] || exit 25
if [[ $6 == build && $7 == "argument with space" && $# == 7 ]]; then
  printf 'root\n' >> build.log
  exit 0
fi
[[ $6 == -d && $7 == Reg && $8 == build && $9 == Reg.Example && $# == 9 ]] || exit 26
printf 'reg\n' >> build.log
exit 35
"#).unwrap();
        fs::set_permissions(dotnet, fs::Permissions::from_mode(0o755)).unwrap();
        let profile = f.host.join("Meta/lake-build-plan");
        fs::create_dir(&profile).unwrap();
        fs::write(profile.join("mise.toml"), "planner pin").unwrap();
        let path = env::join_paths(
            std::iter::once(f.bin.clone()).chain(env::split_paths(&env::var_os("PATH").unwrap())),
        )
        .unwrap();
        let build = || {
            let mut cmd = f.runtime();
            cmd.arg("build")
                .env("PATH", &path)
                .env("LEAN_SKIP_LOCK", "1")
                .env("FULL_BUILD", "0")
                .env_remove("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY")
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL");
            cmd
        };
        let args = ["Reg.Example", "argument with space"];
        Fixture::assert_run(build().args(args).output().unwrap(), 73, "");
        for path in [
            "tools/lean-inspector/DependencyReadoutMain.lean",
            "tools/lean-inspector/LeanInformationAudit/DependencyReadout.lean",
            "tools/lean-inspector/LeanInformationAudit/Contract/CompiledExpressions.lean",
            "tools/lean-inspector/LeanInformationAudit/ReadoutProvenance/Carriers.lean",
            GIT_ADAPTER,
        ] {
            assert_eq!(
                fs::read(f.host.join(path)).unwrap(),
                fs::read(f.package.join(path)).unwrap(),
                "{path}"
            );
        }
        let launcher = f.host.join(BUILD);
        assert!(!launcher.exists());
        let probe = fs::metadata(f.host.join(PROBE)).unwrap().ino();
        Fixture::assert_run(f.invoke(), 0, "");
        let dll = f.host.join("override.dll");
        fs::write(&dll, "custom").unwrap();
        Fixture::assert_run(
            build()
                .env("STRATALINT_LEAN_PRODUCER_DLL", &dll)
                .env("EXPECTED_DLL", &dll)
                .env("FULL_BUILD", "1")
                .output()
                .unwrap(),
            73,
            "",
        );
        if env::var_os("COMPILED_JUDGE_TEST_PAYLOAD").is_some() {
            Fixture::assert_run(
                build().output().unwrap(),
                2,
                "full build requires explicit FULL_BUILD=1",
            );
            Fixture::assert_run(
                build()
                    .args(args)
                    .env("STRATALINT_LEAN_PRODUCER_DLL", f.host.join("absent.dll"))
                    .output()
                    .unwrap(),
                2,
                "candidate producer DLL is absent",
            );
        }
        assert!(!launcher.exists());
        assert_eq!(fs::metadata(f.host.join(PROBE)).unwrap().ino(), probe);
        fs::write(f.host.join(PROBE), "different contents").unwrap();
        Fixture::assert_run(
            build().args(args).output().unwrap(),
            1,
            "runtime file collision",
        );
        assert_eq!(fs::read(f.host.join(PROBE)).unwrap(), b"different contents");
        let issuer = f.host.join("Meta/tools-release.json");
        let digest = "a".repeat(64);
        fs::write(issuer, format!(r#"{{"sha256":"{digest}"}}"#)).unwrap();
        Fixture::assert_run(
            build().args(args).output().unwrap(),
            1,
            "missing installed Tools archive stamp",
        );
        let stamp = f.host.join("tools/.release-sha256");
        fs::write(&stamp, "wrong").unwrap();
        Fixture::assert_run(build().args(args).output().unwrap(), 1, "does not match");
        fs::write(&stamp, digest).unwrap();
        fs::rename(&profile, f.host.join("Meta/lean-build-workspace")).unwrap();
        Fixture::assert_run(build().arg(" ").output().unwrap(), 2, "empty module");
        Fixture::assert_run(
            build()
                .args(args)
                .env("BUILD_PLAN", "broken")
                .output()
                .unwrap(),
            2,
            "incomplete Lake",
        );
        assert!(!f.host.join("build.log").exists());
        Fixture::assert_run(
            build()
                .args(args)
                .env("BUILD_PLAN", "two")
                .output()
                .unwrap(),
            35,
            "",
        );
        assert_eq!(fs::read(f.host.join("build.log")).unwrap(), b"root\nreg\n");
        Fixture::assert_run(build().args(args).output().unwrap(), 73, "");
        assert_eq!(fs::read(f.host.join(PROBE)).unwrap(), b"different contents");
        assert!(!launcher.exists());
    }

    fn exits_and_shared_snapshot() {
        let f = Fixture::new();
        Fixture::assert_run(
            f.runtime().env("DRIVER_STATUS", "41").output().unwrap(),
            41,
            "driver diagnostic",
        );
        Fixture::assert_run(f.runtime().env("TERMINATE", "1").output().unwrap(), 143, "");

        let mut runtime = f
            .runtime()
            .env("HOLD", "1")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut output = BufReader::new(runtime.stdout.take().unwrap());
        let mut event = String::new();
        output.read_line(&mut event).unwrap();
        assert_eq!(event, "driver-ready\n");
        let writer = File::options()
            .append(true)
            .open(f.host.join(CACHE).join("install.lock"))
            .unwrap();
        assert!(matches!(
            writer.try_lock(),
            Err(fs::TryLockError::WouldBlock)
        ));
        // A second warm activation and both of its mock commands can take a reader lock.
        Fixture::assert_run(f.invoke(), 0, "");
        let mut release = runtime.stdin.take().unwrap();
        runtime.kill().unwrap();
        assert!(!runtime.wait().unwrap().success());
        assert!(matches!(
            writer.try_lock(),
            Err(fs::TryLockError::WouldBlock)
        ));
        release.write_all(b"release\n").unwrap();
        // The last child closes stdout on exit. Wait for it before asserting recovery.
        assert_eq!(output.read_line(&mut String::new()).unwrap(), 0);
        writer.lock().unwrap();
        writer.unlock().unwrap();
        Fixture::assert_run(f.invoke(), 0, "");

        fs::remove_file(f.bin.join(DRIVER)).unwrap();
        Fixture::assert_run(f.invoke(), 127, DRIVER);
        fs::write(f.bin.join(DRIVER), "unexecutable").unwrap();
        Fixture::assert_run(f.invoke(), 126, DRIVER);
    }

    pub fn run() {
        let invoked = env::args_os().next().unwrap();
        let name = Path::new(&invoked).file_name().unwrap().to_str().unwrap();
        if env::var_os("FAKE_HOST").is_some() {
            mock(name);
            return;
        }
        for test in [
            packed_layout,
            private_interface_lake,
            private_interface_git,
            cold_warm_clean,
            refusals_and_recovery,
            exits_and_shared_snapshot,
            frozen_entry,
            public_build_entry,
            dependency_reader_entry,
            frozen_dependency_reader,
            cache_preparation_entry,
            cache_ensure_entries,
            installed_cache_ensure,
            cache_root_entries,
            cache_roots_with_issuer,
        ] {
            test();
        }
        io::stdout()
            .write_all(b"compiled judge runtime activation controls passed\n")
            .unwrap();
    }
}
