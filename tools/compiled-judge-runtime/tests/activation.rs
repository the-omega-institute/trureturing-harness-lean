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

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn recovery_fixture() -> &'static str {
    include_str!("recovery-fixture.py")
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
            if let Some(measured) = &measured {
                fs::copy(measured.join(BUILD), package.join(BUILD)).unwrap();
            } else {
                fs::write(
                    package.join(BUILD),
                    r#"
[[ "$1" == "--build" ]] || exit 84
shift
exec "$TRURETURING_LAKE_BUILD_PLAN" "$PWD" -- "$@"
"#,
                )
                .unwrap();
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
        match env::var("REPORT_PREPARE_FAULT").as_deref() {
            Ok("issuer") => fs::write(host().join("Meta/tools-release.json"), "{}").unwrap(),
            Ok("source") => fs::write(
                staging.join("lean-inspector/lake-manifest.json"),
                b"changed during Reg preparation",
            )
            .unwrap(),
            _ => {}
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
                process::exit(73);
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
    fn yaml_patch_controls() {
        let temp = tempfile::tempdir().unwrap();
        let src = temp.path().join("package.py");
        fs::write(&src, super::packager()).unwrap();
        let status = Command::new("python3")
            .args([
                "-I",
                "-B",
                "-c",
                r#"
from pathlib import Path
import runpy, sys

module = runpy.run_path(sys.argv[1])
patch = module['patch_yaml_dotnet']
old = module['YAML_DOTNET_OLD']
new = module['YAML_DOTNET_NEW']
old_hash = module['YAML_DOTNET_OLD_HASH']
new_hash = module['YAML_DOTNET_NEW_HASH']
base = Path(sys.argv[2])
paths = (
    Path('Directory.Packages.props'),
    Path('tools/StrataLint.Engine/packages.lock.json'),
    Path('tools/StrataLint.Lean/packages.lock.json'),
)

def make(name, values):
    root = base / name
    for path, value in zip(paths, values):
        target = root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(value)
    return root

def expect_error(root):
    try:
        patch(root)
    except ValueError:
        return
    raise AssertionError(f'accepted invalid fixture {root}')

valid = make('valid', (old, old + old_hash, old + old_hash))
patch(valid)
for path in paths:
    text = (valid / path).read_text()
    assert new in text and old not in text
assert new_hash in (valid / paths[1]).read_text()

expect_error(make('missing', (new, old + old_hash, old + old_hash)))
expect_error(make('already-patched', (new, new + new_hash, new + new_hash)))
expect_error(make('mixed', (old, old + new_hash, old + old_hash)))
"#,
            ])
            .arg(&src)
            .arg(temp.path())
            .status()
            .unwrap();
        assert!(status.success());
    }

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
        let ensure = "tools/scripts/worktree/lean-cache-ensure.sh";
        let path = env::join_paths(
            std::iter::once(f.bin.clone()).chain(env::split_paths(&env::var_os("PATH").unwrap())),
        )
        .unwrap();
        if env::var_os("COMPILED_JUDGE_TEST_PAYLOAD").is_some() {
            Fixture::assert_run(
                f.runtime()
                    .arg("ensure-cache")
                    .env("PATH", &path)
                    .env("FULL_BUILD", "0")
                    .output()
                    .unwrap(),
                2,
                "requires explicit FULL_BUILD=1",
            );
            Fixture::assert_run(
                f.runtime()
                    .arg("ensure-cache")
                    .env("PATH", &path)
                    .env("FULL_BUILD", "1")
                    .env("LEAN_CACHE_RESTORE_DEPENDENCIES", "bad")
                    .output()
                    .unwrap(),
                2,
                "must be 0 or 1",
            );
            Fixture::assert_run(
                f.runtime()
                    .arg("ensure-cache")
                    .env("PATH", &path)
                    .env("FULL_BUILD", "1")
                    .output()
                    .unwrap(),
                2,
                "must be an existing absolute path",
            );
        }
        for (entry, file, shell) in [
            (
                "ensure-cache",
                ensure,
                "[[ $# == 0 && -f tools/scripts/maintenance_log.py && -f tools/scripts/worktree/lean-cache-publish.sh && -f tools/scripts/worktree/lean_module_cache.py ]] || exit 25",
            ),
            (
                "fetch-mathlib",
                PROBE,
                "[[ $# == 4 && $1 == lake && $2 == exe && $3 == cache && $4 == get ]] || exit 26",
            ),
        ] {
            let target = f.package.join(file);
            fs::write(&target,format!("set -eu\n{shell}\n[[ $PWD == \"$FAKE_HOST\" && $STRATALINT_LEAN_PRODUCER_DLL == \"$FAKE_PACKAGE/managed/StrataLint.Lean.dll\" ]] || exit 24\nexit 71\n")).unwrap();
            let installed = f.host.join(file);
            if installed.exists() {
                fs::remove_file(installed).unwrap();
            }
            Fixture::assert_run(
                f.runtime()
                    .arg(entry)
                    .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                    .output()
                    .unwrap(),
                71,
                "",
            );
        }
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
            vec!["ensure-cache"],
            vec!["build", "Reg"],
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

    fn module_shard_workspace_sources() {
        let f = Fixture::new();
        let git = |args: &[&str]| {
            let result = Command::new("git")
                .args(args)
                .current_dir(&f.host)
                .output()
                .unwrap();
            assert!(result.status.success(), "{:?}", result);
            result.stdout
        };
        git(&["init", "-q"]);
        fs::write(f.host.join(".gitignore"), "/D5/ignored.lean\n/tools/\n").unwrap();
        for path in [
            "D5/tracked.lean",
            "D5/ignored.lean",
            "D5/work in progress.lean",
        ] {
            fs::write(f.host.join(path), "").unwrap();
        }
        git(&["add", "--", "D5/tracked.lean"]);
        let installed = "tools/lean-inspector/ReportWorkspace.lean";
        let inspector = f.host.join(installed);
        fs::create_dir_all(inspector.parent().unwrap()).unwrap();
        fs::write(inspector, "").unwrap();
        let args = [
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            "D5",
            "Reg",
            "src",
            "Trureturing.lean",
            "tools/lean-inspector",
        ];
        let list = git(&args);
        let mut expected: Vec<_> = list.split(|b| *b == 0).filter(|s| !s.is_empty()).collect();
        assert!(expected.contains(&b"D5/work in progress.lean".as_slice()));
        assert!(!expected.contains(&b"D5/ignored.lean".as_slice()));
        expected.push(installed.as_bytes());
        expected.sort_unstable();
        let transport = f.package.join("git");
        symlink(f.package.join(RUNTIME), &transport).unwrap();
        let output = Command::new(transport)
            .args(args)
            .current_dir(&f.host)
            .env("TRURETURING_SHARD_READER_HOST", &f.host)
            .env("TRURETURING_SHARD_READER_GIT", "git")
            .output()
            .unwrap();
        assert!(output.status.success(), "{:?}", output);
        assert_eq!(
            output
                .stdout
                .strip_suffix(&[0])
                .unwrap()
                .split(|b| *b == 0)
                .collect::<Vec<_>>(),
            expected
        );
    }

    fn module_shard_dispatch() {
        let f = Fixture::new();
        symlink("/usr/bin/true", f.bin.join("dotnet")).unwrap();
        let call = |arguments: &[&str]| {
            f.runtime()
                .arg("module-shard-recovery")
                .args(arguments)
                .output()
                .unwrap()
        };
        let scope = f.host.join("empty scope");
        fs::write(&scope, "\n").unwrap();
        let empty = [
            "restore",
            "compiler",
            "true",
            "lean-modules-address",
            "targets-file",
            scope.to_str().unwrap(),
        ];
        let python = r#"#!/bin/sh
case "$1" in
    .github/scripts/install-tools.py) printf source > dispatch ;;
    -E)
        [ "$4" = "$FAKE_PACKAGE/tools/scripts/worktree/lean_module_cache.py" ] || exit 82
        [ "$5" = restore ] || exit 83
        [ "$LEAN_MODULE_ACTIONS_CACHE" = 1 ] || exit 84
        exit 3
        ;;
    *) exit 81 ;;
esac
"#;
        fs::write(f.bin.join("python3"), python).unwrap();
        fs::set_permissions(f.bin.join("python3"), fs::Permissions::from_mode(0o755)).unwrap();
        let node = r#"#!/bin/sh
[ "$1" = .github/actions/lean-cache-shards/run.mjs ] || exit 85
[ "$2" = restore-published ] || exit 86
[ "$INPUT_STAGED" = true ] && [ "$INPUT_VERSION" = lean-modules-address ] || exit 87
exit 41
"#;
        fs::write(f.bin.join("node"), node).unwrap();
        fs::set_permissions(f.bin.join("node"), fs::Permissions::from_mode(0o755)).unwrap();
        Fixture::assert_run(call(&empty), 0, "");
        Fixture::assert_run(
            call(&["restore", "", "false", "", "targets", "D5.X"]),
            0,
            "",
        );
        Fixture::assert_run(
            call(&[
                "restore",
                "compiler",
                "false",
                "lean-modules-address",
                "targets",
                "D5.X",
            ]),
            3,
            "",
        );
        Fixture::assert_run(
            call(&["restore", "compiler", "true", "", "targets", "D5.X"]),
            1,
            "invalid module shard restore inputs",
        );
        let pin = f.host.join("Meta/tools-release.json");
        let tools = f.host.join("tools");
        let digest = "f".repeat(64);
        fs::create_dir_all(&tools).unwrap();
        fs::write(&pin, format!(r#"{{"sha256":"{digest}"}}"#)).unwrap();
        fs::write(tools.join(".release-sha256"), "mismatch").unwrap();
        fs::create_dir_all(f.host.join(".github/scripts")).unwrap();
        fs::write(f.host.join(".github/scripts/install-tools.py"), "").unwrap();
        Fixture::assert_run(
            call(&["prepare", "release-workflow", "false"]),
            1,
            "does not match Meta/tools-release.json",
        );
        assert_eq!(
            fs::read_to_string(f.host.join("dispatch")).unwrap(),
            "source"
        );
        fs::write(tools.join(".release-sha256"), digest).unwrap();
        Fixture::assert_run(call(&empty), 41, "");
        Fixture::assert_run(
            call(&["prepare", "release-workflow", "true"]),
            1,
            "install-release-tools.sh",
        );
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

    fn public_build_entry() {
        let f = Fixture::new();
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
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL");
            cmd
        };
        let args = ["Reg.Example", "argument with space"];
        Fixture::assert_run(build().args(args).output().unwrap(), 73, "");
        let launcher = f.host.join(BUILD);
        let original = fs::metadata(&launcher).unwrap().ino();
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
        assert_eq!(fs::metadata(&launcher).unwrap().ino(), original);
        assert_eq!(fs::metadata(f.host.join(PROBE)).unwrap().ino(), probe);
        fs::write(&launcher, "different contents").unwrap();
        Fixture::assert_run(
            build().args(args).output().unwrap(),
            1,
            "runtime file collision",
        );
        assert_eq!(fs::read(&launcher).unwrap(), b"different contents");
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

    fn report_prepare() {
        let mut f = Fixture::new();
        let payload = env::var_os("COMPILED_JUDGE_TEST_PAYLOAD").map(PathBuf::from);
        let recovery = "recovery-sources.txt";
        let sources = include_str!("../recovery-sources.txt");
        for name in sources.lines().chain([recovery]) {
            let path = f.package.join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            if let Some(package) = &payload {
                fs::copy(package.join(name), path).unwrap();
            } else {
                fs::write(path, if name == recovery { sources } else { name }).unwrap();
            }
        }

        let tools = f.package.join("tools/scripts/worktree");
        let reader = tools.join("lean_generation_facets.py");
        assert!(reader.is_file());
        let output = f.host.join("github output");
        let prepare = || {
            f.runtime()
                .args(["report-worker", "prepare"])
                .env("GITHUB_OUTPUT", &output)
                .output()
                .unwrap()
        };
        let success = || {
            fs::write(&output, "existing=1\n").unwrap();
            let result = prepare();
            assert_eq!(result.status.code(), Some(0), "{result:?}");
            assert_eq!(result.stdout, format!("{}\n", tools.display()).as_bytes());
            assert_eq!(
                fs::read_to_string(&output).unwrap(),
                format!("existing=1\ntest_tools={}\n", tools.display())
            );
        };
        let refuse = |diagnostic: &str| {
            fs::write(&output, "existing=1\n").unwrap();
            let result = prepare();
            assert!(result.stdout.is_empty(), "{result:?}");
            Fixture::assert_run(result, 1, diagnostic);
            assert_eq!(fs::read(&output).unwrap(), b"existing=1\n");
        };

        success();
        let installed = [
            PROBE,
            GIT_ADAPTER,
            "tools/lean-inspector/cached_roots.py",
            "tools/lean-inspector-interface/LeanInformationAuditInterface/Contract/Core.lean",
            sources.lines().next().unwrap(),
        ];
        let snapshot = || {
            installed.map(|name| {
                let path = f.host.join(name);
                assert_eq!(
                    fs::read(&path).unwrap(),
                    fs::read(f.package.join(name)).unwrap()
                );
                fs::metadata(path).unwrap().ino()
            })
        };
        let cold = snapshot();
        let lock = File::options()
            .append(true)
            .open(f.host.join(CACHE).join("install.lock"))
            .unwrap();
        lock.try_lock_shared().unwrap();
        success();
        assert_eq!(snapshot(), cold);
        lock.unlock().unwrap();
        lock.try_lock().unwrap();
        refuse("tools installation guard is busy or unavailable");
        for args in [
            &["report-worker", "prepare"][..],
            &["module-shard-recovery", "prepare", ".", "false"][..],
        ] {
            let result = f
                .runtime()
                .args(args)
                .env(CONFIG, f.host.join("missing-config"))
                .env("GITHUB_OUTPUT", &output)
                .output()
                .unwrap();
            assert!(result.stdout.is_empty());
            Fixture::assert_run(result, 1, "os error 2");
            assert_eq!(fs::read(&output).unwrap(), b"existing=1\n");
        }
        lock.unlock().unwrap();

        for (name, message) in [
            ("runtime-files.txt", "package source manifest differs"),
            (recovery, "package recovery source manifest differs"),
        ] {
            let path = f.package.join(name);
            let original = fs::read(&path).unwrap();
            fs::write(&path, "tampered\n").unwrap();
            refuse(message);
            fs::write(path, original).unwrap();
        }
        assert_eq!(snapshot(), cold);
        let missing = reader.with_extension("missing");
        fs::rename(&reader, &missing).unwrap();
        refuse("lean_generation_facets.py");
        fs::rename(missing, reader).unwrap();

        for (fault, message) in [
            ("source", "runtime file collision at"),
            ("issuer", "requires the installed tools archive"),
        ] {
            fs::write(&output, "existing=1\n").unwrap();
            let result = f
                .runtime()
                .args(["report-worker", "prepare"])
                .env("GITHUB_OUTPUT", &output)
                .env("REPORT_PREPARE_FAULT", fault)
                .output()
                .unwrap();
            assert!(result.stdout.is_empty(), "{result:?}");
            Fixture::assert_run(result, 1, message);
            assert_eq!(fs::read(&output).unwrap(), b"existing=1\n");
            assert_eq!(snapshot(), cold);
        }

        // Give both historical installer routes a real script and a recording interpreter.
        let scripts = f.host.join(".github/scripts");
        fs::create_dir_all(&scripts).unwrap();
        for (name, interpreter) in [
            ("install-tools.py", "python3"),
            ("install-release-tools.sh", "bash"),
        ] {
            fs::write(scripts.join(name), "# installer fixture").unwrap();
            let path = f.bin.join(interpreter);
            fs::write(
                &path,
                "#!/bin/sh\n: > \"$FAKE_HOST/installer-called\"\nexit 91\n",
            )
            .unwrap();
            fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
        }
        fs::write(f.host.join("Meta/tools-release.json"), "{}").unwrap();
        refuse("historical Report sources");
        lock.try_lock().unwrap();
        refuse("historical Report sources");
        lock.unlock().unwrap();
        assert!(!f.host.join("installer-called").exists());

        fs::remove_file(f.host.join("Meta/tools-release.json")).unwrap();
        // On a cold install the original Reg output is the staged input.
        let manifest = f.host.join("tools/lean-inspector/lake-manifest.json");
        fs::remove_file(&manifest).unwrap();
        let result = f
            .runtime()
            .args(["report-worker", "prepare"])
            .env("REPORT_PREPARE_FAULT", "source")
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        assert_eq!(
            fs::read(&manifest).unwrap(),
            b"changed during Reg preparation"
        );
        refuse("runtime file collision at");
        fs::remove_file(manifest).unwrap();
        success();
        let multiline = f.package.with_file_name("package\nwith newline");
        fs::rename(&f.package, &multiline).unwrap();
        f.package = multiline;
        for (github, message) in [
            (true, "tools path contains a newline"),
            (false, "Report reader path contains a newline"),
        ] {
            fs::write(&output, "existing=1\n").unwrap();
            let mut command = f.runtime();
            if github {
                command.env("GITHUB_OUTPUT", &output);
            }
            let result = command.args(["report-worker", "prepare"]).output().unwrap();
            assert!(result.stdout.is_empty());
            Fixture::assert_run(result, 1, message);
            assert_eq!(fs::read(&output).unwrap(), b"existing=1\n");
        }
    }

    fn inspector_transport() {
        let f = Fixture::new();
        let reader = f
            .package
            .join("tools/scripts/worktree/lean_generation_facets.py");
        if !reader.exists() {
            fs::write(reader, "# Report reader fixture").unwrap();
        }
        let venv = f.bin.parent().unwrap().join("probe venv");
        let python = Command::new("python3")
            .args(["-I", "-B", "-m", "venv", "--without-pip"])
            .arg(&venv)
            .output()
            .unwrap();
        assert!(python.status.success(), "{python:?}");
        let path = env::join_paths([f.bin.as_path(), &venv.join("bin")]).unwrap();
        symlink(env::current_exe().unwrap(), f.bin.join("dotnet")).unwrap();
        let directory = f.host.join("tools/lean-inspector");
        fs::create_dir_all(&directory).unwrap();
        for file in ["native.py", "materials.py"] {
            fs::write(
                directory.join(file),
                r#"import os, sys
print("python", os.getcwd(), *sys.argv, sep="\n")
sys.exit(37)
"#,
            )
            .unwrap();
        }
        let publisher = f.package.join("trureturing-compiler-publication");
        let script = f.host.join("probe.py");
        fs::write(
            &script,
            r#"import os, signal, subprocess, sys
root = os.getcwd()
stage = os.environ["PATH"].split(os.pathsep)[0]
bound = sys.argv[1] == "bound"
assert os.path.islink(stage + "/python3") == bound
venv = os.environ["PROBE_VENV"]
interpreter = os.path.join(venv, "bin", "python3")
assert sys.executable == interpreter and sys.prefix == venv != sys.base_prefix, (sys.executable, sys.prefix)
if bound:
    identity = "import sys; print(sys.executable, sys.prefix, sys.base_prefix, sep=chr(10))"
    nested = ("import sys, subprocess; " + identity + "; sys.stdout.flush(); "
              "subprocess.run([sys.executable, '-c', " + repr(identity) + "], check=True, timeout=8)")
    for executable in [interpreter, "python3", os.path.join(stage, "python3")]:
        result = subprocess.run([executable, "-c", nested], capture_output=True, timeout=12)
        assert result.returncode == 0 and not result.stderr, result
        assert result.stdout.decode().splitlines() == [interpreter, venv, sys.base_prefix] * 2, result
    if sys.argv[2:] == ["identity-only"]:
        sys.exit(0)
native = "tools/lean-inspector/native.py"
materials = "tools/lean-inspector/materials.py"
absolute = os.path.join(root, native)
def run(args, env=None, cwd=root):
    return subprocess.run(["python3", *args], cwd=cwd, env=env, capture_output=True)
def fallback(args, env=None, cwd=root):
    result = run(args, env, cwd)
    script_args = args[1:] if args[0] in ("-I", "-B") else args
    assert result.returncode == 37 and not result.stderr, result
    assert result.stdout.decode().splitlines() == ["python", cwd, *script_args], result
if not bound:
    fallback([absolute, "prepare", "untouched"])
    fallback(["-I", materials, "stream", "spool"])
    sys.exit(0)
def routed(args, expected):
    result = run(args)
    assert result.returncode == 43 and result.stderr == b"publisher\n", result
    assert result.stdout.decode().splitlines() == [root, *expected], result
for operation in ["prepare", "module", "batch"]:
    tail = ["two words", "", "--flag"]
    routed([absolute, operation, *tail], ["inspector-" + operation, *tail])
for script in [materials, os.path.join(root, materials)]:
    routed(["-I", script, "stream", "my spool"], ["inspector-materials-stream", "my spool"])
pipe = subprocess.run(["python3", "-I", materials, "stream", "pipe"],
                      input=b"first\nsecond\n", capture_output=True)
assert pipe.returncode == 0 and pipe.stdout == b"first\nsecond\n" and not pipe.stderr, pipe
for args in [
    [native, "prepare"], [absolute, "batch-size"], [absolute],
    [root + "/./" + native, "module"], [root + "//" + native, "batch"],
    ["-I", absolute, "module"], ["-B", absolute, "batch"],
    [materials, "stream", "spool"], ["-I", "./" + materials, "stream", "spool"],
    ["-I", materials, "compact", "spool"], ["-I", materials, "stream"],
    ["-I", materials, "stream", "spool", "extra"],
]:
    fallback(args)
fallback([absolute, "batch"], cwd=os.path.dirname(root))
for reader, producer in [(None, "custom"), ("custom", None), ("custom", "custom")]:
    env = dict(os.environ)
    if reader: env["TRURETURING_SHARD_READER_DLL"] = reader
    if producer: env["STRATALINT_LEAN_PRODUCER_DLL"] = producer
    fallback([absolute, "module", "original"], env)
    fallback(["-I", materials, "stream", "original"], env)
fallback([absolute, "prepare"], {"PATH": os.environ["PATH"]})
ordinary = run(["-c", "import sys; print(repr(sys.argv))", "", "two words"])
assert ordinary.returncode == 0 and ordinary.stdout == b"['-c', '', 'two words']\n", ordinary
for sig in (signal.SIGTERM, signal.SIGINT):
    code = f"import os, signal; signal.signal({int(sig)}, signal.SIG_DFL); os.kill(os.getpid(), {int(sig)})"
    for args in [[absolute, "module", sig.name], ["-c", code]]:
        result = run(args)
        assert result.returncode == -sig, result
if not os.environ.get("NESTED"):
    import shutil
    package = os.environ["FAKE_PACKAGE"]
    other = shutil.copytree(package, os.path.join(root, "other-worker"))
    for location in (package, other):
        runtime = os.path.join(location, "trureturing-compiled-judge-runtime")
        subprocess.run([runtime, "--host-root", root, "report-worker", "run", __file__, "bound"],
                       env=dict(os.environ, NESTED="1", FAKE_PACKAGE=location), timeout=15, check=True)
"#,
        )
        .unwrap();
        let probe = |mode| {
            let result = f
                .runtime()
                .env("PATH", &path)
                .env("PROBE_VENV", &venv)
                .args(["report-worker", "run"])
                .arg(&script)
                .arg(mode)
                .output()
                .unwrap();
            assert!(result.status.success(), "{result:?}");
        };
        probe("missing");
        let external = f.bin.join("publisher");
        fs::write(
            &external,
            r#"#!/bin/sh
case "$2" in
    SIGTERM) kill -TERM $$ ;;
    SIGINT) kill -INT $$ ;;
    pipe) exec /bin/cat ;;
esac
printf '%s\n' "$PWD" "$@"
echo publisher >&2
exit 43
"#,
        )
        .unwrap();
        fs::set_permissions(&external, fs::Permissions::from_mode(0o755)).unwrap();
        symlink(&external, &publisher).unwrap();
        probe("symlink");
        fs::remove_file(&publisher).unwrap();
        fs::rename(&external, &publisher).unwrap();
        probe("bound");
        // The macOS Framework launcher supplies the real executable even if
        // argv[0] points at a proxy. Also exercise CPython without the launcher.
        #[cfg(target_os = "macos")]
        {
            let original = Command::new("python3")
                .args([
                    "-I",
                    "-B",
                    "-c",
                    "import sys; print(getattr(sys, 'orig_argv', [sys.executable])[0])",
                ])
                .output()
                .unwrap();
            assert!(original.status.success());
            let binary = String::from_utf8(original.stdout).unwrap();
            if binary.trim().ends_with(".app/Contents/MacOS/Python") {
                let interpreter = venv.join("bin/python3");
                fs::remove_file(&interpreter).unwrap();
                symlink(binary.trim(), interpreter).unwrap();
                let result = f
                    .runtime()
                    .env("PATH", &path)
                    .env("PROBE_VENV", &venv)
                    .args(["report-worker", "run"])
                    .arg(&script)
                    .args(["bound", "identity-only"])
                    .output()
                    .unwrap();
                assert!(result.status.success(), "{result:?}");
            }
        }
        fs::write(f.host.join("Meta/tools-release.json"), "{}").unwrap();
        probe("historical");
    }

    fn report_worker() {
        report_prepare();
        inspector_transport();
        let f = Fixture::new();
        let reader = f
            .package
            .join("tools/scripts/worktree/lean_generation_facets.py");
        if env::var_os("COMPILED_JUDGE_TEST_PAYLOAD").is_some() {
            assert!(reader.is_file(), "archive omitted the report reader");
        } else {
            fs::write(reader, "# Report reader fixture").unwrap();
        }
        for (name, program) in [
            (
                "dotnet",
                r#"#!/bin/sh
printf '%s\n' "$1"
[ "${3:-}" != fail ] || exit 39
"#,
            ),
            (
                "python3",
                r#"#!/bin/sh
if [ "$1" = -E ] && [ "$5" = restore ]; then
    [ ! -e "${PATH%%:*}/python3" ] || exit 84
    exec "${PATH%%:*}/dotnet" "$STRATALINT_LEAN_PRODUCER_DLL" lean-utility-input
fi
[ "$1" = -B ] && [ -f "$2" ] || exit 80
if [ "$3" = shard-probe ]; then
    exec "${PATH%%:*}/dotnet" "$STRATALINT_LEAN_PRODUCER_DLL" with-cache-reader -- lake -d tools/lean-inspector-reg script run "$4" members.json
fi
if [ "$3" = utility-probe ]; then
    case "$4" in
        custom) export TRURETURING_SHARD_READER_DLL="$PWD/custom.dll"
                export STRATALINT_LEAN_PRODUCER_DLL="$TRURETURING_SHARD_READER_DLL" ;;
        mismatch) export TRURETURING_SHARD_READER_DLL="$PWD/custom.dll" ;;
        elsewhere) cd .. || exit 82 ;;
    esac
    exec "${PATH%%:*}/dotnet" "$STRATALINT_LEAN_PRODUCER_DLL" lean-utility-input --targets "$4"
fi
[ "$3" = report-probe ] || exit 81
"${PATH%%:*}/dotnet" "$STRATALINT_LEAN_PRODUCER_DLL" lean-utility-input "${4:-}" || exit $?
"${PATH%%:*}/dotnet" original.dll lean-utility-input
"#,
            ),
        ] {
            let path = f.bin.join(name);
            fs::write(&path, program).unwrap();
            fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let probe = f.host.join("report probe.py");
        fs::write(&probe, "# Report entry").unwrap();
        let call = |args: &[&str]| {
            f.runtime()
                .arg("report-worker")
                .args(args)
                .output()
                .unwrap()
        };
        Fixture::assert_run(call(&["run"]), 1, "expected report-worker prepare");
        let dll = f.package.join("managed/StrataLint.Lean.dll");
        let shard = |full: &str, script: &str| {
            f.runtime()
                .env("HOME", &f.host)
                .env("FULL_BUILD", full)
                .args([
                    "report-worker",
                    "run",
                    probe.to_str().unwrap(),
                    "shard-probe",
                    script,
                ])
                .output()
                .unwrap()
        };
        let script = "leanInspector/shardModuleReports";
        for result in [shard("0", script), shard("1", "other")] {
            assert_eq!(result.status.code(), Some(0), "{result:?}");
            assert_eq!(
                String::from_utf8(result.stdout).unwrap().trim(),
                dll.to_str().unwrap()
            );
        }
        // Invalid host pins must fail inside the native writer, before Lake.
        let refused = shard("1", script);
        assert_eq!(refused.status.code(), Some(2), "{refused:?}");
        assert!(refused.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&refused.stderr).contains("LEAN_CACHE "),
            "{refused:?}"
        );
        let managed_probe = || {
            let result = call(&["run", probe.to_str().unwrap(), "report-probe"]);
            assert_eq!(result.status.code(), Some(0), "{result:?}");
            assert_eq!(
                String::from_utf8(result.stdout).unwrap(),
                format!("{}\noriginal.dll\n", dll.display())
            );
            assert_eq!(
                String::from_utf8(result.stderr).unwrap().trim(),
                format!(
                    "Report utility input read by StrataLint.Lean at {}",
                    dll.display()
                )
            );
        };
        managed_probe();
        let utility = |arg: &str| call(&["run", probe.to_str().unwrap(), "utility-probe", arg]);
        let publisher = f.package.join("trureturing-compiler-publication");
        fs::write(
            &publisher,
            r#"#!/bin/sh
[ "$#" = 3 ] && [ "$1" = lean-utility-input ] && [ "$2" = --targets ] || exit 83
printf '%s\n' "$3"
if [ "$3" = fail ]; then
    echo 'utility failed' >&2
    exit 41
fi
"#,
        )
        .unwrap();
        fs::set_permissions(&publisher, fs::Permissions::from_mode(0o644)).unwrap();
        let refused = utility("cannot start");
        assert!(refused.stdout.is_empty());
        Fixture::assert_run(refused, 1, "module-shard-recovery dotnet:");
        // A standalone restore may inherit the same producer, but owns its parser.
        let restore = f
            .runtime()
            .env("STRATALINT_LEAN_PRODUCER_DLL", &dll)
            .args([
                "module-shard-recovery",
                "restore",
                "report",
                "false",
                "",
                "targets",
                "D5.X",
            ])
            .output()
            .unwrap();
        assert_eq!(
            restore.stdout,
            format!("{}\n", dll.display()).as_bytes(),
            "{restore:?}"
        );
        Fixture::assert_run(restore, 0, "Report utility input read");
        fs::set_permissions(&publisher, fs::Permissions::from_mode(0o755)).unwrap();
        let result = utility("Second First");
        assert_eq!(result.stdout, b"Second First\n");
        Fixture::assert_run(result, 0, &format!("StrataLint.Lean at {}", dll.display()));
        let result = utility("fail");
        assert_eq!(result.status.code(), Some(41));
        assert_eq!(result.stdout, b"fail\n");
        assert_eq!(result.stderr, b"utility failed\n");
        for (arg, path) in [
            ("custom", f.host.join("custom.dll")),
            ("mismatch", dll.clone()),
            ("elsewhere", dll.clone()),
        ] {
            let result = utility(arg);
            assert_eq!(result.status.code(), Some(0), "{result:?}");
            assert_eq!(result.stdout, format!("{}\n", path.display()).as_bytes());
        }

        let external = f.bin.join("external");
        fs::rename(&publisher, &external).unwrap();
        symlink(&external, &publisher).unwrap();
        managed_probe();
        fs::remove_file(&publisher).unwrap();
        fs::rename(&external, &publisher).unwrap();
        fs::write(f.host.join("Meta/tools-release.json"), "{}").unwrap();
        Fixture::assert_run(call(&["prepare"]), 1, "historical Report sources");
        managed_probe();
        let result = call(&["run", probe.to_str().unwrap(), "report-probe", "fail"]);
        assert_eq!(result.status.code(), Some(39), "{result:?}");
        assert!(!String::from_utf8(result.stderr)
            .unwrap()
            .contains("Report utility input read"));
        fs::remove_file(&dll).unwrap();
        Fixture::assert_run(
            call(&["run", probe.to_str().unwrap(), "report-probe"]),
            1,
            "StrataLint.Lean.dll",
        );
    }

    pub fn run() {
        let invoked = env::args_os().next().unwrap();
        let name = Path::new(&invoked).file_name().unwrap().to_str().unwrap();
        if env::var_os("FAKE_HOST").is_some() {
            mock(name);
            return;
        }
        let mut args = env::args_os().skip(1);
        let mode = args.next();
        if mode.as_deref() == Some(OsStr::new("--report-prepare")) {
            report_prepare();
            println!("report preparation controls passed");
            return;
        }
        if mode.as_deref() == Some(OsStr::new("--report-worker")) {
            report_worker();
            println!("protected report worker activation controls passed");
            return;
        }
        if mode.as_deref() == Some(OsStr::new("--recovery-fixture")) {
            use std::os::unix::process::CommandExt;
            let err = Command::new("python3")
                .args(["-I", "-B", "-c", super::recovery_fixture()])
                .args(args)
                .exec();
            panic!("start the compiler layer recovery fixture: {err}");
        }
        for test in [
            yaml_patch_controls,
            packed_layout,
            cold_warm_clean,
            refusals_and_recovery,
            exits_and_shared_snapshot,
            frozen_entry,
            public_build_entry,
            cache_preparation_entry,
            cache_ensure_entries,
            cache_root_entries,
            cache_roots_with_issuer,
            module_shard_workspace_sources,
            module_shard_dispatch,
            report_worker,
        ] {
            test();
        }
        io::stdout()
            .write_all(b"compiled judge runtime activation controls passed\n")
            .unwrap();
    }
}
