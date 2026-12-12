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
    const FROZEN_INPUTS: &str = include_str!("../frozen-inputs.txt");
    const CACHE: &str = "build/tools-releases";
    const SELECTOR: &str = "tools/StrataLint.Engine/RepositoryIo/RegisteredCheckMaterials.cs";
    const INVENTORY: &str = "tools/scripts/worktree/lean_artifact_inventory.py";
    const FETCH: &str = "tools/StrataLint.Lean/Lean/LeanArchiveFetch.cs";
    const PROBE: &str = "tools/scripts/worktree/lean-cache-run.sh";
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
            for name in FILES.lines().chain(FROZEN_INPUTS.lines()) {
                let path = package.join(name);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                if let Some(measured) = &measured {
                    fs::copy(measured.join(name), &path).unwrap();
                } else {
                    fs::write(&path, name).unwrap();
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
                "trureturing-report-prepare",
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
        let config = if tool == "http:trureturing-frozen-refresh" {
            host.join("Meta/frozen-refresh")
        } else if tool == "http:trureturing-report-prepare" {
            host.join("Meta/report-prepare")
        } else {
            host.join("custom mise/config")
        };
        assert_eq!(&args[..2], ["-C", config.to_str().unwrap()]);
        env_assert("MISE_CEILING_PATHS", config.parent().unwrap());
        let (pin, executable) = match tool.as_str() {
            "http:trureturing-report-prepare" => ("mise.toml", Some("trureturing-report-prepare")),
            "http:trureturing-frozen-refresh" => ("mise.toml", Some("trureturing-frozen-refresh")),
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
            "trureturing-report-prepare" => {
                if env::var_os("EXPECT_FULL").is_some() {
                    assert_eq!(args, ["--full"]);
                    env_assert("FULL_BUILD", "1");
                    assert!(env::var_os("STRATALINT_LEAN_SCOPE_SELECTOR").is_none());
                } else {
                    assert_eq!(args, ["--targets", "D5.First Reg.Second"]);
                    env_assert(
                        "STRATALINT_LEAN_SCOPE_SELECTOR",
                        "trureturing-scoped-report",
                    );
                }
                assert_eq!(env::current_dir().unwrap(), host());
                let package = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap());
                let expected = env::var_os("EXPECTED_PREPARE_DLL")
                    .map(PathBuf::from)
                    .unwrap_or_else(|| package.join("managed/StrataLint.Lean.dll"));
                env_assert("STRATALINT_LEAN_PRODUCER_DLL", expected);
                let installed = env::var_os("EXPECTED_INSTALLATION").map(PathBuf::from);
                for path in FILES
                    .lines()
                    .chain(FROZEN_INPUTS.lines())
                    .filter(|p| p.starts_with("tools/"))
                {
                    let source = match path {
                        SELECTOR => env::var_os("EXPECTED_SELECTOR_SOURCE"),
                        INVENTORY => env::var_os("EXPECTED_INVENTORY_SOURCE"),
                        _ => None,
                    };
                    let expected = source
                        .map(PathBuf::from)
                        .unwrap_or_else(|| installed.as_ref().unwrap_or(&package).join(path));
                    assert_eq!(
                        fs::read(host().join(path)).unwrap(),
                        fs::read(expected).unwrap(),
                        "{path}"
                    );
                }
                let lock = File::options()
                    .append(true)
                    .open(host().join(CACHE).join("install.lock"))
                    .unwrap();
                assert!(matches!(lock.try_lock(), Err(fs::TryLockError::WouldBlock)));
                process::exit(23);
            }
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

    fn prepare_entry() {
        let f = Fixture::new();
        let pin = f.host.join("Meta/report-prepare");
        fs::create_dir_all(&pin).unwrap();
        fs::write(pin.join("mise.toml"), "prepare pin").unwrap();
        for suffix in [
            vec!["prepare"],
            vec!["prepare", ""],
            vec!["prepare", "one", "two"],
            vec!["prepare-full", "unexpected"],
        ] {
            Fixture::assert_run(f.runtime().args(suffix).output().unwrap(), 2, "--host-root");
        }
        Fixture::assert_run(
            f.runtime()
                .arg("prepare-full")
                .env("FULL_BUILD", "1")
                .env("EXPECT_FULL", "1")
                .env_remove("STRATALINT_LEAN_SCOPE_SELECTOR")
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                .output()
                .unwrap(),
            23,
            "",
        );
        let prepare = || {
            let mut cmd = f.runtime();
            cmd.args(["prepare", "D5.First Reg.Second"]).env(
                "STRATALINT_LEAN_SCOPE_SELECTOR",
                "trureturing-scoped-report",
            );
            cmd
        };
        Fixture::assert_run(
            prepare()
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                .output()
                .unwrap(),
            23,
            "",
        );
        Fixture::assert_run(
            prepare()
                .env("STRATALINT_LEAN_PRODUCER_DLL", "")
                .output()
                .unwrap(),
            23,
            "",
        );
        Fixture::assert_run(
            prepare()
                .env("EXPECTED_PREPARE_DLL", "old")
                .output()
                .unwrap(),
            23,
            "",
        );
    }

    fn copy_installation(root: &Path, host: &Path, dir: &Path, copied: &mut Vec<(PathBuf, u64)>) {
        for child in fs::read_dir(root.join(dir)).unwrap() {
            let child = child.unwrap();
            let path = dir.join(child.file_name());
            let dest = host.join(&path);
            if child.file_type().unwrap().is_dir() {
                fs::create_dir_all(dest).unwrap();
                copy_installation(root, host, &path, copied);
            } else {
                assert!(child.file_type().unwrap().is_file());
                fs::copy(child.path(), &dest).unwrap();
                copied.push((path, fs::metadata(dest).unwrap().ino()));
            }
        }
    }

    fn scoped_prepare_with_declared_release() {
        let f = Fixture::new();
        let profile = f.host.join("Meta/report-prepare");
        fs::create_dir_all(&profile).unwrap();
        fs::write(profile.join("mise.toml"), "prepare pin").unwrap();
        let prepare = || {
            let mut command = f.runtime();
            command
                .args(["prepare", "D5.First Reg.Second"])
                .env(
                    "STRATALINT_LEAN_SCOPE_SELECTOR",
                    "trureturing-scoped-report",
                )
                .env("EXPECTED_PREPARE_DLL", "old");
            command
        };
        let permit = || prepare().output().unwrap();
        let issuer = f.host.join("Meta/tools-release.json");
        let stamp = f.host.join("tools/.release-sha256");
        let digest = "3".repeat(64);
        fs::write(&issuer, format!(r#"{{"sha256":"{digest}"}}"#)).unwrap();

        // A cold standalone installation can stage its own inputs under the shared lock.
        Fixture::assert_run(permit(), 23, "");
        assert!(!stamp.exists());
        Fixture::assert_run(f.invoke(), 1, "aggregate host route");
        Fixture::assert_run(
            f.runtime().arg("prepare-full").output().unwrap(),
            1,
            "aggregate host route",
        );
        Fixture::assert_run(
            f.runtime().arg("frozen-refresh").output().unwrap(),
            1,
            "aggregate host route",
        );

        fs::write(&stamp, format!("{digest}\n")).unwrap();
        Fixture::assert_run(permit(), 23, "");
        fs::write(&stamp, "0".repeat(64)).unwrap();
        Fixture::assert_run(permit(), 1, "does not match");
        fs::write(&stamp, &digest).unwrap();

        for (relative, input, expected) in [
            (
                SELECTOR,
                "COMPILED_JUDGE_TEST_SELECTOR_SOURCE",
                "EXPECTED_SELECTOR_SOURCE",
            ),
            (
                INVENTORY,
                "COMPILED_JUDGE_TEST_INVENTORY_SOURCE",
                "EXPECTED_INVENTORY_SOURCE",
            ),
        ] {
            let Some(source) = env::var_os(input) else {
                continue;
            };
            let path = f.host.join(relative);
            let original = fs::read(&path).unwrap();
            let issued = fs::read(&source).unwrap();
            assert_ne!(issued, original);
            fs::write(&path, &issued).unwrap();
            let ino = fs::metadata(&path).unwrap().ino();
            fs::remove_file(&stamp).unwrap();
            Fixture::assert_run(permit(), 1, "runtime file collision");
            fs::write(&stamp, &digest).unwrap();
            Fixture::assert_run(prepare().env(expected, source).output().unwrap(), 23, "");
            assert_eq!(fs::metadata(&path).unwrap().ino(), ino);
            assert_eq!(fs::read(&path).unwrap(), issued);

            File::options()
                .append(true)
                .open(&path)
                .unwrap()
                .write_all(b" ")
                .unwrap();
            Fixture::assert_run(permit(), 1, "runtime file collision");
            fs::write(&path, issued).unwrap();
            let permissions = fs::metadata(&path).unwrap().permissions();
            fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
            Fixture::assert_run(permit(), 1, "runtime file collision");
            fs::set_permissions(&path, permissions).unwrap();
            fs::write(path, original).unwrap();
        }

        let path = f.host.join("tools/lean-inspector/build_inputs.py");
        let content = fs::read(&path).unwrap();
        fs::write(&path, b"tampered input").unwrap();
        Fixture::assert_run(permit(), 1, "runtime file collision");
        assert_eq!(fs::read(&path).unwrap(), b"tampered input");
        fs::remove_file(&path).unwrap();
        Fixture::assert_run(permit(), 1, "installed report workspace input is missing");
        assert!(!path.exists());

        fs::write(&path, content).unwrap();
        if let Some(root) = env::var_os("COMPILED_JUDGE_TEST_TOOLS_423").map(PathBuf::from) {
            let mut copied = Vec::new();
            copy_installation(&root, &f.host, Path::new("tools"), &mut copied);
            assert_eq!(copied.len(), 1341);
            let sha = "af6b7c40b8c5aa980e52ed4e3a66461e080985f64444d51d146fcc413a459285";
            fs::write(&issuer, format!(r#"{{"sha256":"{sha}"}}"#)).unwrap();
            fs::write(&stamp, sha).unwrap();
            let run = || {
                prepare()
                    .env("EXPECTED_INSTALLATION", &root)
                    .output()
                    .unwrap()
            };
            Fixture::assert_run(run(), 23, "");
            for (name, ino) in copied {
                let src = root.join(&name);
                let dst = f.host.join(&name);
                let meta = fs::metadata(&dst).unwrap();
                assert_eq!(meta.ino(), ino, "{name:?}");
                assert_eq!(meta.mode(), fs::metadata(&src).unwrap().mode(), "{name:?}");
                assert_eq!(fs::read(dst).unwrap(), fs::read(src).unwrap(), "{name:?}");
            }
            for workspace in SPACES {
                assert_eq!(
                    fs::read(f.host.join(workspace).join(".lake/package-overrides.json")).unwrap(),
                    fs::read(f.host.join("Reg/lake-manifest.json")).unwrap()
                );
            }
            let path = f.host.join(FETCH);
            let bytes = fs::read(&path).unwrap();
            let mut changed = bytes.clone();
            changed[0] ^= 1;
            fs::write(&path, changed).unwrap();
            Fixture::assert_run(run(), 1, FETCH);
            fs::write(&path, bytes).unwrap();
            fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
            Fixture::assert_run(run(), 1, FETCH);
            eprintln!(
                "scoped preparation preserved all 1341 Tools #423 files and three Reg overrides"
            );
        }
        fs::remove_file(&issuer).unwrap();
        symlink("missing", &issuer).unwrap();
        Fixture::assert_run(permit(), 1, "aggregate host route");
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
            cold_warm_clean,
            refusals_and_recovery,
            exits_and_shared_snapshot,
            frozen_entry,
            prepare_entry,
            scoped_prepare_with_declared_release,
        ] {
            test();
        }
        io::stdout()
            .write_all(b"compiled judge runtime activation controls passed\n")
            .unwrap();
    }
}
