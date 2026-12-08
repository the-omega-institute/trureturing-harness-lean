#[cfg(verus_keep_ghost)]
use crate::policy::{host_lock_allowed, select, Action, Observed};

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

fn host_lock_expectations() {
    let historical_without_lock = host_lock_allowed(false, false, false);
    let historical_with_lock = host_lock_allowed(false, true, true);
    let standalone_with_lock = host_lock_allowed(true, true, true);
    let standalone_with_link = host_lock_allowed(true, true, false);
    assert(historical_without_lock);
    assert(!historical_with_lock);
    assert(standalone_with_lock);
    assert(!standalone_with_link);
}
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn packager() -> &'static str {
    include_str!("../package.py")
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn document_checker() -> &'static str {
    include_str!("verify-lean-documents.cs")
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
    const CACHE: &str = "build/tools-releases";
    const PROBE: &str = "tools/scripts/worktree/lean-cache-run.sh";
    const REPORT_ENTRIES: [&str; 2] = [
        "tools/lean-inspector/build_inputs.py",
        "tools/scripts/report/lean-report-input.sh",
    ];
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
            for name in FILES.lines() {
                let path = package.join(name);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                if let Some(measured) = &measured {
                    fs::copy(measured.join(name), &path).unwrap();
                } else {
                    fs::write(&path, name).unwrap();
                }
            }
            for name in REPORT_ENTRIES {
                let relative = Path::new("aggregate-tools").join(name);
                let path = package.join(&relative);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                if let Some(measured) = &measured {
                    fs::copy(measured.join(relative), path).unwrap();
                } else {
                    fs::write(path, "aggregate report").unwrap();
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

        fn standalone(&self) -> Command {
            let mut command = self.runtime();
            command.arg("--standalone");
            command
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
        let config = host.join("custom mise/config");
        assert_eq!(&args[..2], ["-C", config.to_str().unwrap()]);
        env_assert("MISE_CEILING_PATHS", config.parent().unwrap());
        let tool = args.last().unwrap();
        let (pin, executable) = match tool.as_str() {
            "http:trureturing-reg-workspace" => {
                ("reg-workspace.toml", Some("trureturing-reg-workspace"))
            }
            "http:trureturing-interface-inventory" => ("reg-interface.toml", None),
            unexpected => panic!("unexpected tool {unexpected}"),
        };
        env_assert("MISE_OVERRIDE_CONFIG_FILENAMES", pin);
        match &args[2..] {
            [install, _] if install == "install" => {
                if env::var_os("INSTALL_FAIL").is_some() {
                    process::exit(53);
                }
            }
            [which, name, flag, _] if which == "which" && flag == "--tool" => {
                if env::var_os("WHICH_FAIL").is_some() {
                    process::exit(54);
                }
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

    fn standalone_with_and_without_lock() {
        let f = Fixture::new();
        let pin = f.host.join("Meta/tools-release.json");
        symlink("missing", &pin).unwrap();
        Fixture::assert_run(
            f.standalone().output().unwrap(),
            1,
            "expected a regular file",
        );
        fs::remove_file(&pin).unwrap();
        fs::write(&pin, "aggregate lock").unwrap();
        Fixture::assert_run(f.invoke(), 1, "use the aggregate host route");
        Fixture::assert_run(f.standalone().output().unwrap(), 0, "");
        assert_eq!(fs::read(&pin).unwrap(), b"aggregate lock");
        for name in REPORT_ENTRIES {
            assert_eq!(
                fs::read(f.host.join(name)).unwrap(),
                fs::read(f.package.join(name)).unwrap()
            );
        }
        fs::remove_file(&pin).unwrap();
        Fixture::assert_run(f.standalone().output().unwrap(), 0, "");
        Fixture::assert_run(f.invoke(), 0, "");
    }

    fn standalone_installed_archive() {
        let f = Fixture::new();
        let pin = f.host.join("Meta/tools-release.json");
        fs::write(&pin, "aggregate lock").unwrap();
        let real_archive = env::var_os("COMPILED_JUDGE_TEST_AGGREGATE").map(PathBuf::from);
        let archive = real_archive.as_ref().unwrap_or(&f.package);
        for name in FILES.lines().filter(|name| name.starts_with("tools/")) {
            let destination = f.host.join(name);
            fs::create_dir_all(destination.parent().unwrap()).unwrap();
            fs::copy(archive.join(name), &destination).unwrap();
        }
        let stamp = f.host.join("tools/.release-sha256");
        fs::write(&stamp, "installed aggregate").unwrap();
        let archive_entries = REPORT_ENTRIES.map(|name| {
            let path = f.host.join(name);
            if real_archive.is_none() {
                fs::write(&path, b"aggregate report").unwrap();
            }
            let bytes = fs::read(&path).unwrap();
            assert_ne!(bytes, fs::read(f.package.join(name)).unwrap());
            let inode = fs::metadata(&path).unwrap().ino();
            (path, bytes, inode)
        });
        let source = f.host.join(PROBE);
        let inode = fs::metadata(&source).unwrap().ino();
        Fixture::assert_run(f.standalone().output().unwrap(), 0, "");
        assert_eq!(fs::metadata(&source).unwrap().ino(), inode);

        let (path, bytes, _) = &archive_entries[0];
        fs::write(path, "modified alternate").unwrap();
        Fixture::assert_run(
            f.standalone().output().unwrap(),
            1,
            "runtime file collision",
        );
        assert_eq!(fs::read(path).unwrap(), b"modified alternate");
        fs::write(path, bytes).unwrap();
        let mode = fs::metadata(path).unwrap().permissions().mode();
        fs::set_permissions(path, fs::Permissions::from_mode(mode ^ 0o100)).unwrap();
        Fixture::assert_run(
            f.standalone().output().unwrap(),
            1,
            "runtime file collision",
        );
        fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();

        fs::remove_file(&source).unwrap();
        Fixture::assert_run(
            f.standalone().output().unwrap(),
            1,
            "restore the installed tools release path",
        );
        assert!(!source.exists());
        fs::write(&source, "local change").unwrap();
        Fixture::assert_run(
            f.standalone().output().unwrap(),
            1,
            "runtime file collision",
        );
        assert_eq!(fs::read(&source).unwrap(), b"local change");
        fs::copy(archive.join(PROBE), &source).unwrap();
        Fixture::assert_run(f.standalone().output().unwrap(), 0, "");

        fs::remove_file(&pin).unwrap();
        Fixture::assert_run(f.standalone().output().unwrap(), 0, "");
        Fixture::assert_run(f.invoke(), 1, "runtime file collision");
        for (path, bytes, inode) in archive_entries {
            assert_eq!(fs::read(&path).unwrap(), bytes);
            assert_eq!(fs::metadata(&path).unwrap().ino(), inode);
        }
    }

    fn standalone_dependency_exits() {
        let f = Fixture::new();
        fs::write(f.host.join("Meta/tools-release.json"), "aggregate lock").unwrap();
        for (flag, status) in [
            ("INSTALL_FAIL", 53),
            ("WHICH_FAIL", 54),
            ("PREPARE_FAIL", 56),
        ] {
            Fixture::assert_run(
                f.standalone().env(flag, "1").output().unwrap(),
                1,
                &format!("exit status: {status}"),
            );
            assert!(!f.host.join("tools").exists());
        }
        Fixture::assert_run(
            f.standalone().env("DRIVER_STATUS", "41").output().unwrap(),
            41,
            "driver diagnostic",
        );
        Fixture::assert_run(f.standalone().output().unwrap(), 0, "");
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

    fn exits_and_shared_snapshot() {
        let f = Fixture::new();
        Fixture::assert_run(
            f.runtime().env("DRIVER_STATUS", "41").output().unwrap(),
            41,
            "driver diagnostic",
        );
        Fixture::assert_run(f.runtime().env("TERMINATE", "1").output().unwrap(), 143, "");

        fs::write(f.host.join("Meta/tools-release.json"), "aggregate lock").unwrap();
        let mut runtime = f
            .standalone()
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
        Fixture::assert_run(f.standalone().output().unwrap(), 0, "");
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
        Fixture::assert_run(f.standalone().output().unwrap(), 0, "");

        fs::remove_file(f.bin.join(DRIVER)).unwrap();
        Fixture::assert_run(f.standalone().output().unwrap(), 127, DRIVER);
        fs::write(f.bin.join(DRIVER), "unexecutable").unwrap();
        Fixture::assert_run(f.standalone().output().unwrap(), 126, DRIVER);
    }

    fn check_published_documents() {
        let Some(source) = env::var_os("COMPILED_JUDGE_TEST_SOURCE") else {
            return;
        };
        let managed =
            PathBuf::from(env::var_os("COMPILED_JUDGE_TEST_PAYLOAD").unwrap()).join("managed");
        let scratch = tempfile::tempdir().unwrap();
        let check = scratch.path().join("verify-lean-documents.cs");
        fs::write(&check, super::document_checker()).unwrap();
        for component in ["StrataLint.Lean", "StrataLint.Engine", "Trureturing.Truth"] {
            let status = Command::new("dotnet")
                .args(["run", "--file"])
                .arg(&check)
                .arg("--")
                .arg(&source)
                .arg(&managed)
                .arg(component)
                .status()
                .unwrap();
            assert!(status.success(), "{component} compiler documents: {status}");
        }
    }

    pub fn run() {
        let invoked = env::args_os().next().unwrap();
        let name = Path::new(&invoked).file_name().unwrap().to_str().unwrap();
        if env::var_os("FAKE_HOST").is_some() {
            mock(name);
            return;
        }
        check_published_documents();
        for test in [
            packed_layout,
            cold_warm_clean,
            standalone_with_and_without_lock,
            standalone_installed_archive,
            standalone_dependency_exits,
            refusals_and_recovery,
            exits_and_shared_snapshot,
        ] {
            test();
        }
        io::stdout()
            .write_all(b"compiled judge runtime activation controls passed\n")
            .unwrap();
    }
}
