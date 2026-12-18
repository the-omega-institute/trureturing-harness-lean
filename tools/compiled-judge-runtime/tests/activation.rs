#[cfg(verus_keep_ghost)]
use crate::policy::{select, supply_report_input, Action, Observed};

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

fn report_input_expectations() {
    let absent = supply_report_input(false, false, false);
    assert(absent);
    let occupied = supply_report_input(true, false, false);
    assert(!occupied);
    let indexed = supply_report_input(false, true, false);
    assert(!indexed);
    let deleted = supply_report_input(false, false, true);
    assert(!deleted);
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
    const PROGRAM_INPUTS: &str = include_str!("../program-inputs.txt");
    const PROGRAM_OUTPUT: &str = "tools/lean-inspector-reg/.lake/build/lib/lean/D5Checks/A.olean";
    const CACHE: &str = "build/tools-releases";
    const PROBE: &str = "tools/scripts/worktree/lean-cache-run.sh";
    const HOST_VERIFIER: &str = "tools/scripts/report/lean-report-input.sh";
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
                .chain(PROGRAM_INPUTS.lines())
            {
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
                "trureturing-lean-report",
                "git",
                "mise",
                "trureturing-reg-workspace",
                DRIVER,
                "trureturing-lean-slot",
                "trureturing-report-prepare",
                "program-control",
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
        } else if tool == "http:trureturing-lean-slot" {
            host.join("Meta/lean-report-slot")
        } else if tool == "http:trureturing-report-prepare" {
            host.join("Meta/report-prepare")
        } else if tool == "http:trureturing-lean-report" {
            host.join("Meta/scoped-report-verifier")
        } else {
            host.join("custom mise/config")
        };
        assert_eq!(&args[..2], ["-C", config.to_str().unwrap()]);
        env_assert("MISE_CEILING_PATHS", config.parent().unwrap());
        let (pin, executable) = match tool.as_str() {
            "http:trureturing-lean-slot" => ("mise.toml", Some("trureturing-lean-slot")),
            "http:trureturing-report-prepare" => ("mise.toml", Some("trureturing-report-prepare")),
            "http:trureturing-lean-report" => ("mise.toml", Some("trureturing-lean-report")),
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
            "program-control" => {
                let root = host();
                let package = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap());
                assert_eq!(env::current_dir().unwrap(), root);
                env_assert("FULL_BUILD", "0");
                for source in PROGRAM_INPUTS.lines() {
                    assert_eq!(
                        fs::read(root.join(source)).unwrap(),
                        fs::read(package.join(source)).unwrap()
                    );
                }
                let path = root.join(PROGRAM_OUTPUT);
                if args.get(1).map(String::as_str) == Some("-d") {
                    assert_eq!(
                        args,
                        [
                            "lake",
                            "-d",
                            "tools/lean-inspector-reg",
                            "build",
                            "+DependencyReadoutMain",
                            "+D5Checks.A"
                        ]
                    );
                    env_assert(
                        "STRATALINT_LEAN_PRODUCER_DLL",
                        package.join("managed/StrataLint.Lean.dll"),
                    );
                    fs::create_dir_all(path.parent().unwrap()).unwrap();
                    fs::write(path, "compiled program").unwrap();
                } else {
                    assert_eq!(args, ["lake", "test", "--", "D5Checks.A"]);
                    env_assert("STRATALINT_LEAN_PRODUCER_DLL", "selected producer");
                    assert_eq!(fs::read(path).unwrap(), b"compiled program");
                    process::exit(29);
                }
            }
            "trureturing-lean-report" | "lean-report-input.sh" => {
                env_assert("LC_ALL", "C");
                env_assert("PYTHONDONTWRITEBYTECODE", "1");
                let host = host();
                let report = host.join("result folder/report.json");
                let aggregate = name == "lean-report-input.sh";
                assert_eq!(
                    args,
                    [
                        if aggregate { "verify-scoped" } else { "verify" },
                        "--repository",
                        host.to_str().unwrap(),
                        "--report",
                        report.to_str().unwrap(),
                        "--targets",
                        "D5.First Reg.Second"
                    ]
                );
                assert_eq!(env::current_dir().unwrap(), host);
                if aggregate {
                    assert_eq!(env::var_os("STRATALINT_LEAN_PRODUCER_DLL"), None);
                    assert_eq!(env::var_os("TRURETURING_REG_MANIFEST"), None);
                    assert!(!host.join(CACHE).exists());
                    assert!(FILES
                        .lines()
                        .chain(FROZEN_INPUTS.lines())
                        .all(|name| name == HOST_VERIFIER || !host.join(name).exists()));
                    if env::var_os("REJECT_REPORT").is_some() {
                        eprintln!("aggregate verifier rejected report");
                        process::exit(37);
                    }
                    println!("aggregate verifier accepted report");
                    return;
                }
                let bin = PathBuf::from(env::var_os("FAKE_BIN").unwrap());
                let package = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap());
                env_assert(
                    "STRATALINT_LEAN_PRODUCER_DLL",
                    package.join("managed/StrataLint.Lean.dll"),
                );
                env_assert(
                    "TRURETURING_REG_MANIFEST",
                    bin.join("trureturing-reg-manifest"),
                );
                env_assert(
                    "TRURETURING_INTERFACE_INVENTORY",
                    bin.join("trureturing-interface-inventory"),
                );
                for name in FROZEN_INPUTS.lines() {
                    assert_eq!(
                        fs::read(host.join(name)).unwrap(),
                        fs::read(package.join(name)).unwrap()
                    );
                }
                let lock = File::options()
                    .append(true)
                    .open(host.join(CACHE).join("install.lock"))
                    .unwrap();
                assert!(matches!(lock.try_lock(), Err(fs::TryLockError::WouldBlock)));
                eprintln!("scoped verification control");
                process::exit(37);
            }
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
            "trureturing-lean-slot" => {
                assert_eq!(env::current_dir().unwrap(), host());
                let mut expected = vec![
                    "run",
                    "tools/scripts/report/report-supervisor.sh",
                    "--role",
                    "lean-producer",
                    "--lean-slot",
                    "--",
                ];
                match env::var("STRATALINT_SCOPED_REPORT_DRIVER").as_deref() {
                    Ok(_) => {
                        expected.extend(["python3", "-B", "tools/lean-inspector/scoped.py"]);
                    }
                    _ => expected.push("trureturing-lean-report"),
                }
                expected.extend([
                    "produce",
                    "--repository",
                    ".",
                    "--targets",
                    "D5.First Reg.Second",
                    "--report",
                    "result folder/report.json",
                    "--log-dir",
                    "result folder/logs",
                ]);
                assert_eq!(args, expected);
                let package = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap());
                env_assert(
                    "STRATALINT_LEAN_PRODUCER_DLL",
                    package.join("managed/StrataLint.Lean.dll"),
                );
                let writer = File::options()
                    .append(true)
                    .open(host().join(CACHE).join("install.lock"))
                    .unwrap();
                assert!(matches!(
                    writer.try_lock(),
                    Err(fs::TryLockError::WouldBlock)
                ));
                process::exit(19);
            }
            "trureturing-report-prepare" => {
                if env::var_os("EXPECT_PROGRAM").is_some() {
                    assert_eq!(
                        fs::read(host().join(PROGRAM_OUTPUT)).unwrap(),
                        b"compiled program"
                    );
                }
                assert_eq!(args, ["--targets", "D5.First Reg.Second"]);
                assert_eq!(env::current_dir().unwrap(), host());
                let package = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap());
                let expected = env::var_os("EXPECTED_PREPARE_DLL")
                    .map(PathBuf::from)
                    .unwrap_or_else(|| package.join("managed/StrataLint.Lean.dll"));
                env_assert("STRATALINT_LEAN_PRODUCER_DLL", expected);
                env_assert(
                    "STRATALINT_LEAN_SCOPE_SELECTOR",
                    "trureturing-scoped-report",
                );
                for path in FROZEN_INPUTS.lines() {
                    assert_eq!(
                        fs::read(host().join(path)).unwrap(),
                        fs::read(package.join(path)).unwrap()
                    );
                }
                let lock = File::options()
                    .append(true)
                    .open(host().join(CACHE).join("install.lock"))
                    .unwrap();
                assert!(matches!(lock.try_lock(), Err(fs::TryLockError::WouldBlock)));
                if env::var_os("FAKE_LAKE_OUTPUT").is_some() {
                    let output = host().join(SPACES[0]).join(".lake/build");
                    fs::create_dir_all(&output).unwrap();
                    fs::write(output.join("prepared"), "initialized").unwrap();
                    let nested = Command::new(package.join(RUNTIME))
                        .arg("--host-root")
                        .arg(host())
                        .args(["prepare", "D5.First Reg.Second"])
                        .env("TRURETURING_TEMPORARY_REPORT_WORKSPACE", "1")
                        .env_remove("FAKE_LAKE_OUTPUT")
                        .env(CONFIG, "custom mise/config")
                        .output()
                        .unwrap();
                    Fixture::assert_run(nested, 23, "");
                    assert!(host().join(PROBE).is_file());
                }
                if env::var_os("FAKE_ADDED_FILE").is_some() {
                    fs::write(host().join("tools/notes"), "keep").unwrap();
                }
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

    fn report_entry() {
        let f = Fixture::new();
        let slot = f.host.join("Meta/lean-report-slot");
        fs::create_dir_all(&slot).unwrap();
        fs::write(slot.join("mise.toml"), "slot pin").unwrap();
        for driver in [
            None,
            Some("lake"),
            Some("direct"),
            Some(""),
            Some("unknown"),
        ] {
            let mut report = f.runtime();
            report.env_remove("STRATALINT_SCOPED_REPORT_DRIVER");
            if let Some(driver) = driver {
                report.env("STRATALINT_SCOPED_REPORT_DRIVER", driver);
            }
            Fixture::assert_run(
                report
                    .args(["report", "D5.First Reg.Second"])
                    .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                    .env("LEAN_REPORT", "result folder/report.json")
                    .env("STRATALINT_LEAN_REPORT_LOG_DIR", "result folder/logs")
                    .output()
                    .unwrap(),
                19,
                "",
            );
        }
        Fixture::assert_run(
            f.runtime().arg("report").output().unwrap(),
            2,
            "--host-root",
        );
    }

    fn validate_inputs_entry() {
        let f = Fixture::new();
        let validate = |args: &[&str]| {
            f.runtime()
                .env("PATH", env::var_os("PATH").unwrap())
                .arg("validate-inputs")
                .args(args)
                .output()
                .unwrap()
        };
        let execute = || validate(&[]);
        let git = |args: &[&str]| {
            assert!(Command::new("git")
                .arg("-C")
                .arg(&f.host)
                .args(args)
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .env_remove("GIT_INDEX_FILE")
                .status()
                .unwrap()
                .success());
        };
        git(&["init", "--quiet"]);
        let manifest = f.host.join("lean-report-inputs.json");
        let declaration = r#"{
            "schema_version": 1,
            "report_modules": {"include": [{"pattern":"D5/*.lean","optional":false}],"exclude":[]},
            "config_inputs": {"include": [{"pattern":"lean-toolchain","optional":false}],"exclude":[]},
            "inspector_sources": {"include": [{"pattern":"tools/lean-inspector-interface/**/*.lean","optional":false}],"exclude":[]},
            "producer_scopes": {
                "lean-report": {"include":[{"pattern":"lean-report-inputs.json","optional":false},
                    {"pattern":"tools/scripts/report/lean-report-selection.py","optional":false},
                    {"pattern":"tools/lean-inspector-interface/lakefile.toml","optional":false}],"exclude":[]},
                "scribe-content": {"include":[],"exclude":[]}
            }
        }"#;
        fs::write(&manifest, declaration).unwrap();
        if env::var_os("COMPILED_JUDGE_TEST_PAYLOAD").is_none() {
            // Synthetic file contents cannot authenticate the pinned selector.
            Fixture::assert_run(execute(), 1, "differ from the released source");
            return;
        }
        let clean = execute();
        assert!(
            clean.stdout.is_empty() && clean.stderr.is_empty(),
            "{clean:?}"
        );
        Fixture::assert_run(clean, 0, "");
        assert!(!f.host.join("tools").exists() && !f.host.join(CACHE).exists());
        let modules = validate(&["--modules-json"]);
        assert_eq!(
            modules.stdout,
            b"{\"D5.untracked\": \"D5/untracked.lean\"}\n"
        );
        assert!(modules.stderr.is_empty());
        Fixture::assert_run(modules, 0, "");
        Fixture::assert_run(validate(&["--modules-json", "extra"]), 2, "--host-root");
        Fixture::assert_run(validate(&["--unknown"]), 2, "--host-root");

        let extra = f.host.join("D5/Extra.lean");
        fs::write(&extra, "").unwrap();
        git(&["add", "--", "D5/Extra.lean"]);
        fs::remove_file(extra).unwrap();
        let missing = validate(&["--modules-json"]);
        assert!(missing.stdout.is_empty());
        Fixture::assert_run(missing, 2, "indexed report source is missing");
        git(&["rm", "-qf", "--cached", "--", "D5/Extra.lean"]);

        let pruned = declaration.replace(
            r#""pattern":"D5/*.lean","optional":false}],"exclude":[]"#,
            r#""pattern":"D5/**/*.lean","optional":false}],"exclude":["D5/*/*"]"#,
        );
        fs::write(&manifest, pruned).unwrap();
        let nested = "D5/Excluded/Nested/Example.lean";
        fs::create_dir_all(f.host.join("D5/Excluded/Nested")).unwrap();
        fs::write(f.host.join(nested), "").unwrap();
        git(&["add", "--", nested]);
        let inventory = validate(&["--modules-json"]);
        assert_eq!(
            inventory.stdout,
            b"{\"D5.untracked\": \"D5/untracked.lean\"}\n"
        );
        Fixture::assert_run(inventory, 0, "");
        fs::write(f.host.join("D5/Extra.lean"), "").unwrap();
        git(&["add", "--", "D5/Extra.lean"]);
        fs::remove_file(f.host.join("D5/Extra.lean")).unwrap();
        Fixture::assert_run(
            validate(&["--modules-json"]),
            2,
            "D5/Extra.lean: indexed report source is missing",
        );
        git(&["rm", "-qf", "--cached", "--", nested, "D5/Extra.lean"]);
        fs::remove_file(f.host.join(nested)).unwrap();
        fs::write(&manifest, declaration).unwrap();

        let malformed = f.host.join("D5/Malformed..lean");
        fs::write(&malformed, "").unwrap();
        let invalid = validate(&["--modules-json"]);
        assert!(invalid.stdout.is_empty());
        Fixture::assert_run(invalid, 2, "module name has an empty component");
        fs::remove_file(malformed).unwrap();

        let borrowed = declaration.replace("D5/*.lean", "tools/lean-inspector-interface/**/*.lean");
        fs::write(&manifest, borrowed).unwrap();
        let rejected = validate(&["--modules-json"]);
        assert!(rejected.stdout.is_empty());
        Fixture::assert_run(rejected, 2, "required registered file is absent");
        fs::write(&manifest, declaration).unwrap();
        let pattern = "tools/lean-inspector-interface/**/*.lean";
        let excluded = declaration.replace(
            &format!(r#""pattern":"{pattern}","optional":false}}],"exclude":[]"#),
            &format!(r#""pattern":"{pattern}","optional":false}}],"exclude":["{pattern}"]"#),
        );
        fs::write(&manifest, excluded).unwrap();
        Fixture::assert_run(
            execute(),
            2,
            "required registration has no files after exclusions",
        );
        fs::write(&manifest, declaration).unwrap();
        fs::remove_file(f.host.join("lean-toolchain")).unwrap();
        Fixture::assert_run(execute(), 2, "lean-toolchain: required registration");
        fs::write(f.host.join("lean-toolchain"), "current host pin").unwrap();

        let name = "tools/lean-inspector-interface/lakefile.toml";
        let live = f.host.join(name);
        fs::create_dir_all(live.parent().unwrap()).unwrap();
        fs::write(&live, "host lakefile").unwrap();
        Fixture::assert_run(execute(), 0, "");
        assert_eq!(fs::read(&live).unwrap(), b"host lakefile");
        git(&["add", "--", name]);
        fs::remove_file(&live).unwrap();
        Fixture::assert_run(execute(), 2, "lakefile.toml: required registration");
        git(&[
            "-c",
            "user.name=fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "--quiet",
            "-m",
            "Track the host input",
        ]);
        git(&["add", "-u", "--", name]);
        Fixture::assert_run(execute(), 2, "lakefile.toml: required registration");
        fs::write(f.package.join(name), "changed release member").unwrap();
        Fixture::assert_run(execute(), 1, "differ from the released source");
    }

    fn verify_scoped_entry() {
        let f = Fixture::new();
        for suffix in [
            vec!["verify-scoped"],
            vec!["verify-scoped", "report"],
            vec!["verify-scoped", "", "D5.First"],
            vec!["verify-scoped", "report", ""],
            vec!["verify-scoped", "relative.json", "D5.First"],
            vec!["verify-scoped", "/result.json", " \t\n\x0b"],
            vec!["verify-scoped", "report", "D5.First", "Reg.Second"],
        ] {
            Fixture::assert_run(f.runtime().args(suffix).output().unwrap(), 2, "--host-root");
        }
        let call = || {
            f.runtime()
                .arg("verify-scoped")
                .arg(f.host.join("result folder/report.json"))
                .arg("D5.First Reg.Second")
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                .output()
                .unwrap()
        };
        let pin = f.host.join("Meta/scoped-report-verifier");
        fs::create_dir_all(&pin).unwrap();
        Fixture::assert_run(call(), 1, "mise.toml");
        fs::write(pin.join("mise.toml"), "verifier pin").unwrap();
        Fixture::assert_run(call(), 37, "scoped verification control");
    }

    fn verify_scoped_aggregate_entry() {
        let f = Fixture::new();
        fs::write(f.host.join("Meta/tools-release.json"), "{}").unwrap();
        fs::remove_dir_all(f.host.join("custom mise/config")).unwrap();
        let verifier = f.host.join(HOST_VERIFIER);
        fs::create_dir_all(verifier.parent().unwrap()).unwrap();
        symlink(env::current_exe().unwrap(), &verifier).unwrap();

        let call = || {
            let mut cmd = f.runtime();
            cmd.arg("verify-scoped")
                .arg(f.host.join("result folder/report.json"))
                .arg("D5.First Reg.Second")
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL");
            cmd
        };
        let accepted = call().output().unwrap();
        assert_eq!(
            accepted.stdout,
            b"aggregate verifier accepted report\n",
            "{}",
            String::from_utf8_lossy(&accepted.stderr)
        );
        Fixture::assert_run(accepted, 0, "");
        Fixture::assert_run(
            call().env("REJECT_REPORT", "1").output().unwrap(),
            37,
            "aggregate verifier rejected report",
        );
        Fixture::assert_run(
            f.runtime()
                .args(["verify-scoped", "relative.json", "D5.First"])
                .output()
                .unwrap(),
            2,
            "--host-root",
        );
        Fixture::assert_run(f.invoke(), 1, "Meta/tools-release.json is present");
        assert!(!f.host.join(CACHE).exists());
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
        ] {
            Fixture::assert_run(f.runtime().args(suffix).output().unwrap(), 2, "--host-root");
        }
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

    fn temporary_programs() {
        let f = Fixture::new();
        fs::write(
            f.package.join(PROBE),
            r#"exec "$FAKE_BIN/program-control" "$@""#,
        )
        .unwrap();
        let run = || {
            let mut cmd = f.runtime();
            cmd.env("TRURETURING_TEMPORARY_REPORT_WORKSPACE", "1")
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL");
            cmd
        };
        for args in [
            vec!["build-programs"],
            vec!["build-programs", "A", "B", ""],
            vec!["test-programs", "--help"],
            vec!["test-programs", "A..B"],
        ] {
            Fixture::assert_run(run().args(args).output().unwrap(), 2, "--host-root");
        }
        let build = || {
            run()
                .args(["build-programs", "DependencyReadoutMain", "D5Checks.A"])
                .output()
                .unwrap()
        };
        let pin = f.host.join("Meta/tools-release.json");
        fs::write(&pin, "{}").unwrap();
        Fixture::assert_run(build(), 1, "aggregate host");
        fs::remove_file(pin).unwrap();
        let tools = f.host.join("tools");
        Fixture::assert_run(build(), 0, "");
        assert!(!tools.try_exists().unwrap());
        Fixture::assert_run(
            run()
                .args(["test-programs", "D5Checks.A"])
                .env("STRATALINT_LEAN_PRODUCER_DLL", "selected producer")
                .output()
                .unwrap(),
            29,
            "",
        );
        assert!(!tools.try_exists().unwrap());
        let profile = f.host.join("Meta/report-prepare");
        fs::create_dir_all(&profile).unwrap();
        fs::write(profile.join("mise.toml"), "pin").unwrap();
        Fixture::assert_run(
            run()
                .args(["prepare", "D5.First Reg.Second"])
                .env(
                    "STRATALINT_LEAN_SCOPE_SELECTOR",
                    "trureturing-scoped-report",
                )
                .env("EXPECT_PROGRAM", "1")
                .output()
                .unwrap(),
            23,
            "",
        );
        assert!(!tools.try_exists().unwrap());
        let input = f
            .host
            .join(CACHE)
            .join("scoped-report")
            .join(PROGRAM_INPUTS.lines().next().unwrap());
        fs::write(input, "modified").unwrap();
        Fixture::assert_run(build(), 1, "collision");
        assert_eq!(
            fs::read(f.host.join(PROGRAM_INPUTS.lines().next().unwrap())).unwrap(),
            b"modified"
        );
    }

    fn temporary_reports() {
        const OPT: &str = "TRURETURING_TEMPORARY_REPORT_WORKSPACE";
        let f = Fixture::new();
        for name in [
            "report-prepare",
            "lean-report-slot",
            "scoped-report-verifier",
        ] {
            let profile = f.host.join("Meta").join(name);
            fs::create_dir_all(&profile).unwrap();
            fs::write(profile.join("mise.toml"), "pin").unwrap();
        }
        let roots = "D5.First Reg.Second";
        let tools = f.host.join("tools");
        let scoped = || {
            let mut cmd = f.runtime();
            cmd.env(OPT, "1").env_remove("STRATALINT_LEAN_PRODUCER_DLL");
            cmd
        };
        let prepare = || {
            let mut cmd = scoped();
            cmd.args(["prepare", roots]).env(
                "STRATALINT_LEAN_SCOPE_SELECTOR",
                "trureturing-scoped-report",
            );
            cmd
        };
        Fixture::assert_run(
            prepare().env("FAKE_LAKE_OUTPUT", "1").output().unwrap(),
            23,
            "",
        );
        assert!(!tools.try_exists().unwrap(), "prepare left a tools overlay");
        Fixture::assert_run(
            scoped()
                .args(["report", roots])
                .env("LEAN_REPORT", "result folder/report.json")
                .env("STRATALINT_LEAN_REPORT_LOG_DIR", "result folder/logs")
                .output()
                .unwrap(),
            19,
            "",
        );
        assert!(!tools.try_exists().unwrap(), "report left a tools overlay");
        Fixture::assert_run(
            scoped()
                .arg("verify-scoped")
                .arg(f.host.join("result folder/report.json"))
                .arg(roots)
                .output()
                .unwrap(),
            37,
            "scoped verification control",
        );
        assert!(
            !tools.try_exists().unwrap(),
            "verify-scoped left a tools overlay"
        );
        let saved = f
            .host
            .join(CACHE)
            .join("scoped-report/tools/lean-inspector/.lake/build/prepared");
        assert_eq!(fs::read_to_string(&saved).unwrap(), "initialized");

        symlink("missing", &tools).unwrap();
        Fixture::assert_run(prepare().output().unwrap(), 1, "directory");
        assert_eq!(fs::read_link(&tools).unwrap(), Path::new("missing"));
        fs::remove_file(&tools).unwrap();
        Fixture::assert_run(
            prepare().env("FAKE_ADDED_FILE", "1").output().unwrap(),
            1,
            "notes",
        );
        let note = tools.join("notes");
        assert_eq!(fs::read_to_string(&note).unwrap(), "keep");
        Fixture::assert_run(prepare().output().unwrap(), 23, "");
        assert_eq!(fs::read_to_string(note).unwrap(), "keep");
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
            temporary_reports,
            temporary_programs,
            report_entry,
            verify_scoped_entry,
            verify_scoped_aggregate_entry,
            validate_inputs_entry,
        ] {
            test();
        }
        io::stdout()
            .write_all(b"compiled judge runtime activation controls passed\n")
            .unwrap();
    }
}
