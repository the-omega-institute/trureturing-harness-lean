#[cfg(verus_keep_ghost)]
use crate::workspace::{select, Action, Observed};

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
fn report_bootstrap() -> &'static str {
    include_str!("../restore_pr_reports.py")
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn release_service() -> &'static str {
    include_str!("../../../tests/fixtures/lean_release_test_service.py")
}

#[cfg(not(verus_keep_ghost))]
#[path = "../src/lake/inputs.rs"]
mod lake_inputs;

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
    const JUDGE_TARGETS: [&str; 4] = [
        "regInspector/LeanInformationAuditRegTests",
        "regInspector/compiledJudgeTests",
        "leanInspector/reportInspector",
        "leanInspector/inputDiscovery",
    ];
    const JUDGE_LIBRARY: &str = ".lake/build/lean-inspector/reg/lib/lean";
    const JUDGE_PROGRAM: &str = ".lake/build/lean-inspector/reg/bin/compiledJudgeTests";
    const CONFIG: &str = "TRURETURING_REG_CONFIG_DIR";
    const FILES: &str = include_str!("../runtime-files.txt");
    const ARCHIVE_INPUTS: &str = include_str!("../archive-inputs.txt");
    const FROZEN_INPUTS: &str = include_str!("../frozen-inputs.txt");
    const CACHE: &str = "build/tools-releases";
    const PROBE: &str = "tools/scripts/worktree/lean-cache-run.sh";
    const GIT_ADAPTER: &str = "tools/scripts/worktree/lean-git/git";
    const PR_RESTORE: &str = "pr-report-readers/restore_pr_reports.py";
    const PR_FACETS: &str = "pr-report-readers/lean_generation_facets.py";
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
            Self::with_package(Self::general_package)
        }

        fn with_package(install: fn(&Path)) -> Self {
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
                package.clone(),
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
            install(&package);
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

        fn general_package(package: &Path) {
            fs::create_dir_all(package.join("managed")).unwrap();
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
                .chain([PR_RESTORE, PR_FACETS])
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
        }

        fn lake_package(package: &Path) {
            let names = crate::lake_inputs::manifest(false);
            if let Some(issued) = env::var_os("LAKE_TEST_PAYLOAD").map(PathBuf::from) {
                assert!(!issued.join("managed").exists());
                assert!(!issued.join("tools/scripts").exists());
                assert_eq!(
                    fs::read(issued.join("runtime-files.txt")).unwrap(),
                    names.as_bytes()
                );
                for name in names.lines().chain(["runtime-files.txt", RUNTIME]) {
                    let dst = package.join(name);
                    fs::create_dir_all(dst.parent().unwrap()).unwrap();
                    fs::copy(issued.join(name), dst).unwrap();
                }
            } else {
                fs::write(package.join("runtime-files.txt"), &names).unwrap();
                for name in names.lines() {
                    let dst = package.join(name);
                    fs::create_dir_all(dst.parent().unwrap()).unwrap();
                    fs::write(dst, name).unwrap();
                }
                fs::copy(
                    env!("CARGO_BIN_EXE_trureturing-compiled-judge-runtime"),
                    package.join(RUNTIME),
                )
                .unwrap();
            }
        }

        fn judge() -> Self {
            let f = Self::with_package(Self::lake_package);
            let profile = f.host.join("Meta/lean-build-workspace");
            fs::create_dir(&profile).unwrap();
            fs::write(profile.join("mise.toml"), "planner pin").unwrap();
            fs::remove_file(f.bin.join("make")).unwrap();
            symlink(env::current_exe().unwrap(), f.bin.join("lake")).unwrap();
            f
        }

        fn runtime(&self) -> Command {
            self.launcher(&self.package.join(RUNTIME))
        }

        fn launcher(&self, program: &Path) -> Command {
            let mut command = Command::new(program);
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
            "http:trureturing-lake-build-plan" => host.join("Meta/lean-build-workspace"),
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
                if name == "trureturing-reg-manifest" && host.join(name).is_file() {
                    println!("{}", host.join(name).display());
                    return;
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
        if env::var_os("BLOCK_PREPARE").is_some() {
            fs::write(host().join("preparing"), "").unwrap();
            std::thread::sleep(std::time::Duration::from_secs(5));
            fs::write(host().join("late output"), "").unwrap();
        }
        let staging = Path::new(&args[2]);
        if staging.parent() == Some(host().as_path()) {
            assert!(staging
                .file_name()
                .unwrap()
                .to_string_lossy()
                .starts_with(".lean-build-"));
        } else {
            assert!(staging.starts_with(host().join(CACHE)));
        }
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
        if env::var_os("GITHUB_ACTIONS").is_some() {
            if env::var_os("CI_PINS").is_some() {
                println!(
                    "{}",
                    serde_json::json!({
                        "omegamath": "b".repeat(40), "leanInspectorInterface": "c".repeat(40)
                    })
                );
            } else {
                println!("{{}}");
            }
        }
        if env::var_os("CHECK_REPORT_STAGE").is_some() {
            let stage = staging.parent().unwrap();
            assert!(stage
                .file_name()
                .unwrap()
                .to_str()
                .unwrap()
                .starts_with(".compile-layer-workspace-"));
            let bin = PathBuf::from(env::var_os("FAKE_BIN").unwrap());
            env_assert(CONFIG, host().join("custom mise/config"));
            env_assert(
                "TRURETURING_INTERFACE_INVENTORY",
                bin.join("trureturing-interface-inventory"),
            );
            env_assert(
                "TRURETURING_REG_MANIFEST",
                bin.join("trureturing-reg-manifest"),
            );
            for name in RECOVERY.lines() {
                assert!(stage.join(name).is_file(), "{name}");
            }
            let interface = FILES.lines().filter(|s| {
                s.starts_with("tools/lean-inspector-interface/") && s.ends_with(".lean")
            });
            for name in [PROBE, GIT_ADAPTER, ROOTS, NATIVE, UTILITY]
                .into_iter()
                .chain(interface)
                .chain(FROZEN_INPUTS.lines())
            {
                assert!(!stage.join(name).exists(), "{name}");
            }
            if env::var_os("ADD_ISSUER").is_some() {
                fs::write(host().join("Meta/tools-release.json"), "{}").unwrap();
            }
            if env::var_os("CHANGE_STAGE").is_some() {
                fs::write(
                    staging.join("lean-inspector/lake-manifest.json"),
                    "Reg replacement",
                )
                .unwrap();
            }
            println!("Reg output must not reach the caller");
        }
    }

    fn record_judge_stage(name: &str) {
        let root = host();
        assert_eq!(env::current_dir().unwrap(), root);
        env_assert("PWD", &root);
        for key in [
            "LEAN_PATH",
            "LEAN_SRC_PATH",
            "STRATALINT_NATIVE_SOURCE_ROOT",
            "_TRURETURING_COMPILED_JUDGE_MAKE_ROOT",
            "_TRURETURING_COMPILED_JUDGE_MAKE_PATH",
        ] {
            assert_eq!(env::var_os(key), None, "{key}");
        }
        for path in [root.clone(), root.join(CACHE).join("install.lock")] {
            assert!(matches!(
                File::open(path).unwrap().try_lock(),
                Err(fs::TryLockError::WouldBlock)
            ));
        }
        let mut order = File::options()
            .append(true)
            .create(true)
            .open(root.join("judge-order"))
            .unwrap();
        writeln!(order, "{name}").unwrap();
    }

    fn assert_writer(root: &Path, bin: &Path, private: &Path) {
        assert!(private.starts_with(root.join(CACHE)));
        assert_eq!(
            fs::read_link(private.join("python3")).unwrap(),
            Path::new(DRIVER)
        );
        assert_eq!(
            fs::read_link(private.join(DRIVER)).unwrap(),
            bin.join(DRIVER)
        );
    }

    fn judge_lake(args: &[String]) {
        let root = host();
        assert_eq!(args[0], "-d");
        assert_eq!(Path::new(&args[1]), root.join("tools/lean-inspector-reg"));
        env_assert("FULL_BUILD", "0");
        assert!(env::var_os("TRURETURING_JUDGE_CHECKOUT_FD").is_none());
        let program = root.join(JUDGE_PROGRAM);
        let source = fs::read(root.join("D5/untracked.lean")).unwrap();
        let failure = env::var("JUDGE_FAILURE").unwrap_or_default();
        match args[2].as_str() {
            "build" => {
                record_judge_stage("build");
                assert_eq!(args[3..], JUDGE_TARGETS);
                if failure == "build" {
                    process::exit(42);
                }
                if failure == "missing" {
                    return;
                }
                fs::create_dir_all(program.parent().unwrap()).unwrap();
                if failure == "symlink" {
                    symlink(root.join("D5/untracked.lean"), program).unwrap();
                } else {
                    let lib = root.join(JUDGE_LIBRARY);
                    if failure == "linked-lib" {
                        fs::create_dir_all(lib.parent().unwrap()).unwrap();
                        symlink(env::var_os("FAKE_BIN").unwrap(), &lib).unwrap();
                    } else if failure != "missing-lib" {
                        fs::create_dir_all(&lib).unwrap();
                        fs::write(lib.join("Fixture.olean"), &source).unwrap();
                    }
                    let producer = root.join(".lake/build/lean-inspector/producer/bin");
                    fs::create_dir_all(&producer).unwrap();
                    for output in [
                        program,
                        producer.join("inputDiscovery"),
                        producer.join("reportInspector"),
                    ] {
                        fs::write(&output, &source).unwrap();
                        let mode = if matches!(failure.as_str(), "mode" | "double")
                            && output.ends_with("inputDiscovery")
                        {
                            0o644
                        } else {
                            0o755
                        };
                        fs::set_permissions(output, fs::Permissions::from_mode(mode)).unwrap();
                    }
                }
            }
            "env" => {
                record_judge_stage("compiled");
                assert_eq!(args.len(), 6);
                assert_eq!(args[3], "/usr/bin/env");
                let private = Path::new(args[4].strip_prefix("PATH=").unwrap());
                assert_writer(&root, Path::new(&env::var_os("FAKE_BIN").unwrap()), private);
                assert_eq!(Path::new(&args[5]), program);
                assert_eq!(fs::read(program).unwrap(), source);
                assert_eq!(
                    fs::read(root.join(JUDGE_LIBRARY).join("Fixture.olean")).unwrap(),
                    source
                );
                if failure == "judge" || failure == "double" {
                    eprintln!("missing compiled fixture binding");
                    process::exit(47);
                }
                if failure == "signal" {
                    // SAFETY: signal this mock, not its parent.
                    unsafe {
                        libc::raise(libc::SIGTERM);
                    }
                }
                if failure == "hold" || failure == "orphan" {
                    let mut descendant =
                        Command::new("lake").env("CI_DELAYED", "1").spawn().unwrap();
                    if failure == "orphan" {
                        process::exit(49);
                    }
                    println!("root");
                    io::stdout().flush().unwrap();
                    descendant.wait().unwrap();
                    panic!("unsettled judge");
                }
            }
            _ => panic!("unexpected judge args {args:?}"),
        }
    }

    fn mock_driver(args: &[String]) {
        let host = host();
        assert_eq!(args, ["--typed-capacity-root", host.to_str().unwrap()]);
        record_judge_stage("capacity");
        let fd: i32 = env::var("TRURETURING_JUDGE_CHECKOUT_FD")
            .unwrap()
            .parse()
            .unwrap();
        // SAFETY: fcntl only checks that the runtime kept its descriptor open.
        assert_ne!(unsafe { libc::fcntl(fd, libc::F_GETFD) }, -1);
        let bin = PathBuf::from(env::var_os("FAKE_BIN").unwrap());
        let invoked = PathBuf::from(env::args_os().next().unwrap());
        assert_writer(&host, &bin, invoked.parent().unwrap());
        for key in [
            "STRATALINT_LEAN_PRODUCER_DLL",
            "STRATALINT_NATIVE_DOTNET_CLI",
        ] {
            assert!(env::var_os(key).is_none());
        }
        let scratch = PathBuf::from(env::var_os("TRURETURING_JUDGE_SCRATCH").unwrap());
        assert!(scratch.starts_with(host.join(CACHE)));
        fs::create_dir(&scratch).unwrap();
        if env::var_os("EXPECT_BUDGET").is_some() {
            env_assert("STRATALINT_CI_COMPUTE_ACTIVE", "1");
            let allowance = env::var_os("STRATALINT_CI_COMPUTE_BUDGET").unwrap();
            assert_eq!(fs::read_to_string(&allowance).unwrap(), "0");
            assert!(File::open(allowance).unwrap().try_lock().is_err());
            if env::var_os("CANCEL_CAPACITY").is_some() {
                let mut descendant = Command::new("lake").env("CI_DELAYED", "1").spawn().unwrap();
                println!("root");
                io::stdout().flush().unwrap();
                descendant.wait().unwrap();
                panic!("unsettled capacity reader");
            }
            if env::var_os("OVER_BUDGET").is_some() {
                std::thread::sleep(std::time::Duration::from_secs(5));
                panic!("budget was not enforced");
            }
        }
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
            fs::read(host.join(JUDGE_PROGRAM)).unwrap(),
            fs::read(host.join("D5/untracked.lean")).unwrap()
        );
        for workspace in SPACES {
            assert_eq!(
                fs::read(host.join(workspace).join(".lake/package-overrides.json")).unwrap(),
                fs::read(host.join("Reg/lake-manifest.json")).unwrap(),
            );
        }
        driver_exit();
    }

    fn driver_exit() {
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

    fn probe_child(name: &str, args: &[String]) {
        let root = host();
        assert_eq!(env::current_dir().unwrap(), root);
        env_assert("LC_ALL", "C");
        let probe = root.join(".lake/bindonly-probe/BindOnlyProbe_case.lean");
        assert_eq!(
            fs::read_to_string(&probe).unwrap(),
            "import Mathlib\n\ntheorem demo : True := by\n  exact?\n"
        );
        assert!(File::open(&probe).unwrap().try_lock().is_err());
        let checkout = File::open(&root).unwrap();
        match name {
            "make" => {
                assert_eq!(args, ["lean", "LEAN_TARGETS=Mathlib"]);
                checkout.try_lock().unwrap();
                println!("preparing");
                eprintln!("Mathlib");
                if env::var_os("FAIL_PREPARE").is_some() {
                    process::exit(17);
                }
            }
            "lake" => {
                if env::var_os("PROBE_CANCEL").is_some() {
                    use std::os::unix::process::CommandExt;
                    // A default GNU timeout creates a new group. In foreground
                    // mode both it and Lean stay in the Lake group.
                    let mut timer = Command::new("probe-timer");
                    if !args.iter().any(|a| a == "--foreground") {
                        timer.process_group(0);
                    }
                    process::exit(timer.status().unwrap().code().unwrap());
                }
                let timer = if cfg!(target_os = "macos") {
                    "gtimeout"
                } else {
                    "timeout"
                };
                assert_eq!(
                    args,
                    [
                        "env",
                        timer,
                        "--foreground",
                        "19",
                        "lean",
                        probe.to_str().unwrap()
                    ]
                );
                assert!(checkout.try_lock().is_err());
                env_assert("FULL_BUILD", "0");
                for key in [
                    "STRATALINT_LEAN_PRODUCER_DLL",
                    "STRATALINT_NATIVE_DOTNET_CLI",
                    "STRATALINT_LEAN_CACHE_DONOR_REPOSITORY",
                    "STRATALINT_WARM_DONOR",
                    "LEAN_SKIP_LOCK",
                ] {
                    assert_eq!(env::var_os(key), None);
                }
                println!("searching");
                eprintln!("{}", env::var("DIAGNOSTIC").unwrap());
                process::exit(env::var("LEAN_CODE").unwrap().parse().unwrap());
            }
            "probe-timer" => wait_for_release(&root),
            _ => panic!("unexpected probe tool {name}"),
        }
    }

    fn bindonly_probe() {
        let f = Fixture::new();
        fs::remove_dir_all(f.package.join("managed")).unwrap();
        symlink(env::current_exe().unwrap(), f.bin.join("lake")).unwrap();
        let statement = f.host.join("bare statement");
        fs::write(&statement, "theorem demo : True").unwrap();
        let probe = f.host.join(".lake/bindonly-probe/BindOnlyProbe_case.lean");
        let invoke = || {
            let mut command = f.runtime();
            command
                .arg("bindonly-probe")
                .arg(&statement)
                .args(["case", "19"])
                .env("BINDONLY_TEST", "1")
                .env("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY", "unused")
                .env("STRATALINT_WARM_DONOR", "unused")
                .env("LEAN_SKIP_LOCK", "1");
            command
        };
        let check = |output: Output, exit: i32, marker: &str| {
            let stdout = String::from_utf8(output.stdout).unwrap();
            assert_eq!(output.status.code(), Some(exit), "{stdout}");
            assert!(output.stderr.is_empty());
            assert_eq!(stdout.lines().count(), 1);
            assert!(
                stdout.starts_with("BINDONLY_PROBE status=") && stdout.contains(marker),
                "{stdout}"
            );
            assert!(!f.host.join(CACHE).exists());
        };
        check(
            invoke().env("FAIL_PREPARE", "1").output().unwrap(),
            2,
            "reason=ensure-failed",
        );
        assert_eq!(
            fs::read(probe.with_extension("lean.ensure.log")).unwrap(),
            b"preparing\nMathlib\n"
        );
        for (code, diag, exit, marker) in [
            (0, "Try this", 3, "status=closed"),
            (124, "error: unknown package", 0, "reason=timeout budget=19"),
            (1, "error: could not close the goal", 0, "status=open"),
            (
                1,
                "error: unknown package\nerror: bad term",
                2,
                "reason=mathlib-unavailable-in-lane",
            ),
            (
                1,
                "error: could not close the goal\nerror: bad term",
                2,
                "reason=statement-did-not-elaborate errors=1",
            ),
        ] {
            check(
                invoke()
                    .env("LEAN_CODE", code.to_string())
                    .env("DIAGNOSTIC", diag)
                    .output()
                    .unwrap(),
                exit,
                marker,
            );
            assert_eq!(
                fs::read_to_string(probe.with_extension("lean.out")).unwrap(),
                format!("searching\n{diag}\n")
            );
            File::open(&f.host).unwrap().try_lock().unwrap();
        }
        let flight = File::open(&probe).unwrap();
        flight.try_lock().unwrap();
        check(invoke().output().unwrap(), 2, "reason=flight-in-use");
        drop(flight);
        symlink(env::current_exe().unwrap(), f.bin.join("probe-timer")).unwrap();
        let mut run = invoke()
            .env("PROBE_CANCEL", "1")
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let start = std::time::Instant::now();
        while !f.host.join("ready").exists() {
            assert!(run.try_wait().unwrap().is_none());
            assert!(start.elapsed() < std::time::Duration::from_secs(8));
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        // SAFETY: this test owns the live, unreaped probe.
        assert_eq!(unsafe { libc::kill(run.id() as i32, libc::SIGTERM) }, 0);
        check(
            run.wait_with_output().unwrap(),
            2,
            "reason=probe-runner-failed",
        );
        fs::write(f.host.join("release-lake"), "").unwrap();
        // The inherited descriptors close on exit. A surviving timer would
        // resume the search and write a late result before dropping them.
        File::open(&f.host).unwrap().lock().unwrap();
        File::open(&probe).unwrap().lock().unwrap();
        assert!(!f.host.join("lake-finished").exists(), "orphan timer");
        fs::remove_file(f.bin.join("lake")).unwrap();
        check(invoke().output().unwrap(), 2, "reason=probe-runner-failed");
    }

    fn mock(name: &str) {
        let args: Vec<_> = env::args().skip(1).collect();
        if name == "lean" && env::var_os("PACKAGED_READER").is_some() {
            return mock_hash_reader(&args);
        }
        assert_eq!(env::var_os(MARKER), None, "{name}");
        if env::var_os("CI_PINS").is_some() {
            let root = host();
            let omega = root.join(".lake/packages/omegamath");
            let record = |event: &str| {
                let mut file = File::options()
                    .create(true)
                    .append(true)
                    .open(root.join("order"))
                    .unwrap();
                writeln!(file, "{event}").unwrap();
            };
            if name == "git" && env::current_dir().unwrap() == omega {
                if args == ["rev-parse", "--verify", "HEAD"] {
                    record("revision");
                    println!("{}", "b".repeat(40));
                } else {
                    assert_eq!(
                        args,
                        [
                            "--no-optional-locks",
                            "status",
                            "--porcelain=v1",
                            "--untracked-files=normal"
                        ]
                    );
                    record("clean");
                }
                return;
            }
            if name == "lake" || name == "trureturing-interface-inventory" {
                assert!(env::var_os("TRURETURING_CI_GIT_STAGE").is_some());
                assert!(matches!(
                    File::open(&root).unwrap().try_lock(),
                    Err(fs::TryLockError::WouldBlock)
                ));
                let mode = env::var("CI_PINS").unwrap();
                if name == "trureturing-interface-inventory" {
                    assert_eq!(args, [root.to_str().unwrap()]);
                    record("inventory");
                    if mode == "orphan" {
                        Command::new(env::current_exe().unwrap())
                            .env("CI_DELAYED", "1")
                            .stdout(Stdio::null())
                            .stderr(Stdio::null())
                            .spawn()
                            .unwrap();
                        // Simulate abrupt inventory loss with a surviving Lake process.
                        process::exit(73);
                    }
                    let revision = if mode == "wrong" { "d" } else { "c" };
                    println!("{}", serde_json::json!({"revision":revision.repeat(40)}));
                    return;
                }
                if args == ["env", "lean", "--version"] {
                    record("omega");
                    if mode == "failed" {
                        eprintln!("omega offline");
                        process::exit(42);
                    }
                    fs::create_dir_all(omega.join(".git")).unwrap();
                    return;
                }
                if args == ["-d", "Reg", "env", "true"] {
                    record("interface");
                    return;
                }
                record("fetch");
            }
        }
        // A linked Report checkout also asks Git about the current
        // directory. Its handler below checks those two rev-parse calls.
        if name == "git"
            && env::var_os("TRURETURING_CI_GIT_STAGE").is_some()
            && (env::var_os("TEST_WRITER").is_none() || args.first().is_some_and(|s| s == "-C"))
        {
            if let Some(expected) = env::var_os("EXPECT_GIT") {
                assert_eq!(
                    env::current_exe().unwrap(),
                    PathBuf::from(expected).canonicalize().unwrap()
                );
            }
            let root = host();
            let index = root.join("index");
            assert_eq!(&args[..2], ["-C", root.to_str().unwrap()]);
            match args[2].as_str() {
                "rev-parse" => {
                    assert_eq!(
                        &args[3..],
                        ["--path-format=absolute", "--git-path", "index"]
                    );
                    println!("{}", index.display());
                }
                "-c" => {
                    assert_eq!(
                        &args[2..],
                        [
                            "-c",
                            "diff.autoRefreshIndex=true",
                            "-c",
                            "core.splitIndex=false",
                            "diff",
                            "--exit-code",
                            "HEAD"
                        ]
                    );
                    let copy = PathBuf::from(env::var_os("GIT_INDEX_FILE").unwrap());
                    assert_ne!(copy, index);
                    assert_eq!(fs::read(&copy).unwrap(), b"original");
                    fs::write(copy, b"refresh").unwrap();
                    process::exit(19);
                }
                "fetch" | "remote" | "diff" => {
                    assert!(env::var_os("GIT_INDEX_FILE").is_none());
                    process::exit(21);
                }
                _ => panic!("{args:?}"),
            }
            return;
        }
        if name == "lake"
            && env::var_os("GITHUB_ACTIONS").is_some()
            && args == ["exe", "cache", "get"]
        {
            return mock_lake(&args);
        }
        if env::var_os("BINDONLY_TEST").is_some() {
            return probe_child(name, &args);
        }
        if env::var_os("REPORT_CHILD").is_some() {
            return mock_report_child(name, &args);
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
            "trureturing-reg-manifest" => {
                let request: serde_json::Value = serde_json::from_reader(io::stdin()).unwrap();
                assert_eq!(request["reg_lakefile"], "name='fixture'");
                fs::write(host().join("verified"), "").unwrap();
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
            "python3"
                if args
                    .iter()
                    .any(|arg| arg == "--report-selection" || arg == "--with-published") =>
            {
                let retired = !host().join("Meta/tools-release.json").exists();
                let package = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap());
                assert_eq!(
                    PathBuf::from(env::var_os("TRURETURING_REPORT_FRONTIER").unwrap()),
                    package.join(RUNTIME).canonicalize().unwrap()
                );
                assert_eq!(
                    env::var_os("TRURETURING_REPORT_FACT_INPUTS"),
                    env::var_os("TRURETURING_REPORT_FRONTIER")
                );
                let script = if retired {
                    assert_eq!(args[0], "-I");
                    assert_eq!(
                        env::var_os("STRATALINT_LEAN_PRODUCER_DLL").unwrap(),
                        package.join("managed/StrataLint.Lean.dll")
                    );
                    assert!(package.join(PR_FACETS).is_file());
                    package.join(PR_RESTORE)
                } else {
                    host().join(".github/scripts/restore_report_progress.py")
                };
                let args = &args[usize::from(retired)..];
                assert_eq!(args.len(), 5);
                assert_eq!(args[0], "-B");
                assert_eq!(Path::new(&args[1]), script);
                if args[4] == "--with-published" {
                    assert_eq!(args[2], "--targets-file");
                    assert_eq!(Path::new(&args[3]), host().join("published targets"));
                    assert_eq!(env::var("LEAN_MODULE_ACTIONS_CACHE").unwrap(), "0");
                    for name in [
                        "ARCHIVE",
                        "SHARD",
                        "TRACE",
                        "SOURCE",
                        "INDEX",
                        "PROJECTIONS",
                        "HASH_STREAM",
                        "INSTALL",
                    ] {
                        env_assert(&format!("TRURETURING_REPORT_{name}"), package.join(RUNTIME));
                    }
                } else {
                    assert_eq!(&args[2..4], ["--actions-only", "--report-selection"]);
                    assert_eq!(
                        fs::read(&args[4]).unwrap(),
                        fs::read(host().join("protected selection.json")).unwrap()
                    );
                    assert_ne!(Path::new(&args[4]), host().join("protected selection.json"));
                }
                assert_eq!(env::current_dir().unwrap(), host());
                assert_eq!(
                    host()
                        .join("tools/scripts/worktree/lean_module_cache.py")
                        .is_file(),
                    retired
                );
                println!("consumed protected report selection");
                process::exit(17);
            }
            PLANNER => {
                assert_eq!(env::current_dir().unwrap(), host());
                let [root, separator, targets @ ..] = args.as_slice() else {
                    panic!("planner argv")
                };
                assert_eq!(Path::new(root), host());
                assert_eq!(separator, "--");
                assert_eq!(env::var_os("STRATALINT_LEAN_PRODUCER_DLL"), None);
                if env::var_os("PLAN_FAIL").is_some() {
                    process::exit(73);
                }
                if targets.is_empty() {
                    env_assert("FULL_BUILD", "1");
                    print!("build\0\0-d\0{root}/tools/lean-inspector\0build\0\0-d\0{root}/Reg\0build\0\0-d\0{root}/tools/lean-inspector-reg\0build\0\0");
                } else {
                    env_assert("FULL_BUILD", "0");
                    if targets == ["leanInspector/dependencyReadout", "Example"] {
                        print!("build\0Example\0\0-d\0{root}/tools/lean-inspector\0build\0leanInspector/dependencyReadout\0\0");
                        return;
                    }
                    if targets == JUDGE_TARGETS {
                        let mut names = JUDGE_TARGETS;
                        let mut dir = "lean-inspector-reg";
                        match env::var("JUDGE_PLAN").as_deref() {
                            Ok("reordered") => names.swap(0, 1),
                            Ok("wrong-workspace") => dir = "lean-inspector",
                            Ok("split") => {
                                print!(
                                    "build\0{}\0\0-d\0{root}/tools/{dir}\0build\0{}\0\0",
                                    names[0],
                                    names[1..].join("\0")
                                );
                                return;
                            }
                            _ => (),
                        }
                        print!("-d\0{root}/tools/{dir}\0build\0{}\0\0", names.join("\0"));
                        return;
                    }
                    assert_eq!(targets, TEST_TARGETS);
                    print!("build\0argument with space\0argument with space\0\0-d\0{root}/Reg\0build\0Reg.Example\0\0-d\0{root}/tools/lean-inspector-reg\0build\0regInspector/Y\0LeanInformationAudit.A\0");
                    if env::var_os("TRUNCATE_PLAN").is_none() {
                        print!("\0");
                    }
                }
            }
            "lake" => {
                assert_eq!(env::current_dir().unwrap(), host());
                assert_eq!(args[0], "--log-level=error");
                for key in [
                    "STRATALINT_LEAN_PRODUCER_DLL",
                    "STRATALINT_NATIVE_DOTNET_CLI",
                    "STRATALINT_LEAN_CACHE_DONOR_REPOSITORY",
                    "STRATALINT_WARM_DONOR",
                    "LEAN_SKIP_LOCK",
                ] {
                    assert_eq!(env::var_os(key), None, "{key}");
                }
                if args[1] == "-d" && Path::new(&args[2]) == host().join("tools/lean-inspector-reg")
                {
                    return judge_lake(&args[1..]);
                }
                let (group, rest) = if args[1] == "-d" {
                    let path = Path::new(&args[2]);
                    let group = path.file_name().unwrap().to_str().unwrap();
                    if group == "Reg" {
                        assert_eq!(path, host().join("Reg"));
                    } else {
                        let private = path.parent().unwrap();
                        assert_eq!(private.parent().unwrap(), host());
                        assert!(private
                            .file_name()
                            .unwrap()
                            .to_str()
                            .unwrap()
                            .starts_with(".lean-build-"));
                        assert!(
                            path.join("lakefile.toml").exists()
                                || path.join("lakefile.lean").exists()
                        );
                        for dir in SPACES {
                            let space = private.join(dir.strip_prefix("tools/").unwrap());
                            assert_eq!(
                                fs::read(space.join(".lake/package-overrides.json")).unwrap(),
                                fs::read(host().join("Reg/lake-manifest.json")).unwrap()
                            );
                        }
                        assert!(private.join("lean-inspector/Inspector.lean").is_file());
                    }
                    (group, &args[3..])
                } else {
                    ("root", &args[1..])
                };
                if group == "root" && rest == ["build", "Example"] {
                    fs::write(host().join(".lake/Example.olean"), "module").unwrap();
                    return;
                }
                if group == "lean-inspector" && rest == ["build", "leanInspector/dependencyReadout"]
                {
                    assert!(Path::new(&args[2])
                        .join("DependencyReadoutMain.lean")
                        .is_file());
                    assert!(host().join(".lake/Example.olean").is_file());
                    let prog =
                        host().join(".lake/build/lean-inspector/producer/bin/dependencyReadout");
                    fs::write(&prog, "compiled").unwrap();
                    fs::set_permissions(&prog, fs::Permissions::from_mode(0o755)).unwrap();
                    return;
                }
                if rest[0] == "env" {
                    assert_eq!(group, "lean-inspector-reg");
                    assert_eq!(rest.len(), 4);
                    assert_eq!(
                        Path::new(&rest[1]),
                        host().join(".lake/build/lean-inspector/producer/bin/dependencyReadout")
                    );
                    assert_eq!(fs::read(&rest[2]).unwrap(), b"query");
                    fs::write(&rest[3], "facts").unwrap();
                    if env::var_os("FAIL_READ").is_some() {
                        process::exit(47);
                    }
                    return;
                }
                assert_eq!(rest[0], "build");
                if env::var_os("FULL_BUILD").unwrap() == "1" {
                    assert_eq!(rest.len(), 1);
                } else {
                    match group {
                        "root" => {
                            assert_eq!(rest[1..], ["argument with space", "argument with space"])
                        }
                        "Reg" => assert_eq!(rest[1..], ["Reg.Example"]),
                        "lean-inspector-reg" => {
                            assert_eq!(rest[1..], ["regInspector/Y", "LeanInformationAudit.A"])
                        }
                        _ => panic!("unexpected {group}"),
                    }
                }
                if env::var_os("LEAVE_CHILD").is_some() {
                    // Keep stdout open in a descendant after the group leader exits.
                    let _child = Command::new("lake")
                        .args(&args)
                        .env_remove("LEAVE_CHILD")
                        .env("WAIT_FOR_STOP", "1")
                        .spawn()
                        .unwrap();
                    process::exit(47);
                }
                println!("{group}");
                if group == "Reg" && env::var_os("FAIL_REG").is_some() {
                    process::exit(47);
                }
                if group == "root" && env::var_os("WAIT_FOR_STOP").is_some() {
                    io::stdout().flush().unwrap();
                    std::thread::sleep(std::time::Duration::from_secs(3));
                    fs::write(host().join("late output"), "unexpected").unwrap();
                }
                if group == "root" && env::var_os("INTERRUPT_LAKE").is_some() {
                    unsafe {
                        libc::raise(libc::SIGTERM);
                    }
                }
                if group == "root" && env::var_os("CHECK_WRITER").is_some() {
                    let other = tempfile::tempdir().unwrap();
                    let package = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap());
                    let output = Command::new(package.join(RUNTIME))
                        .arg("--host-root")
                        .arg(host())
                        .arg("build")
                        .args(TEST_TARGETS)
                        .env("HOME", other.path())
                        .env_remove("CHECK_WRITER")
                        .output()
                        .unwrap();
                    Fixture::assert_run(output, 1, "Lake output is busy");
                }
            }

            DRIVER => mock_driver(&args),
            _ => panic!("unexpected invocation {name}"),
        }
    }

    const RECOVERY: &str = include_str!("../recovery-sources.txt");
    const FACETS: &str = "tools/scripts/worktree/lean_generation_facets.py";
    const ROOTS: &str = "tools/lean-inspector/cached_roots.py";

    const EXCLUDED_FROM_REPORT: [&str; 9] = [
        "tools/scripts/workflow/ci_compute.py",
        "tools/scripts/worktree/lean-cache-ensure.sh",
        "tools/scripts/worktree/lean_artifact_inventory.py",
        "tools/scripts/worktree/lean_cache_release.py",
        "tools/scripts/worktree/lean_cache_release_io.py",
        "tools/scripts/worktree/lean_cache_topology.py",
        "tools/scripts/worktree/lean_compile_layers.py",
        "tools/scripts/worktree/lean_module_shards.py",
        "tools/scripts/worktree/lean_release_index.py",
    ];

    // The package still has its readers and license. The host only installs
    // the workspace files listed here, the recovery and frozen inputs.
    fn report_manifest() -> String {
        FILES
            .lines()
            .filter(|name| name.starts_with("tools/") && !EXCLUDED_FROM_REPORT.contains(name))
            .map(|name| format!("{name}\n"))
            .collect()
    }

    impl Fixture {
        fn report() -> Self {
            let f = Self::new();
            let worker = env!("CARGO_BIN_EXE_trureturing-report-worker");
            fs::remove_file(f.package.join(RUNTIME)).unwrap();
            fs::copy(worker, f.package.join(RUNTIME)).unwrap();
            fs::write(f.package.join("recovery-sources.txt"), RECOVERY).unwrap();
            fs::write(f.package.join("runtime-files.txt"), report_manifest()).unwrap();
            for name in RECOVERY.lines() {
                let path = f.package.join(name);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                fs::write(path, name).unwrap();
            }
            f
        }

        fn prepare(&self) -> Command {
            let mut call = self.runtime();
            call.args(["report-worker", "prepare"])
                .env("CHECK_REPORT_STAGE", "1");
            call
        }

        fn refuse(&self, call: &mut Command, error: &str) {
            let receipt = self.host.join("receipt");
            fs::write(&receipt, "prior=value\n").unwrap();
            let result = call.env("GITHUB_OUTPUT", &receipt).output().unwrap();
            assert!(result.stdout.is_empty());
            Self::assert_run(result, 1, error);
            assert_eq!(fs::read(receipt).unwrap(), b"prior=value\n");
        }
    }

    const REPORT_COMPANION: &str = "trureturing-compiler-publication";
    const WORK: &[&str] = &[
        "work",
        "--plan",
        "lane a/report-plan.json",
        "--compiler-plan",
        "lane a/module-plan.json",
        "--lane",
        "2",
        "--parent-run",
        "1234",
        "--parent-attempt",
        "1",
    ];
    const FINAL: &[&str] = &[
        "cache-final-lane",
        "--plan",
        "lane b/module-plan.json",
        "--lane",
        "4",
    ];

    impl Fixture {
        fn worker() -> Self {
            let f = Self::report();
            for name in ["dotnet", "python3", "targets"] {
                symlink(env::current_exe().unwrap(), f.bin.join(name)).unwrap();
            }
            fs::copy(
                env::current_exe().unwrap(),
                f.package.join(REPORT_COMPANION),
            )
            .unwrap();
            fs::write(
                f.host.parent().unwrap().join("report_progress.py"),
                "control",
            )
            .unwrap();
            f
        }

        fn launch(&self, tail: &[&str]) -> Command {
            let mut call = self.runtime();
            call.env("REPORT_CHILD", "1")
                .env(
                    "INPUT_OPERATION",
                    if tail == FINAL {
                        "finalize-lane"
                    } else {
                        "publish"
                    },
                )
                .env("FULL_BUILD", "1")
                .env("TRURETURING_REPORT_TARGETS", self.bin.join("targets"))
                .args(["report-worker", "run", "report_progress.py"])
                .args(tail);
            call
        }
    }

    const SHARD: [&str; 7] = [
        "lake",
        "-d",
        "tools/lean-inspector-reg",
        "script",
        "run",
        "leanInspector/shardModuleReports",
        "input directory/members.json",
    ];

    const EXTRACT_DOCUMENT: &str = r#"{"reports": ["A"], "inputs": ["A", "B"], "prebuilt": true}"#;

    fn wait_for_release(root: &Path) -> ! {
        wait_then_read(root, None)
    }

    fn wait_then_read(root: &Path, request: Option<&Path>) -> ! {
        fs::write(root.join("ready"), "").unwrap();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(12);
        while !root.join("release-lake").exists() && std::time::Instant::now() < deadline {
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        if let Some(file) = request {
            assert!(root.join("release-lake").exists());
            assert_eq!(fs::read_to_string(file).unwrap(), EXTRACT_DOCUMENT);
        }
        fs::write(root.join("lake-finished"), "").unwrap();
        process::exit(91);
    }

    fn mock_lake(args: &[String]) {
        let root = host();
        assert_eq!(env::current_dir().unwrap(), root);
        assert!(env::var_os("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY").is_none());
        if args == ["exe", "cache", "get"] {
            let lake = root.join(".lake");
            if env::var_os("TEST_WRITER").is_some() {
                assert!(matches!(
                    File::open(&root).unwrap().try_lock(),
                    Err(fs::TryLockError::WouldBlock)
                ));
                // Both jobs isolate Git. A Report fetch inherits its publisher
                // stage and producer, unlike the standalone Actions step.
                env_assert(
                    "TRURETURING_CI_GIT_STAGE",
                    env::var_os("TRURETURING_REPORT_WORKER_STAGE").unwrap(),
                );
                env_assert(
                    "STRATALINT_LEAN_PRODUCER_DLL",
                    env::var_os("TRURETURING_SHARD_READER_DLL").unwrap(),
                );
                env_assert("GIT_CONFIG_COUNT", "1");
                env_assert("GIT_CONFIG_KEY_0", "diff.autoRefreshIndex");
                env_assert("GIT_CONFIG_VALUE_0", "false");
            } else if env::var_os("TRURETURING_CI_GIT_STAGE").is_some() {
                assert!(matches!(
                    File::open(&root).unwrap().try_lock(),
                    Err(fs::TryLockError::WouldBlock)
                ));
                env_assert("GIT_CONFIG_COUNT", "2");
                env_assert("GIT_CONFIG_VALUE_0", "original");
                env_assert("GIT_CONFIG_KEY_1", "diff.autoRefreshIndex");
                env_assert("GIT_CONFIG_VALUE_1", "false");
                assert!(env::var_os("STRATALINT_LEAN_PRODUCER_DLL").is_none());
                let full = env::var_os("FULL_BUILD").as_deref() == Some(OsStr::new("1"));
                if full {
                    env_assert("LAKE_ARTIFACT_CACHE", "true");
                } else {
                    assert!(env::var_os("LAKE_ARTIFACT_CACHE").is_none());
                    env_assert("LAKE_NO_CACHE", "true");
                    env_assert("MATHLIB_NO_CACHE_ON_UPDATE", "1");
                    env_assert("CURL", "false");
                }
                if let Ok(stream) = env::var("SATURATE") {
                    fs::write(root.join("filling"), "").unwrap();
                    let bytes = vec![b'x'; 4 * 1024 * 1024];
                    if stream == "stdout" {
                        io::stdout().write_all(&bytes).unwrap();
                    } else {
                        io::stderr().write_all(&bytes).unwrap();
                    }
                    panic!("unexpected drain");
                }
                let mut log = File::options()
                    .create(true)
                    .append(true)
                    .open(root.join("gets"))
                    .unwrap();
                log.write_all(if full { b"f" } else { b"s" }).unwrap();
                for (args, code) in [
                    (&["diff", "--exit-code", "HEAD"][..], 19),
                    (&["diff", "--no-index", "a", "b"], 21),
                    (
                        &[
                            "fetch",
                            "--tags",
                            "--force",
                            "--filter=tree:0",
                            "origin",
                            "0000000000000000000000000000000000000000",
                        ],
                        21,
                    ),
                    (&["remote", "prune", "origin"], 21),
                ] {
                    assert_eq!(
                        Command::new("git")
                            .env("STRATALINT_LEAN_INVENTORY_READ_ONLY", "1")
                            .arg("-C")
                            .arg(&root)
                            .args(args)
                            .status()
                            .unwrap()
                            .code(),
                        Some(code)
                    );
                }
                io::stdout().write_all(b"get\xff\n").unwrap();
                io::stderr().write_all(b"error\xfe\n").unwrap();
                if env::var_os("PAUSE_GET").is_some() || env::var_os("LATE_GET").is_some() {
                    Command::new(env::current_exe().unwrap())
                        .env("CI_DELAYED", "1")
                        .spawn()
                        .unwrap();
                    if env::var_os("PAUSE_GET").is_some() {
                        wait_for_release(&root);
                    }
                }
                if env::var_os("GET_OK").is_none() {
                    process::exit(27);
                }
                if env::var("GET_OK").as_deref() == Ok("lose-sources") {
                    fs::rename(lake.join("packages/mathlib/Mathlib"), root.join("sources"))
                        .unwrap();
                } else if env::var("GET_OK").as_deref() == Ok("lose-one") {
                    fs::rename(
                        lake.join("packages/mathlib/Mathlib/One.lean"),
                        root.join("saved.lean"),
                    )
                    .unwrap();
                } else if env::var("GET_OK").as_deref() == Ok("repair") {
                    fs::write(
                        lake.join("packages/mathlib/.lake/build/lib/lean/Mathlib/One.olean"),
                        "ready",
                    )
                    .unwrap();
                }
                return;
            }
            if env::var_os("NO_FETCH").is_some() {
                return;
            }
            fs::create_dir_all(&lake).unwrap();
            fs::write(lake.join("fetched"), "own checkout").unwrap();
            if env::var_os("CI_PAUSE").is_some() {
                wait_for_release(&root);
            }
            if env::var_os("CI_ORPHAN").is_some() {
                Command::new(env::current_exe().unwrap())
                    .env("CI_DELAYED", "1")
                    .stdout(Stdio::null())
                    .stderr(Stdio::null())
                    .spawn()
                    .unwrap();
                return;
            }
            if env::var_os("SWAP_TREE").is_some() {
                fs::rename(&lake, root.join("original")).unwrap();
                fs::create_dir(&lake).unwrap();
                fs::write(lake.join("foreign"), "keep").unwrap();
            }
            if env::var_os("FIFO_STAMP").is_some() {
                let path = lake.join(".stratalint-lean-cache-stamp.json");
                fs::remove_file(&path).unwrap();
                let name = std::ffi::CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
                // SAFETY: NUL-terminated path in this fixture.
                assert_eq!(unsafe { libc::mkfifo(name.as_ptr(), 0o600) }, 0);
            }
            if let Some(conflict) = env::var_os("CONFLICT_STAMP") {
                fs::write(
                    lake.join(".stratalint-lean-cache-stamp.json"),
                    conflict.as_encoded_bytes(),
                )
                .unwrap();
            }
            if env::var_os("INVALID_DIAGNOSTIC").is_some() {
                io::stderr().write_all(&[0xff]).unwrap();
                process::exit(42);
            }
            if env::var_os("FETCH_FAIL").is_some() {
                eprintln!("dependency unavailable");
                process::exit(42);
            }
            return;
        }
        assert!(
            env::var_os("CONFLICT_STAMP").is_none(),
            "shard ran under a foreign stamp"
        );
        if env::var_os("TEST_EXTRACT").is_some() {
            assert_eq!(&args[..5], &SHARD[1..6]);
            assert_eq!(args.len(), 6);
            let request = Path::new(&args[5]);
            let dir = request.parent().unwrap();
            assert_eq!(request.file_name().unwrap(), "members.json");
            assert_eq!(dir.parent().unwrap(), root.join("private requests"));
            assert!(dir
                .file_name()
                .unwrap()
                .to_str()
                .unwrap()
                .starts_with("module-reports-"));
            assert_eq!(dir.metadata().unwrap().permissions().mode() & 0o077, 0);
            fs::write(root.join("request-path"), "").unwrap();
            if env::var("WAIT_FOR_SIGNAL").ok() == Some(libc::SIGKILL.to_string()) {
                // The proxy dies before Lake opens the request.
                wait_then_read(&root, Some(request));
            }
        } else {
            assert_eq!(args, &SHARD[1..]);
        }
        if env::var_os("CHECK_PRIVATE_GIT").is_some() {
            if let Some(git) = env::var_os("EXPECT_GIT") {
                env_assert("STRATALINT_LEAN_READER_GIT", git);
            }
            env_assert("GIT_CONFIG_COUNT", "2");
            env_assert("GIT_CONFIG_VALUE_0", "original");
            env_assert("GIT_CONFIG_KEY_1", "diff.autoRefreshIndex");
            env_assert("GIT_CONFIG_VALUE_1", "false");
            env_assert(
                "STRATALINT_LEAN_PRODUCER_DLL",
                env::var_os("TRURETURING_SHARD_READER_DLL").unwrap(),
            );
            let index = root.join("index");
            fs::write(&index, b"original").unwrap();
            if env::var_os("EXPECT_GIT").is_none() {
                // Enter a second checkout with its own Git while the outer
                // shard is live. An automatic choice must stay local.
                let b = Fixture::worker();
                fs::remove_file(b.bin.join("git")).unwrap();
                fs::copy(env::current_exe().unwrap(), b.bin.join("git")).unwrap();
                let path = env::join_paths(
                    std::iter::once(b.bin.clone())
                        .chain(env::split_paths(&env::var_os("PATH").unwrap())),
                )
                .unwrap();
                let result = Command::new(b.package.join(RUNTIME))
                    .arg("--host-root")
                    .arg(&b.host)
                    .args(["report-worker", "run"])
                    .arg(b.host.parent().unwrap().join("report_progress.py"))
                    .args(WORK)
                    .env("FAKE_HOST", &b.host)
                    .env("FAKE_BIN", &b.bin)
                    .env("FAKE_PACKAGE", &b.package)
                    .env("TRURETURING_REPORT_TARGETS", b.bin.join("targets"))
                    .env("PATH", path)
                    .env("INPUT_OPERATION", "publish")
                    .env("INNER_GIT", "1")
                    .env_remove("TEST_WRITER")
                    .output()
                    .unwrap();
                Fixture::assert_run(result, 0, "");
            }
            let read = |args: &[&str]| {
                Command::new("git")
                    .env("STRATALINT_LEAN_INVENTORY_READ_ONLY", "1")
                    .arg("-C")
                    .arg(&root)
                    .args(args)
                    .output()
                    .unwrap()
            };
            Fixture::assert_run(
                read(&["fetch"]),
                2,
                "prebuilt interface inventory requires read-only Git",
            );
            Fixture::assert_run(read(&["diff", "--exit-code", "HEAD"]), 19, "");
            assert_eq!(fs::read(index).unwrap(), b"original");
        }
        let expected = if env::var_os("TEST_EXTRACT").is_some() {
            EXTRACT_DOCUMENT
        } else {
            r#"{"reports":["A"],"inputs":["A"],"prebuilt":true}"#
        };
        assert_eq!(fs::read_to_string(&args[5]).unwrap(), expected);
        for lock in [root.clone(), root.join(CACHE).join("install.lock")] {
            assert!(matches!(
                File::open(lock).unwrap().try_lock(),
                Err(fs::TryLockError::WouldBlock)
            ));
        }
        if env::var_os("WAIT_FOR_SIGNAL").is_some() {
            wait_for_release(&root);
        }
        if env::var_os("CLOSED_READER").is_some() {
            // The worker must flush an unterminated fragment to a closed pipe.
            io::stdout().write_all(b"fragment").unwrap();
            io::stdout().flush().unwrap();
        } else {
            println!("lake output");
        }
        eprintln!("lake diagnostic");
        process::exit(env::var("LAKE_EXIT").unwrap().parse().unwrap());
    }

    fn invoke_writer() -> ! {
        let launcher = "tools/scripts/worktree/lean-cache-run.sh";
        let mut cmd = Command::new("bash");
        cmd.arg(launcher).args(SHARD);
        if env::var_os("REPLACED_GUARD").is_some() {
            let guard = host().join(CACHE).join("install.lock");
            let saved = guard.with_extension("saved");
            fs::rename(&guard, &saved).unwrap();
            symlink(&saved, &guard).unwrap();
            let result = cmd.env("GIT_CONFIG_COUNT", "-1").output().unwrap();
            fs::remove_file(&guard).unwrap();
            fs::rename(saved, guard).unwrap();
            assert!(!String::from_utf8_lossy(&result.stderr).contains("GIT_CONFIG_COUNT"));
            Fixture::assert_run(result, 2, "tools installation guard is busy or unavailable");
            process::exit(0);
        }
        if env::var_os("CHECK_FORWARDING").is_some() {
            // Bash also reads scripts without execute bits via PATH. A
            // local file, or the first readable PATH file, takes priority.
            let bare = "lean-cache-run.sh";
            let bin = PathBuf::from(env::var_os("FAKE_BIN").unwrap());
            let package = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap());
            let dir = package.join(launcher).parent().unwrap().to_owned();
            let path = env::var_os("PATH").unwrap();
            let with = |a: &Path, b: &Path| {
                env::join_paths(env::split_paths(&path).chain([a.to_owned(), b.to_owned()]))
                    .unwrap()
            };
            let other = bin.join("unrelated");
            fs::create_dir_all(&other).unwrap();
            fs::write(other.join(bare), "unrelated").unwrap();
            let mut bare_call = Command::new("bash");
            bare_call.arg(bare).args(SHARD);
            reject_script(bare_call.env("PATH", with(&dir, &other)));
            let status = bare_call
                .env("PATH", with(&other, &dir))
                .output()
                .unwrap()
                .status;
            assert_eq!(status.code(), Some(36));
            fs::write(host().join(bare), "unrelated").unwrap();
            let status = bare_call
                .env("PATH", with(&dir, &other))
                .output()
                .unwrap()
                .status;
            assert_eq!(status.code(), Some(36));
            fs::remove_file(host().join(bare)).unwrap();
            reject_script(&mut bare_call);
            for original in [
                Command::new("bash").arg(launcher).args(&SHARD[..6]),
                Command::new("bash").arg(launcher).args(SHARD).arg("extra"),
                Command::new("bash")
                    .arg(launcher)
                    .args(SHARD)
                    .env("FULL_BUILD", "0"),
                Command::new("bash")
                    .arg(launcher)
                    .args(SHARD)
                    .env("STRATALINT_LEAN_PRODUCER_DLL", "override"),
                Command::new("bash")
                    .arg(launcher)
                    .args(SHARD)
                    .current_dir(host().join("Reg")),
                Command::new("bash")
                    .arg(launcher)
                    .args(SHARD)
                    .env_remove("TRURETURING_SHARD_READER_HOST"),
                Command::new("bash")
                    .arg(launcher)
                    .args(SHARD)
                    .env_remove("TRURETURING_REPORT_WORKER_STAGE"),
                Command::new("bash").arg("-e").arg(launcher).args(SHARD),
                Command::new("bash").arg("+x").arg(launcher).args(SHARD),
                Command::new("bash")
                    .args(["-eo", "pipefail", launcher])
                    .args(SHARD),
                Command::new("bash")
                    .arg("--")
                    .arg(host().join(launcher))
                    .args(SHARD),
            ] {
                reject_script(original);
            }
            for original in [
                Command::new("bash").arg("-c").arg(launcher),
                Command::new("bash").args(["-ec", "true", launcher]),
                Command::new("bash")
                    .arg("other/lean-cache-run.sh")
                    .arg(launcher),
            ] {
                let result = original.output().unwrap();
                let echoed: Vec<String> = serde_json::from_slice(&result.stdout).unwrap();
                assert_eq!(result.status.code(), Some(36));
                assert!(original.get_args().eq(echoed.iter().map(OsStr::new)));
            }
            // Even the former exact DLL forms must stop at the private
            // shim. They must neither enter Lake nor find a system host.
            for prefix in [&[][..], &["--donor-repository", "unused"]] {
                let result = Command::new("dotnet")
                    .env(
                        "TRURETURING_SHARD_READER_DOTNET",
                        PathBuf::from(env::var_os("FAKE_BIN").unwrap()).join("dotnet"),
                    )
                    .arg(env::var_os("STRATALINT_LEAN_PRODUCER_DLL").unwrap())
                    .arg("with-cache-reader")
                    .args(prefix)
                    .arg("--")
                    .args(SHARD)
                    .output()
                    .unwrap();
                assert!(result.stdout.is_empty(), "{result:?}");
                Fixture::assert_run(result, 1, "missing shard reader command");
            }
            process::exit(0);
        }
        run_writer(cmd)
    }

    fn invoke_extract(package: &Path, case: &str) -> ! {
        let mut cmd = Command::new(package.join(RUNTIME));
        cmd.arg("--host-root")
            .arg(host())
            .args(["report-worker", "extract"]);
        match case {
            "stage" => {
                cmd.env_remove("TRURETURING_REPORT_WORKER_STAGE");
            }
            "targets" => {
                cmd.env_remove("TRURETURING_REPORT_TARGETS");
            }
            "mode" => {
                cmd.env_remove("FULL_BUILD");
            }
            "host" => {
                cmd.env("TRURETURING_SHARD_READER_HOST", package);
            }
            "operation" => {
                cmd.env("INPUT_OPERATION", "finalize-lane");
            }
            "pin" => {
                fs::write(host().join("Meta/tools-release.json"), "{}").unwrap();
            }
            "extra" => {
                cmd.arg("unexpected");
            }
            _ => {}
        }
        let (reader, mut writer) = io::pipe().unwrap();
        let request = if case == "malformed" {
            r#"{"reports":["A"],"inputs":null}"#
        } else {
            r#"{"reports":["A"],"inputs":["B"]}"#
        };
        writer.write_all(request.as_bytes()).unwrap();
        drop(writer);
        cmd.stdin(reader);
        run_writer(cmd)
    }

    fn run_writer(mut cmd: Command) -> ! {
        if env::var_os("WAIT_FOR_SIGNAL").is_some() {
            let mut child = cmd.spawn().unwrap();
            let start = std::time::Instant::now();
            while !host().join("ready").is_file() {
                assert!(child.try_wait().unwrap().is_none());
                assert!(start.elapsed() < std::time::Duration::from_secs(8));
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            let signal = env::var("WAIT_FOR_SIGNAL").unwrap().parse().unwrap();
            // SAFETY: the test still owns this unreaped writer child.
            assert_eq!(unsafe { libc::kill(child.id() as i32, signal) }, 0);
            let status = child.wait().unwrap();
            if signal == libc::SIGKILL {
                use std::os::unix::process::ExitStatusExt;
                assert_eq!(status.signal(), Some(signal));
                process::exit(128 + signal);
            }
            process::exit(status.code().unwrap());
        }
        process::exit(cmd.status().unwrap().code().unwrap());
    }

    // Remove read access only. Pin lookup and private staging still need
    // search and write permissions on the checkout.
    fn without_read(path: &Path, run: impl FnOnce() -> Output) -> Option<Output> {
        let original = path.metadata().unwrap().permissions();
        fs::set_permissions(path, fs::Permissions::from_mode(original.mode() & !0o444)).unwrap();
        let result = match File::open(path) {
            Err(error) if error.kind() == io::ErrorKind::PermissionDenied => Some(run()),
            Ok(_) => None, // Privileged test users can read the directory.
            Err(error) => panic!("{error}"),
        };
        fs::set_permissions(path, original).unwrap();
        result
    }

    fn lake_manifests(root: &Path, inputs: &Path) -> String {
        use serde_json::json;
        let revision = "a".repeat(40);
        let git = json!({"name":"mathlib","type":"git","url":"https://example.invalid/git",
            "rev":revision,"inputRev":"v1","subDir":null,"configFile":"lakefile.toml",
            "manifestFile":null,"inherited":true});
        let path = |name: &str, dir: &str, file: &str, inherited: bool| {
            json!({"name": name, "type":"path",
            "dir":dir, "configFile":file,"manifestFile":"lake-manifest.json","inherited":inherited})
        };
        for (space, prefix, paths) in [
            ("", "", vec![]),
            (
                "Reg",
                "../",
                vec![
                    path("trureturing", "..", "lakefile.toml", false),
                    path(
                        "leanInspectorInterface",
                        "../tools/lean-inspector-interface",
                        "lakefile.toml",
                        false,
                    ),
                ],
            ),
            (
                "tools/lean-inspector-reg",
                "../../",
                vec![
                    path("reg", "../../Reg", "lakefile.toml", false),
                    path("leanInspector", "../lean-inspector", "lakefile.lean", false),
                    path("trureturing", "../..", "lakefile.toml", true),
                    path(
                        "leanInspectorInterface",
                        "../lean-inspector-interface",
                        "lakefile.toml",
                        true,
                    ),
                ],
            ),
        ] {
            let dir = if space.starts_with("tools/") {
                inputs
            } else {
                root
            }
            .join(space);
            fs::create_dir_all(&dir).unwrap();
            let mut packages = paths;
            packages.push(git.clone());
            let manifest =
                json!({"packagesDir":format!("{prefix}.lake/packages"),"packages":packages});
            fs::write(dir.join("lake-manifest.json"), manifest.to_string()).unwrap();
            fs::write(dir.join("lakefile.toml"), "name='fixture'").unwrap();
        }
        revision
    }

    fn ci_dependencies() {
        let mut f = Fixture::report();
        fs::remove_dir_all(f.package.join("managed")).unwrap();
        lake_manifests(&f.host, &f.package);
        // The shipped worker must run where it was extracted. Match only
        // the mock host Git pins to its input. Do not rewrite issued files.
        let program = if let Some(dir) = env::var_os("DEPENDENCIES_TEST_PAYLOAD") {
            f.package = PathBuf::from(dir).canonicalize().unwrap();
            let manifest = f
                .package
                .join("tools/lean-inspector-reg/lake-manifest.json");
            let source: serde_json::Value =
                serde_json::from_slice(&fs::read(manifest).unwrap()).unwrap();
            let packages: Vec<_> = source["packages"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|row| row["type"] == "git")
                .collect();
            let root = serde_json::json!({"packagesDir":".lake/packages","packages":packages});
            fs::write(f.host.join("lake-manifest.json"), root.to_string()).unwrap();
            assert!(!f.package.join("managed").exists());
            assert!(!f.package.join("tools/scripts").exists());
            f.package.join("trureturing-report-worker")
        } else {
            f.package.join(RUNTIME)
        };
        let conf = f.host.join(".config/mise/conf.d");
        fs::create_dir_all(&conf).unwrap();
        fs::write(conf.join("reg-interface.toml"), "pin").unwrap();
        symlink(env::current_exe().unwrap(), f.bin.join("lake")).unwrap();
        let temp = f.host.parent().unwrap().join("runner temp");
        fs::create_dir(&temp).unwrap();
        let receipt = temp.join("lean-compile-dependencies.log");
        let index = f.host.join("index");
        fs::write(&index, "original").unwrap();
        let launch = |exe: &Path| {
            let mut cmd = f.launcher(exe);
            cmd.args(["prepare-dependencies", "FULL_BUILD=1"])
                .env("GITHUB_ACTIONS", "true")
                .env("HOME", &f.host)
                .env("RUNNER_TEMP", &temp)
                .env("GIT_CONFIG_COUNT", "01")
                .env("GIT_CONFIG_KEY_0", "user.name")
                .env("GIT_CONFIG_VALUE_0", "original")
                .env("LAKE_ARTIFACT_CACHE", "true")
                .env("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY", "forbidden")
                .env("STRATALINT_ACCEPT_COLD_BUILD", "1");
            cmd
        };
        let parse = |bytes: &[u8]| {
            serde_json::from_slice::<serde_json::Value>(bytes.strip_prefix(b"LEAN_CACHE ").unwrap())
                .unwrap()
        };
        let check = |result: Output, code: i32| {
            assert_eq!(result.status.code(), Some(code), "{result:?}");
            let bytes = fs::read(&receipt).unwrap();
            let first = parse(&bytes);
            let rest = result.stdout.strip_prefix(bytes.as_slice()).unwrap();
            let (end, _) = rest.iter().enumerate().find(|(_, b)| **b == b'\n').unwrap();
            let second = parse(&rest[..end]);
            (first, second, rest[end + 1..].to_vec(), result.stderr)
        };
        // A missing packaged input must not cause a fallback to a host install.
        let incomplete = f.host.parent().unwrap().join("incomplete");
        fs::create_dir(&incomplete).unwrap();
        let broken = incomplete.join(program.file_name().unwrap());
        fs::copy(&program, &broken).unwrap();
        let denied = launch(&broken).output().unwrap();
        assert_eq!(denied.status.code(), Some(2), "{denied:?}");
        assert_eq!(parse(&denied.stderr)["status"], "failed");
        assert!(!f.host.join(".lake").exists());
        let invoke = || launch(&program);
        // Empty checkout. One provision, then the scoped fallback with its own output.
        let (first, second, out, err) = check(invoke().output().unwrap(), 27);
        assert_eq!(first["status"], "fetched");
        assert_eq!(second["status"], "ready");
        assert_eq!(second["method"], "lake-local");
        assert_eq!(out, b"get\xff\n");
        assert_eq!(err, b"error\xfe\n");
        assert_eq!(fs::read(&index).unwrap(), b"original");
        assert_eq!(fs::read_to_string(f.host.join("gets")).unwrap(), "s");
        let lake = f.host.join(".lake");
        let package = lake.join("packages/mathlib");
        let products = package.join(".lake/build/lib/lean/Mathlib");
        fs::create_dir_all(package.join("Mathlib")).unwrap();
        fs::write(package.join("Mathlib/One.lean"), "").unwrap();
        fs::create_dir_all(&products).unwrap();
        let full = || {
            let mut c = invoke();
            c.env("FULL_BUILD", "1");
            c
        };
        let (_, second, out, err) = check(
            full()
                .env_remove("STRATALINT_ACCEPT_COLD_BUILD")
                .output()
                .unwrap(),
            2,
        );
        assert_eq!(second["status"], "present");
        assert!(out.is_empty());
        assert!(err.starts_with(b"COLD_BUILD_REFUSED"));
        let (first, second, out, err) = check(full().env("GET_OK", "1").output().unwrap(), 2);
        assert_eq!(first["mathlib_missing_olean_files"], 1);
        assert_eq!(second["cold_build_consent"], true);
        assert_eq!(out, b"get\xff\n");
        assert!(err.starts_with(b"error\xfe\n"));
        assert!(String::from_utf8_lossy(&err).contains("Mathlib/One"));
        for signal in [libc::SIGTERM, libc::SIGINT] {
            let mut child = invoke()
                .env("PAUSE_GET", "1")
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            let end = std::time::Instant::now() + std::time::Duration::from_secs(8);
            while !f.host.join("ready").is_file() {
                if child.try_wait().unwrap().is_some() || std::time::Instant::now() >= end {
                    let _ = child.kill();
                    let output = child.wait_with_output().unwrap();
                    panic!("fetch did not start: {output:?}");
                }
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            assert!(matches!(
                File::open(&f.host).unwrap().try_lock(),
                Err(fs::TryLockError::WouldBlock)
            ));
            // SAFETY: the test owns this unreaped launcher.
            assert_eq!(unsafe { libc::kill(child.id() as i32, signal) }, 0);
            let output = child.wait_with_output().unwrap();
            assert_eq!(output.status.code(), Some(128 + signal));
            assert!(String::from_utf8_lossy(&output.stderr).contains("LEAN_CACHE_INTERRUPTED"));
            fs::remove_file(f.host.join("ready")).unwrap();
            File::open(&f.host).unwrap().try_lock().unwrap();
        }
        check(invoke().env("LATE_GET", "1").output().unwrap(), 27);
        std::thread::sleep(std::time::Duration::from_millis(500));
        assert!(!f.host.join("late").exists());
        assert!(!f.host.join("lake-finished").exists());
        assert_eq!(fs::read_dir(&temp).unwrap().count(), 1);
        let order = f.host.join("order");
        for (mode, code, expected, message) in [
            ("failed", 2, "omega\n", "omega offline"),
            (
                "wrong",
                2,
                "omega\nrevision\nclean\ninterface\ninventory\n",
                "different revision",
            ),
            (
                "success",
                27,
                "revision\nclean\ninterface\ninventory\nfetch\n",
                "error",
            ),
        ] {
            let (_, second, _, err) = check(invoke().env("CI_PINS", mode).output().unwrap(), code);
            assert_eq!(second["status"], "ready");
            assert!(String::from_utf8_lossy(&err).contains(message), "{err:?}");
            assert_eq!(fs::read_to_string(&order).unwrap(), expected);
            fs::remove_file(&order).unwrap();
        }
        let wait = |child: &mut process::Child, marker: &Path| {
            use std::time::{Duration, Instant};
            let until = Instant::now() + Duration::from_secs(8);
            while !marker.is_file() {
                if child.try_wait().unwrap().is_some() || Instant::now() >= until {
                    let _ = child.kill();
                    let _ = child.wait();
                    panic!("missing {marker:?}");
                }
                std::thread::sleep(Duration::from_millis(10));
            }
        };
        let output = invoke().env("CI_PINS", "orphan").output().unwrap();
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert!(String::from_utf8_lossy(&output.stderr).contains("inventory failed"));
        std::thread::sleep(std::time::Duration::from_millis(500));
        let leaked = f.host.join("late").exists();
        let mut stuck = Vec::new();
        for stream in ["stdout", "stderr"] {
            use std::time::{Duration, Instant};
            let mut child = invoke()
                .env("SATURATE", stream)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            let marker = f.host.join("filling");
            wait(&mut child, &marker);
            fs::remove_file(marker).unwrap();
            std::thread::sleep(Duration::from_millis(150));
            assert!(child.try_wait().unwrap().is_none());
            // SAFETY: the test owns this unreaped launcher. Do not drain until it exits.
            assert_eq!(unsafe { libc::kill(child.id() as i32, libc::SIGTERM) }, 0);
            let until = Instant::now() + Duration::from_secs(2);
            while child.try_wait().unwrap().is_none() {
                if Instant::now() >= until {
                    stuck.push(stream);
                    break;
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            let output = child.wait_with_output().unwrap();
            assert_eq!(output.status.code(), Some(143));
            File::open(&f.host).unwrap().try_lock().unwrap();
            assert_eq!(fs::read_dir(&temp).unwrap().count(), 1);
        }
        assert_eq!(fs::read_to_string(f.host.join("gets")).unwrap(), "sfssss");
        fs::remove_file(f.host.join("gets")).unwrap();
        // A matching trace can make Lake skip a broken product and still exit zero.
        let one = products.join("One.olean");
        let trace = products.join("One.trace");
        fs::write(&trace, "keep").unwrap();
        fs::write(&one, "").unwrap();
        let (first, _, out, err) = check(invoke().env("GET_OK", "1").output().unwrap(), 2);
        assert_eq!(first["mathlib_missing_olean_files"], 1);
        assert_eq!(
            first["mathlib_missing_olean_samples"],
            serde_json::json!(["Mathlib/One"])
        );
        assert_eq!(out, b"get\xff\n");
        assert!(err.starts_with(b"error\xfe\n"));
        assert!(String::from_utf8_lossy(&err).contains("Mathlib/One"));
        assert_eq!(fs::metadata(&one).unwrap().len(), 0);
        let (_, _, _, err) = check(invoke().env("GET_OK", "lose-sources").output().unwrap(), 2);
        assert!(String::from_utf8_lossy(&err).contains("inventory unavailable"));
        fs::rename(f.host.join("sources"), package.join("Mathlib")).unwrap();
        fs::write(package.join("Mathlib/Keep.lean"), "-- keep").unwrap();
        fs::write(products.join("Keep.olean"), "keep").unwrap();
        let (_, _, _, err) = check(invoke().env("GET_OK", "lose-one").output().unwrap(), 2);
        assert!(String::from_utf8_lossy(&err).contains("Mathlib/One.lean"));
        fs::rename(f.host.join("saved.lean"), package.join("Mathlib/One.lean")).unwrap();
        let bad = package.join("Mathlib/Unreadable");
        symlink(package.join("absent"), &bad).unwrap();
        let (unread, _, _, err) = check(invoke().env("GET_OK", "1").output().unwrap(), 2);
        assert!(unread["mathlib_missing_olean_files"].is_null());
        assert!(String::from_utf8_lossy(&err).contains("inventory unavailable"));
        fs::remove_file(bad).unwrap();
        let (_, _, out, err) = check(invoke().env("GET_OK", "repair").output().unwrap(), 0);
        assert_eq!(out, b"get\xff\n");
        assert_eq!(err, b"error\xfe\n");
        assert_eq!(fs::read(one).unwrap(), b"ready");
        assert_eq!(fs::read(trace).unwrap(), b"keep");
        let ok = invoke().output().unwrap();
        assert!(ok.status.success(), "{ok:?}");
        assert_eq!(ok.stdout, fs::read(&receipt).unwrap());
        assert_eq!(parse(&ok.stdout)["mathlib_missing_olean_files"], 0);
        assert!(ok.stderr.is_empty());
        let guard = File::open(&f.host).unwrap();
        guard.try_lock().unwrap();
        let denied = invoke().output().unwrap();
        assert_eq!(denied.status.code(), Some(2));
        assert_eq!(parse(&denied.stderr)["status"], "busy");
        assert!(denied.stdout.is_empty());
        assert!(fs::read(&receipt).unwrap().is_empty());
        drop(guard);
        assert_eq!(fs::read_to_string(f.host.join("gets")).unwrap(), "sssss");
        fs::rename(&lake, f.host.join("saved")).unwrap();
        let missing = f.host.join("missing");
        symlink(&missing, &lake).unwrap();
        fs::write(&receipt, "stale").unwrap();
        let denied = invoke().output().unwrap();
        assert_eq!(denied.status.code(), Some(2));
        assert!(!missing.exists());
        let log = fs::read(&receipt).unwrap();
        assert!(
            !leaked && stuck.is_empty() && log.is_empty(),
            "inventory late write={leaked}, blocked streams={stuck:?}, log={log:?}, {denied:?}"
        );
        assert_eq!(parse(&denied.stderr)["status"], "refused");
        assert!(!f.host.join(CACHE).exists());
        assert!(!f.host.join(".cache").exists());
        assert!(!f.host.join("tools").exists());
    }

    fn ci_preparation_receipts() {
        let f = Fixture::report();
        fs::remove_dir_all(f.package.join("managed")).unwrap();
        let lake = f.host.join(".lake");
        let log = f.host.join("logs/lean-cache-ensure.jsonl");
        let events = || {
            fs::read_to_string(&log)
                .unwrap()
                .lines()
                .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
                .collect::<Vec<_>>()
        };
        let temp = f.host.parent().unwrap().join("runner temp");
        fs::create_dir(&temp).unwrap();
        let record = temp.join("lean-compile-dependencies.log");
        for args in [
            &["ensure-cache"][..],
            &["ensure-cache", "FULL_BUILD=1"],
            &["prepare-dependencies"],
            &["prepare-dependencies", "FULL_BUILD=0"],
            &["prepare-dependencies", "FULL_BUILD=1", "extra"],
        ] {
            let result = f
                .runtime()
                .args(args)
                .env("GITHUB_ACTIONS", "true")
                .env("FULL_BUILD", "1")
                .env("RUNNER_TEMP", &temp)
                .env("TRURETURING_MAINTENANCE_LOG_DIR", log.parent().unwrap())
                .output()
                .unwrap();
            assert!(result.stdout.is_empty());
            Fixture::assert_run(result, 2, "Usage:");
            assert!(!record.exists() && !log.exists() && !lake.exists());
        }
        fs::write(f.host.join("index"), "original").unwrap();
        let invoke = || {
            let mut call = f.runtime();
            call.args(["prepare-dependencies", "FULL_BUILD=1"])
                .env("RUNNER_TEMP", &temp)
                .env("GIT_CONFIG_COUNT", "1")
                .env("GIT_CONFIG_KEY_0", "user.name")
                .env("GIT_CONFIG_VALUE_0", "original")
                .env("GET_OK", "1")
                .env("TRURETURING_MAINTENANCE_LOG_DIR", log.parent().unwrap())
                .env("TRURETURING_MAINTENANCE_RUN_ID", "parent")
                .env("GITHUB_ACTIONS", "true")
                .env("HOME", &f.host)
                .env_remove("FULL_BUILD");
            call
        };
        let receipt = |output: Output, code: i32| {
            assert_eq!(output.status.code(), Some(code), "{output:?}");
            let first = fs::read(&record).unwrap();
            let parse = |bytes: &[u8]| {
                serde_json::from_slice::<serde_json::Value>(
                    bytes.strip_prefix(b"LEAN_CACHE ").unwrap(),
                )
                .unwrap()
            };
            if code != 0 {
                assert!(first.is_empty() && output.stdout.is_empty());
                return parse(&output.stderr);
            }
            // Only preparation goes to the runner log. The scoped fallback
            // owns the second receipt and its own byte streams.
            let row = parse(&first);
            let rest = output.stdout.strip_prefix(first.as_slice()).unwrap();
            if row["mathlib_olean_state"] == "warm" && row["mathlib_missing_olean_files"] == 0 {
                assert!(rest.is_empty() && output.stderr.is_empty());
            } else {
                let second = parse(rest.strip_suffix(b"get\xff\n").unwrap());
                assert_eq!(second["status"], "ready");
                assert_eq!(output.stderr, b"error\xfe\n");
            }
            row
        };
        fs::remove_file(f.host.join("lake-manifest.json")).unwrap();
        assert_eq!(
            receipt(invoke().output().unwrap(), 2)["reason"],
            "pin files are absent"
        );
        lake_manifests(&f.host, &f.package);
        fs::rename(
            f.bin.join("trureturing-reg-manifest"),
            f.host.join("trureturing-reg-manifest"),
        )
        .unwrap();
        let conf = f.host.join(".config/mise/conf.d");
        fs::create_dir_all(&conf).unwrap();
        fs::write(conf.join("reg-interface.toml"), "pin").unwrap();
        let failure = receipt(invoke().output().unwrap(), 2);
        assert!(f.host.join("verified").exists());
        assert!(failure["reason"]
            .as_str()
            .unwrap()
            .contains("lake executable could not be resolved"));
        symlink(env::current_exe().unwrap(), f.bin.join("lake")).unwrap();
        let guard = File::open(&f.host).unwrap();
        guard.try_lock().unwrap();
        assert_eq!(receipt(invoke().output().unwrap(), 2)["status"], "busy");
        drop(guard);
        assert!(!lake.exists());
        symlink(&f.package, &lake).unwrap();
        assert_eq!(
            receipt(
                invoke()
                    .env("TRURETURING_MAINTENANCE_LOG_DIR", lake.join("logs"))
                    .output()
                    .unwrap(),
                2
            )["status"],
            "refused"
        );
        let alias = f.host.join("via-link");
        symlink(&lake, &alias).unwrap();
        assert_eq!(
            receipt(
                invoke()
                    .env("TRURETURING_MAINTENANCE_LOG_DIR", alias.join("logs"))
                    .output()
                    .unwrap(),
                2
            )["status"],
            "refused"
        );
        assert!(
            !f.package.join("logs").exists(),
            "refusal wrote into a linked tree"
        );
        assert_eq!(receipt(invoke().output().unwrap(), 2)["status"], "refused");
        fs::remove_file(&lake).unwrap();
        let bounded = |mut child: process::Child| {
            let stop = std::time::Instant::now() + std::time::Duration::from_secs(8);
            while child.try_wait().unwrap().is_none() {
                if std::time::Instant::now() >= stop {
                    let _ = child.kill();
                    let _ = child.wait();
                    panic!("CI preparation hung");
                }
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            child.wait_with_output().unwrap()
        };
        Fixture::assert_run(
            invoke().env_remove("GITHUB_ACTIONS").output().unwrap(),
            2,
            "Actions command",
        );
        let cold = receipt(invoke().env("FETCH_FAIL", "1").output().unwrap(), 0);
        assert_eq!(cold["status"], "degraded");
        let rows = events();
        let run = &rows[rows.len() - 3..];
        assert_eq!(run[0]["event"], "run_started");
        assert_eq!(run[1]["event"], "operation_finished");
        assert_eq!(run[2]["event"], "run_finished");
        for row in run {
            assert_eq!(row["parent_run_id"], "parent");
            assert_eq!(row["run_id"], run[0]["run_id"]);
            assert_eq!(row["run_id"].as_str().unwrap().len(), 32);
        }
        assert_eq!(run[1]["status"], "degraded");
        assert_eq!(run[2]["degraded"], false);
        assert_eq!(run[2]["cache_fallback"], "none");
        assert_eq!(run[2]["exit_code"], 0);
        assert!(!run[2].to_string().contains("dependency unavailable"));
        assert_eq!(log.metadata().unwrap().permissions().mode() & 0o777, 0o600);
        assert_eq!(
            cold["reason"],
            "cache fallback failed (lake exe cache get failed: dependency unavailable)"
        );
        assert!(!lake.exists());
        for signal in [libc::SIGTERM, libc::SIGINT] {
            let mut child = invoke()
                .env("CI_PAUSE", "1")
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            let stop = std::time::Instant::now() + std::time::Duration::from_secs(8);
            while !f.host.join("ready").exists() {
                if child.try_wait().unwrap().is_some() || std::time::Instant::now() >= stop {
                    let _ = child.kill();
                    let _ = child.wait();
                    panic!("producer did not start");
                }
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            assert_eq!(receipt(invoke().output().unwrap(), 2)["status"], "busy");
            // SAFETY: the launcher is our own unreaped child.
            assert_eq!(unsafe { libc::kill(child.id() as i32, signal) }, 0);
            Fixture::assert_run(
                bounded(child),
                128 + signal,
                &format!("LEAN_CACHE_INTERRUPTED exit={}", 128 + signal),
            );
            assert!(!lake.exists());
            let rows = events();
            let interrupted = rows.last().unwrap();
            assert_eq!(interrupted["status"], "interrupted");
            assert_eq!(interrupted["exit_code"], 128 + signal);
            fs::remove_file(f.host.join("ready")).unwrap();
            File::open(&f.host).unwrap().try_lock().unwrap();
        }
        for fail in [false, true] {
            let mut call = invoke();
            if fail {
                call.env("FETCH_FAIL", "1");
            }
            let conflict = receipt(call.env("SWAP_TREE", "1").output().unwrap(), 2);
            assert_eq!(conflict["status"], "failed");
            assert_eq!(fs::read(lake.join("foreign")).unwrap(), b"keep");
            assert!(!lake.join(".stratalint-lean-cache-stamp.json").exists());
            fs::remove_dir_all(&lake).unwrap();
            fs::remove_dir_all(f.host.join("original")).unwrap();
        }
        let alias = f.host.join("log alias");
        symlink(&f.host, &alias).unwrap();
        for directory in [lake.join("logs"), alias.join(".lake/logs")] {
            let empty = receipt(
                invoke()
                    .env("NO_FETCH", "1")
                    .env("TRURETURING_MAINTENANCE_LOG_DIR", directory)
                    .output()
                    .unwrap(),
                2,
            );
            assert!(empty["reason"]
                .as_str()
                .unwrap()
                .contains("without creating .lake"));
            assert!(!lake.exists());
        }
        let empty = receipt(invoke().env("NO_FETCH", "1").output().unwrap(), 2);
        assert!(empty["reason"]
            .as_str()
            .unwrap()
            .contains("without creating .lake"));
        assert!(!lake.exists());
        let invalid = receipt(invoke().env("INVALID_DIAGNOSTIC", "1").output().unwrap(), 0);
        assert_eq!(invalid["status"], "degraded");
        assert!(invalid["reason"]
            .as_str()
            .unwrap()
            .contains(char::REPLACEMENT_CHARACTER));
        assert!(!lake.exists());
        let malformed = f.bin.join("malformed");
        fs::write(&malformed, "").unwrap();
        fs::set_permissions(&malformed, fs::Permissions::from_mode(0o755)).unwrap();
        let failed = receipt(invoke().env("LAKE_BIN", malformed).output().unwrap(), 0);
        assert_eq!(failed["status"], "degraded");
        assert!(!lake.exists());
        let initial = receipt(invoke().env("CI_ORPHAN", "1").output().unwrap(), 0);
        std::thread::sleep(std::time::Duration::from_millis(500));
        assert!(!f.host.join("late").exists());
        assert_eq!(initial["status"], "fetched");
        assert_eq!(
            initial["archive_skip_reason"],
            "CI does not consume Release seeds"
        );
        let stamp = lake.join(".stratalint-lean-cache-stamp.json");
        let expected = fs::read(&stamp).unwrap();
        let package = lake.join("packages/mathlib");
        fs::create_dir_all(package.join("Mathlib")).unwrap();
        fs::write(package.join("Mathlib/One.lean"), "").unwrap();
        let output = package.join(".lake/build/lib/lean/Mathlib");
        fs::create_dir_all(&output).unwrap();
        let present = || receipt(invoke().env("FETCH_FAIL", "1").output().unwrap(), 0);
        let missing = receipt(invoke().env("GET_OK", "repair").output().unwrap(), 0);
        assert_eq!(missing["status"], "present");
        assert_eq!(missing["mathlib_missing_olean_files"], 1);
        assert_eq!(fs::read(output.join("One.olean")).unwrap(), b"ready");
        let ready = present();
        assert_eq!(ready["mathlib_missing_olean_files"], 0);
        assert_eq!(ready["mathlib_olean_state"], "warm");
        assert_eq!(ready["project_olean_state"], "cold");
        let unlogged = receipt(
            invoke()
                .env("TRURETURING_MAINTENANCE_LOG_DIR", &stamp)
                .output()
                .unwrap(),
            0,
        );
        assert_eq!(unlogged, ready);
        let time = "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS";
        for (budget, status) in [
            ("0", "failed"),
            ("1", "not_attempted"),
            ("21600", "not_attempted"),
            ("21601", "failed"),
        ] {
            assert_eq!(
                receipt(invoke().env(time, budget).output().unwrap(), 0)["archive_status"],
                status
            );
        }
        let rows = events();
        assert_eq!(rows.last().unwrap()["degraded"], true);
        assert_eq!(rows.last().unwrap()["cache_fallback"], "build_required");
        let products = lake.join("build/lib/lean");
        fs::create_dir_all(&products).unwrap();
        assert_eq!(
            present()["archive_skip_reason"],
            "content root already exists"
        );
        fs::write(products.join("Keep.olean"), "keep").unwrap();
        assert_eq!(
            present()["archive_skip_reason"],
            "project olean state is warm"
        );
        fs::write(
            lake.join("build/.release-refreshed-at"),
            "2000-01-01T00:00:00Z",
        )
        .unwrap();
        let warm = present();
        assert_eq!(
            warm["archive_skip_reason"],
            "CI does not consume Release seeds"
        );
        assert_eq!(warm["project_olean_state"], "warm");
        assert_eq!(fs::read(products.join("Keep.olean")).unwrap(), b"keep");
        for fail in [false, true] {
            for fifo in [false, true] {
                fs::write(&stamp, "{").unwrap();
                let mut call = invoke();
                if fail {
                    call.env("FETCH_FAIL", "1");
                }
                if fifo {
                    call.env("FIFO_STAMP", "1");
                } else {
                    call.env("CONFLICT_STAMP", std::str::from_utf8(&expected).unwrap());
                }
                let child = call
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .spawn()
                    .unwrap();
                assert_eq!(receipt(bounded(child), 2)["status"], "failed");
                if fifo {
                    use std::os::unix::fs::FileTypeExt;
                    assert!(stamp.symlink_metadata().unwrap().file_type().is_fifo());
                } else {
                    assert_eq!(fs::read(&stamp).unwrap(), expected);
                }
                fs::remove_file(&stamp).unwrap();
                fs::write(&stamp, &expected).unwrap();
            }
        }
        if let Some(repaired) = without_read(&stamp, || invoke().output().unwrap()) {
            let recovered = receipt(repaired, 0);
            assert_eq!(recovered["stamp_miss"], "corrupt");
            assert_eq!(recovered["status"], "fetched");
        }
        fs::remove_file(&stamp).unwrap();
        fs::create_dir(&stamp).unwrap();
        let degraded = receipt(invoke().output().unwrap(), 0);
        assert_eq!(degraded["status"], "degraded");
        assert_eq!(degraded["stamp_miss"], "corrupt");
        fs::remove_dir(&stamp).unwrap();
        fs::write(&stamp, &expected).unwrap();
        assert!(ready.get("cold_build_consent").is_none());
        fs::remove_file(&stamp).unwrap();
        assert_eq!(present()["status"], "degraded");
        assert!(!stamp.exists());
        let retry = receipt(invoke().output().unwrap(), 0);
        assert_eq!(retry["stamp_miss"], "missing");
        fs::write(&stamp, "{").unwrap();
        let retry = receipt(invoke().output().unwrap(), 0);
        assert_eq!(retry["stamp_miss"], "corrupt");
        assert_eq!(fs::read(&stamp).unwrap(), expected);
        assert_eq!(fs::read(output.join("One.olean")).unwrap(), b"ready");
        let mut other: serde_json::Value = serde_json::from_slice(&expected).unwrap();
        other["mathlib_revision"] = serde_json::json!("b".repeat(40));
        fs::write(&stamp, other.to_string()).unwrap();
        let retry = receipt(invoke().output().unwrap(), 0);
        assert_eq!(retry["stamp_miss"], "mismatch");
        assert_eq!(fs::read(&stamp).unwrap(), expected);
        assert!(!output.exists());
        assert!(!f.host.join(CACHE).exists());
        assert!(!f.host.join("tools").exists());
        assert!(!f.host.join(".cache").exists());
    }

    fn report_lake() {
        use serde_json::json;
        let f = Fixture::worker();
        symlink(env::current_exe().unwrap(), f.bin.join("lake")).unwrap();
        let root = &f.host;
        let cache = root.join(".cache");
        let launch = |tail: &[&str]| {
            let mut call = f.launch(tail);
            call.env("FULL_BUILD", "1")
                .env("HOME", root)
                .env("LAKE_EXIT", "0")
                .env("TEST_WRITER", "1")
                .env("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY", "forbidden")
                .env_remove(CONFIG);
            call
        };
        symlink(env::current_exe().unwrap(), f.bin.join("bash")).unwrap();
        let invoke = || launch(WORK).output().unwrap();
        for lane in [WORK, FINAL] {
            Fixture::assert_run(
                launch(lane).env("CHECK_FORWARDING", "1").output().unwrap(),
                0,
                "",
            );
        }
        let pin = root.join("lake-manifest.json");
        fs::remove_file(&pin).unwrap();
        Fixture::assert_run(invoke(), 2, "pin files are absent");
        fs::remove_file(f.bin.join("dotnet")).unwrap();
        for args in [WORK, FINAL] {
            Fixture::assert_run(launch(args).output().unwrap(), 2, "pin files are absent");
        }
        for (count, error) in [
            ("", "pin files are absent"),
            ("-1", "lean-cache-run: invalid GIT_CONFIG_COUNT"),
            (
                "0002147483647",
                "lean-cache-run: GIT_CONFIG_COUNT cannot be extended",
            ),
        ] {
            Fixture::assert_run(
                launch(WORK)
                    .env("GIT_CONFIG_COUNT", count)
                    .output()
                    .unwrap(),
                2,
                error,
            );
        }
        assert!(!cache.exists());

        let config = f.bin.join("guard-config");
        fs::create_dir(&config).unwrap();
        fs::write(config.join("reg-workspace.toml"), "pin").unwrap();
        Fixture::assert_run(
            launch(WORK)
                .env(CONFIG, config)
                .env("REPLACED_GUARD", "1")
                .output()
                .unwrap(),
            0,
            "",
        );
        let revision = lake_manifests(root, root);
        fs::create_dir(root.join("input directory")).unwrap();
        fs::write(
            root.join(SHARD[6]),
            r#"{"reports":["A"],"inputs":["A"],"prebuilt":true}"#,
        )
        .unwrap();
        let lake = root.join(".lake");
        fs::create_dir(&lake).unwrap();
        let stamp = json!({"schema":"stratalint-lean-cache-v2","mathlib_revision":revision,
            "os":if cfg!(target_os="macos") {"darwin"} else {"linux"},
            "arch":if cfg!(target_arch="aarch64") {"arm64"} else {"x64"}});
        fs::write(
            lake.join(".stratalint-lean-cache-stamp.json"),
            stamp.to_string(),
        )
        .unwrap();
        // The checkout guard must work even if HOME cannot hold a cache.
        fs::write(&cache, "untouched").unwrap();
        let guard = File::open(root).unwrap();
        guard.try_lock().unwrap();
        Fixture::assert_run(invoke(), 2, "canonical cache writer guard is busy");
        // An unreadable pin must still take precedence over contention.
        if let Some(denied) = without_read(&pin, invoke) {
            let stderr = std::str::from_utf8(&denied.stderr).unwrap();
            let json = stderr.strip_prefix("LEAN_CACHE ").unwrap();
            let receipt: serde_json::Value = serde_json::from_str(json).unwrap();
            assert_eq!(receipt["status"], "failed");
            assert_eq!(
                receipt["reason"],
                format!(
                    "pin files are unreadable: Access to the path '{}' is denied.",
                    pin.display()
                )
            );
            assert_eq!(denied.status.code(), Some(2));
        }
        guard.unlock().unwrap();
        if let Some(denied) = without_read(root, invoke) {
            assert!(!lake.join("build").exists());
            Fixture::assert_run(
                denied,
                2,
                &format!(
                    "LEAN_PRODUCER_FAILED Access to the path '{}' is denied.",
                    root.display()
                ),
            );
            guard.try_lock().unwrap();
            guard.unlock().unwrap();
        }
        // A public build and an actual Report worker sharing the same output.
        let build = Fixture::new();
        let profile = root.join("Meta/lean-build-workspace");
        fs::create_dir(&profile).unwrap();
        fs::write(profile.join("mise.toml"), "pin").unwrap();
        symlink(env::current_exe().unwrap(), build.bin.join("lake")).unwrap();
        let other_profile = build.host.join("Meta/lean-build-workspace");
        fs::create_dir(&other_profile).unwrap();
        fs::write(other_profile.join("mise.toml"), "pin").unwrap();
        fs::write(build.host.join("Reg/lakefile.toml"), "reg").unwrap();
        for home in [root, &build.host] {
            let mut public = build
                .runtime()
                .current_dir(root.parent().unwrap())
                .env("FAKE_HOST", root)
                .env("HOME", home)
                .env("WAIT_FOR_STOP", "1")
                .arg("build")
                .args(TEST_TARGETS)
                .stdout(Stdio::piped())
                .spawn()
                .unwrap();
            wait_for_root(&mut public);
            Fixture::assert_run(invoke(), 2, "canonical cache writer guard is busy");
            // Same HOME, different checkout. The first writer remains live.
            let independent = build
                .runtime()
                .env("HOME", home)
                .arg("build")
                .args(TEST_TARGETS)
                .output()
                .unwrap();
            Fixture::assert_run(independent, 0, "");
            assert!(public.try_wait().unwrap().is_none());
            cancel(&mut public, libc::SIGINT);
        }
        // This file is a registered producer input. Even an empty checkout
        // or a stale project must never run it to obtain a local seed.
        let seed = root.join("tools/scripts/worktree/lean-cache-publish.sh");
        fs::create_dir_all(seed.parent().unwrap()).unwrap();
        fs::write(&seed, ": > unexpected-seed\nexit 91\n").unwrap();
        let budget = "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS";
        let skipped = "CI does not consume Release seeds";
        let observe = |lane: &[&str], time: &str, code: i32| {
            let result = launch(lane)
                .env("GITHUB_ACTIONS", "true")
                .env(budget, time)
                .output()
                .unwrap();
            assert!(!root.join("unexpected-seed").exists());
            let line = result.stdout.split(|b| *b == b'\n').next().unwrap();
            let row: serde_json::Value =
                serde_json::from_slice(line.strip_prefix(b"LEAN_CACHE ").unwrap()).unwrap();
            Fixture::assert_run(
                result,
                code,
                if code == 2 {
                    "COLD_BUILD_REFUSED"
                } else {
                    "lake diagnostic"
                },
            );
            for key in [
                "archive_mode",
                "archive_producer_commit_sha",
                "archive_workflow_run_id",
            ] {
                assert_eq!(row.get(key), Some(&serde_json::Value::Null));
            }
            row
        };
        for lane in [WORK, FINAL] {
            let cold = observe(lane, "21600", 2);
            assert_eq!(cold["archive_status"], "not_attempted");
            assert_eq!(cold["archive_skip_reason"], skipped);
            let invalid = observe(lane, "0", 2);
            assert_eq!(invalid["archive_status"], "failed");
            assert_eq!(
                invalid["archive_reason"],
                format!("archive fetch did not run: {budget} must be 1..21600")
            );
        }
        fs::create_dir(lake.join("build")).unwrap();
        assert_eq!(
            observe(WORK, "0", 2)["archive_skip_reason"],
            "content root already exists"
        );
        fs::remove_dir(lake.join("build")).unwrap();
        let cold = launch(WORK)
            .env("STRATALINT_ACCEPT_COLD_BUILD", "1")
            .output()
            .unwrap();
        Fixture::assert_run(cold.clone(), 0, "lake diagnostic");
        assert!(String::from_utf8(cold.stdout)
            .unwrap()
            .contains("\"cold_build_consent\":true"));
        let products = lake.join("build/lib/lean");
        fs::create_dir_all(&products).unwrap();
        fs::write(products.join("A.olean"), "warm").unwrap();
        let marker = lake.join("build/.release-refreshed-at");
        fs::write(&marker, "1970-01-01T00:00:00Z").unwrap();
        let mathlib = lake.join("packages/mathlib/.lake/build/lib/lean/Present.olean");
        for lane in [WORK, FINAL] {
            assert_eq!(observe(lane, "1", 0)["archive_skip_reason"], skipped);
            assert_eq!(observe(lane, "21601", 0)["archive_status"], "failed");
            fs::create_dir_all(mathlib.parent().unwrap()).unwrap();
            fs::write(&mathlib, "warm").unwrap();
            assert_eq!(
                observe(lane, "0", 0)["archive_skip_reason"],
                "project olean state is warm"
            );
            fs::remove_file(&mathlib).unwrap();
        }
        fs::remove_file(&marker).unwrap();
        fs::remove_file(&seed).unwrap();
        let git = f.bin.join("alternate").join("git");
        fs::create_dir(git.parent().unwrap()).unwrap();
        fs::copy(env::current_exe().unwrap(), &git).unwrap();
        for lane in [WORK, FINAL] {
            let mut call = launch(lane);
            if lane == FINAL {
                call.env("STRATALINT_LEAN_READER_GIT", &git)
                    .env("EXPECT_GIT", &git);
            }
            let out = call
                .env("GIT_CONFIG_COUNT", "0001")
                .env("GIT_CONFIG_KEY_0", "test.key")
                .env("GIT_CONFIG_VALUE_0", "original")
                .env("CHECK_PRIVATE_GIT", "1")
                .env("LAKE_EXIT", "39")
                .output()
                .unwrap();
            Fixture::assert_run(out, 39, "lake diagnostic");
        }
        let tmp = root.join("private requests");
        let neighbor = tmp.join("module-reports-neighbor");
        fs::create_dir_all(&neighbor).unwrap();
        fs::write(neighbor.join("members.json"), "keep").unwrap();
        let extract = |case: &str| {
            let mut call = launch(WORK);
            call.env("TEST_EXTRACT", case).env("TMPDIR", &tmp);
            call
        };
        let called = root.join("companion-called");
        let recorded = root.join("request-path");
        let check_clean = || {
            assert_eq!(fs::read_dir(&tmp).unwrap().count(), 1);
            assert_eq!(fs::read(neighbor.join("members.json")).unwrap(), b"keep");
            guard.try_lock().unwrap();
            guard.unlock().unwrap();
        };
        for code in [0, 39, 0] {
            let out = extract("ok")
                .env("LAKE_EXIT", code.to_string())
                .output()
                .unwrap();
            Fixture::assert_run(out, code, "lake diagnostic");
            fs::remove_file(&called).unwrap();
            fs::remove_file(&recorded).unwrap();
            check_clean();
        }
        for (case, code, diagnostic) in [
            ("fail", 42, "member encoder failed"),
            ("signal", 256 - libc::SIGTERM, ""),
            ("invalid", 1, "invalid Report member document"),
        ] {
            Fixture::assert_run(extract(case).output().unwrap(), code, diagnostic);
            fs::remove_file(&called).unwrap();
            assert!(!recorded.exists());
            check_clean();
        }
        for case in [
            "stage",
            "targets",
            "mode",
            "host",
            "operation",
            "extra",
            "malformed",
            "pin",
        ] {
            let out = extract(case).output().unwrap();
            assert!(out.stdout.is_empty());
            Fixture::assert_run(out, 1, "report-worker:");
            assert!(!called.exists() && !recorded.exists());
            check_clean();
        }
        fs::remove_file(root.join("Meta/tools-release.json")).unwrap();
        let old = products.join("A.zip");
        fs::write(&old, "original").unwrap();
        let (reader, writer) = io::pipe().unwrap();
        drop(reader);
        let closed = launch(WORK)
            .env("LAKE_EXIT", "39")
            .env("CLOSED_READER", "1")
            .stdout(writer)
            .output()
            .unwrap();
        Fixture::assert_run(closed, 39, "lake diagnostic");
        for mut entry in [launch(WORK), launch(FINAL), extract("ok")] {
            for signal in [libc::SIGINT, libc::SIGTERM] {
                let out = entry
                    .env("WAIT_FOR_SIGNAL", signal.to_string())
                    .output()
                    .unwrap();
                fs::remove_file(root.join("ready")).unwrap();
                let code = 128 + signal;
                Fixture::assert_run(out, code, &format!("LEAN_CACHE_INTERRUPTED exit={code}"));
                check_clean();
            }
        }
        fs::remove_file(&recorded).unwrap();
        // Kill only the Report proxy. Its live Lake process must still
        // exclude a build with a different HOME until the last write.
        for (inventory, native) in [(false, false), (true, false), (false, true)] {
            let mut writer = if native { extract("ok") } else { launch(WORK) };
            if inventory {
                writer
                    .env("NESTED_INVENTORY", "1")
                    .env(CONFIG, root.join("custom mise/config"))
                    .env(
                        "TRURETURING_INTERFACE_INVENTORY",
                        f.bin.join("trureturing-interface-inventory"),
                    );
            }
            let killed = writer
                .env("WAIT_FOR_SIGNAL", libc::SIGKILL.to_string())
                .output()
                .unwrap();
            Fixture::assert_run(killed, 137, "");
            let other_build = build
                .runtime()
                .current_dir(root.parent().unwrap())
                .env("FAKE_HOST", root)
                .env("HOME", &build.host)
                .arg("build")
                .args(TEST_TARGETS)
                .output()
                .unwrap();
            let protected = matches!(guard.try_lock(), Err(fs::TryLockError::WouldBlock));
            assert!(!root.join("lake-finished").exists());
            fs::write(root.join("release-lake"), "").unwrap();
            Fixture::assert_run(other_build, 1, "Lake output is busy");
            assert!(protected);
            let start = std::time::Instant::now();
            while guard.try_lock().is_err() {
                assert!(start.elapsed() < std::time::Duration::from_secs(5));
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            guard.unlock().unwrap();
            assert!(root.join("lake-finished").is_file());
            fs::remove_file(root.join("ready")).unwrap();
            fs::remove_file(root.join("lake-finished")).unwrap();
            fs::remove_file(root.join("release-lake")).unwrap();
        }
        for (lane, code) in [(FINAL, 39), (WORK, 0), (FINAL, 0)] {
            let out = launch(lane)
                .env("LAKE_EXIT", code.to_string())
                .output()
                .unwrap();
            Fixture::assert_run(out.clone(), code, "lake diagnostic");
            assert!(out.stdout.starts_with(b"LEAN_CACHE "));
            assert!(out.stdout.ends_with(b"lake output\n"));
            assert_eq!(fs::read(&old).unwrap(), b"original");
            guard.try_lock().unwrap();
            guard.unlock().unwrap();
            File::open(root.join(CACHE).join("install.lock"))
                .unwrap()
                .try_lock()
                .unwrap();
        }

        // Neither a mismatched nor a corrupt stamp grants permission to
        // replace a working checkout. Both lanes recover on the original pin.
        let identity = lake.join(".stratalint-lean-cache-stamp.json");
        let mut wrong = stamp.clone();
        wrong["mathlib_revision"] = json!("b".repeat(40));
        for (bad, reason) in [(wrong.to_string(), "mismatch"), ("{".into(), "corrupt")] {
            fs::write(&identity, &bad).unwrap();
            for lane in [WORK, FINAL] {
                Fixture::assert_run(launch(lane).output().unwrap(), 2, reason);
                assert_eq!(fs::read(&old).unwrap(), b"original");
                assert_eq!(fs::read_to_string(&identity).unwrap(), bad);
            }
        }
        fs::write(&identity, stamp.to_string()).unwrap();
        Fixture::assert_run(invoke(), 0, "lake diagnostic");
        fs::remove_file(&identity).unwrap();
        let foreign = root.join("foreign-stamp");
        for kind in ["dangling", "symlink", "fifo"] {
            if kind == "fifo" {
                let name = std::ffi::CString::new(identity.as_os_str().as_encoded_bytes()).unwrap();
                // SAFETY: name is a live NUL-terminated path in the private test tree.
                assert_eq!(unsafe { libc::mkfifo(name.as_ptr(), 0o600) }, 0);
            } else {
                if kind == "symlink" {
                    fs::write(&foreign, stamp.to_string()).unwrap();
                }
                symlink(&foreign, &identity).unwrap();
            }
            for lane in [WORK, FINAL] {
                Fixture::assert_run(launch(lane).output().unwrap(), 2, "not a regular file");
                assert_eq!(fs::read(&old).unwrap(), b"original");
                assert!(!lake.join("fetched").exists());
                if kind == "fifo" {
                    use std::os::unix::fs::FileTypeExt;
                    assert!(identity.symlink_metadata().unwrap().file_type().is_fifo());
                } else {
                    assert_eq!(fs::read_link(&identity).unwrap(), foreign);
                }
            }
            fs::remove_file(&identity).unwrap();
        }
        assert_eq!(fs::read_to_string(&foreign).unwrap(), stamp.to_string());
        for (lane, expected) in [(FINAL, "fetched"), (WORK, "present")] {
            let attempt = launch(lane).output().unwrap();
            let line = attempt.stdout.split(|b| *b == b'\n').next().unwrap();
            let row: serde_json::Value =
                serde_json::from_slice(line.strip_prefix(b"LEAN_CACHE ").unwrap()).unwrap();
            assert_eq!(row["status"], expected, "{row}");
            Fixture::assert_run(attempt, 0, "lake diagnostic");
        }
        assert_eq!(fs::read(lake.join("fetched")).unwrap(), b"own checkout");
        assert_eq!(fs::read(&old).unwrap(), b"original");
        let other = root.join("donor with spaces");
        fs::create_dir_all(&other).unwrap();
        fs::rename(&lake, other.join(".lake")).unwrap();
        let marker = root.join(".git");
        for lane in [WORK, FINAL] {
            for existing in [false, true] {
                for failed_fetch in [false, true] {
                    if existing {
                        fs::create_dir_all(&products).unwrap();
                        fs::write(products.join("A.olean"), "warm").unwrap();
                    }
                    let mut child = launch(lane);
                    child
                        .env("CONFLICT_STAMP", wrong.to_string())
                        .env("STRATALINT_ACCEPT_COLD_BUILD", "1");
                    if failed_fetch {
                        child.env("FETCH_FAIL", "1");
                    }
                    let conflict = child.output().unwrap();
                    let reason = if failed_fetch {
                        "dependency unavailable"
                    } else {
                        "stamp publication failed"
                    };
                    Fixture::assert_run(conflict, 2, reason);
                    assert_eq!(fs::read_to_string(&identity).unwrap(), wrong.to_string());
                    Fixture::assert_run(launch(lane).output().unwrap(), 2, "mismatch");
                    fs::remove_file(&identity).unwrap();
                    Fixture::assert_run(
                        launch(lane)
                            .env("STRATALINT_ACCEPT_COLD_BUILD", "1")
                            .output()
                            .unwrap(),
                        0,
                        "lake diagnostic",
                    );
                    fs::remove_dir_all(&lake).unwrap();
                }
            }
        }
        for (lane, linked) in [(WORK, false), (FINAL, false), (WORK, true), (FINAL, true)] {
            if linked {
                fs::write(&marker, "gitdir: .private").unwrap();
            }
            let failed = launch(lane).env("FETCH_FAIL", "1").output().unwrap();
            Fixture::assert_run(failed.clone(), 2, "COLD_BUILD_REFUSED");
            assert!(String::from_utf8_lossy(&failed.stdout).contains("dependency unavailable"));
            assert!(!identity.exists());
            assert_eq!(fs::read(lake.join("fetched")).unwrap(), b"own checkout");
            // Retry in the same checkout, without discarding partial inputs.
            fs::write(lake.join("partial"), "untouched").unwrap();
            let mathlib = lake.join("packages/mathlib");
            fs::create_dir_all(mathlib.join("Mathlib")).unwrap();
            fs::write(mathlib.join("Mathlib/Partial.lean"), "").unwrap();
            let recovered = launch(lane)
                .env("STRATALINT_ACCEPT_COLD_BUILD", "1")
                .output()
                .unwrap();
            Fixture::assert_run(recovered.clone(), 0, "lake diagnostic");
            let line = recovered.stdout.split(|b| *b == b'\n').next().unwrap();
            let receipt: serde_json::Value =
                serde_json::from_slice(line.strip_prefix(b"LEAN_CACHE ").unwrap()).unwrap();
            assert_eq!(receipt["status"], "fetched");
            assert_eq!(receipt["method"], "cache-get");
            assert_eq!(receipt["mathlib_missing_olean_files"], 1);
            assert_eq!(
                receipt["mathlib_missing_olean_samples"],
                json!(["Mathlib/Partial"])
            );
            assert_eq!(receipt["clonefile_attempts"], 0);
            assert_eq!(receipt["donor"], serde_json::Value::Null);
            assert_eq!(receipt["cold_build_consent"], true);
            if linked {
                assert_eq!(
                    receipt["archive_skip_reason"],
                    "linked worktree: release archive disabled"
                );
            } else {
                assert_eq!(receipt["archive_skip_reason"], skipped);
            }
            assert_eq!(fs::read(lake.join("fetched")).unwrap(), b"own checkout");
            assert_eq!(fs::read(lake.join("partial")).unwrap(), b"untouched");
            assert!(!old.exists());
            assert_eq!(
                fs::read(other.join(".lake/build/lib/lean/A.zip")).unwrap(),
                b"original"
            );
            assert_eq!(fs::read(&cache).unwrap(), b"untouched");
            assert!(!root.join("unexpected-git").exists());
            let matched = launch(lane).output().unwrap();
            Fixture::assert_run(matched.clone(), 2, "COLD_BUILD_REFUSED");
            let expected = if linked {
                "linked worktree: release archive disabled"
            } else {
                skipped
            };
            assert!(String::from_utf8_lossy(&matched.stdout).contains(expected));
            fs::remove_dir_all(&lake).unwrap();
        }
        guard.try_lock().unwrap();
        assert!(!build.host.join(".cache").exists());
    }

    // Block before announcing readiness so the test cannot miss the signal.
    fn wait_for_cancellation() {
        let stage = PathBuf::from(env::var_os("TRURETURING_REPORT_WORKER_STAGE").unwrap());
        // A driver can exit while its helper is still settling a nested writer.
        if env::var_os("NESTED_CANCEL").is_some() {
            let mut helper = Command::new(env::current_exe().unwrap())
                .env_remove("NESTED_CANCEL")
                .env("AFTER_DRIVER", "1")
                .spawn()
                .unwrap();
            let _ = helper.wait().unwrap();
            return;
        }
        let mut received = 0;
        // SAFETY: this mock is single-threaded. Wait on an initialized set and
        // bound a broken forwarding path even if the launcher dies first.
        unsafe {
            let mut set = std::mem::zeroed();
            assert_eq!(libc::sigemptyset(&mut set), 0);
            for signal in [libc::SIGINT, libc::SIGTERM] {
                assert_eq!(libc::sigaddset(&mut set, signal), 0);
            }
            assert_eq!(
                libc::pthread_sigmask(libc::SIG_BLOCK, &set, std::ptr::null_mut()),
                0
            );
            libc::alarm(8);
            println!("{}", stage.display());
            assert_eq!(libc::sigwait(&set, &mut received), 0);
        }
        if env::var_os("AFTER_DRIVER").is_some() {
            std::thread::sleep(std::time::Duration::from_millis(250));
        }
        assert!(stage.join("git").is_symlink());
        println!("{received}");
        if env::var_os("RESIST_CANCEL").is_some() {
            std::thread::sleep(std::time::Duration::from_secs(6));
            println!("missed cancellation deadline");
        }
    }

    fn cancel_report(f: &Fixture, mut cmd: Command, group: bool, signal: i32) {
        use std::os::unix::process::{CommandExt, ExitStatusExt};
        let cache = f.host.join(CACHE);
        let other = cache.join(".report-worker-other");
        fs::create_dir_all(&other).unwrap();
        let mut launcher = cmd
            .process_group(0)
            .env("WAIT_FOR_CANCEL", "1")
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut lines = BufReader::new(launcher.stdout.take().unwrap()).lines();
        let stage = PathBuf::from(lines.next().unwrap().unwrap());
        assert_eq!(stage.parent(), Some(cache.as_path()));
        let guard = File::open(cache.join("install.lock")).unwrap();
        assert!(guard.try_lock().is_err());
        let pid = launcher.id() as i32;
        // SAFETY: the unreaped launcher leads a new process group.
        assert_eq!(
            unsafe { libc::kill(if group { -pid } else { pid }, signal) },
            0
        );
        let status = launcher.wait().unwrap();
        assert_eq!(status.signal(), Some(signal));
        guard.try_lock().unwrap();
        assert!(!stage.exists());
        assert!(other.is_dir());
        fs::remove_dir(other).unwrap();
        assert_eq!(lines.next().unwrap().unwrap(), signal.to_string());
        assert!(lines.next().is_none());
    }

    fn mock_report_child(name: &str, args: &[String]) {
        if env::var_os("WAIT_FOR_CANCEL").is_some() {
            return wait_for_cancellation();
        }
        if name == RUNTIME && env::var_os("NATIVE_PUBLISHER").is_some() {
            use std::os::unix::fs::MetadataExt;
            let ordinary = env::var("INPUT_OPERATION").unwrap() == "publish";
            if ordinary {
                assert_eq!(args[0], "report-publish");
                assert_eq!(&args[1..], WORK);
            } else {
                assert_eq!(args, ["report-final-lane"]);
                env_assert("MODULE_LANE", FINAL[4]);
            }
            assert_eq!(env::current_dir().unwrap(), host());
            assert!(env::var_os("TRURETURING_REPORT_WORKER_PYTHON").is_none());
            let stage = PathBuf::from(env::var_os("TRURETURING_REPORT_WORKER_STAGE").unwrap());
            let runtime = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap()).join(RUNTIME);
            env_assert("TRURETURING_REPORT_WORKER_RUNTIME", &runtime);
            assert_eq!(fs::read_link(stage.join("bash")).unwrap(), runtime);
            let fd = env::var("TRURETURING_REPORT_INSTALL_FD")
                .unwrap()
                .parse::<i32>()
                .unwrap();
            assert!(fd > 2);
            let lock = File::open(host().join(CACHE).join("install.lock")).unwrap();
            let meta = lock.metadata().unwrap();
            // SAFETY: fcntl duplicates an inherited descriptor or reports failure.
            let copy = unsafe { libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, 3) };
            assert!(copy >= 3);
            use std::os::fd::FromRawFd;
            let inherited = unsafe { File::from_raw_fd(copy) };
            assert_eq!(inherited.metadata().unwrap().ino(), meta.ino());
            inherited.try_lock_shared().unwrap();
            assert!(lock.try_lock().is_err());
            if !ordinary {
                assert_eq!(io::read_to_string(io::stdin()).unwrap(), "opened plan");
            }
            fs::write(
                host().join("private-stage"),
                stage.as_os_str().as_encoded_bytes(),
            )
            .unwrap();
            process::exit(37);
        }
        if env::var_os("NESTED_INVENTORY").is_some() {
            match name {
                "mise" => return mock_mise(args),
                "trureturing-reg-workspace" => {
                    assert_eq!(args[0], "check");
                    println!(
                        "{}",
                        serde_json::json!({"leanInspectorInterface": "a".repeat(40)})
                    );
                    return;
                }
                "trureturing-interface-inventory" => {
                    assert_eq!(Path::new(&args[0]), host());
                    let _ = Command::new("lake")
                        .current_dir(host().join("Reg"))
                        .args(["script", "run", "leanInspectorInterface/interfacePaths"])
                        .output()
                        .unwrap();
                    return;
                }
                "lake" if args == ["-d", "Reg", "env", "true"] => return,
                "lake" => {
                    assert_eq!(
                        args,
                        ["script", "run", "leanInspectorInterface/interfacePaths"]
                    );
                    assert_eq!(env::current_dir().unwrap(), host().join("Reg"));
                    wait_for_release(&host());
                }
                _ => (),
            }
        }
        if env::var_os("TEST_WRITER").is_some() && name == "git" {
            let root = host();
            assert_eq!(env::current_dir().unwrap(), root);
            match args
                .iter()
                .map(String::as_str)
                .collect::<Vec<_>>()
                .as_slice()
            {
                ["rev-parse", "--absolute-git-dir"] => {
                    println!("{}", root.join(".private").display())
                }
                ["rev-parse", "--git-common-dir"] => println!("{}", root.join(".common").display()),
                _ => {
                    fs::write(root.join("unexpected-git"), "unexpected invocation").unwrap();
                    panic!("unexpected git command: {args:?}");
                }
            }
            return;
        }
        if name == "bash" {
            println!("{}", serde_json::to_string(args).unwrap());
            process::exit(36);
        }
        if name == "lake" {
            return mock_lake(args);
        }
        let bin = PathBuf::from(env::var_os("FAKE_BIN").unwrap());
        let package = PathBuf::from(env::var_os("FAKE_PACKAGE").unwrap());
        if name == REPORT_COMPANION {
            if let Ok(case) = env::var("TEST_EXTRACT") {
                assert_eq!(args, ["report-facet-members"]);
                let members: serde_json::Value = serde_json::from_reader(io::stdin()).unwrap();
                assert_eq!(members, serde_json::json!([["A"], ["B"]]));
                fs::write(host().join("companion-called"), "").unwrap();
                if case == "fail" {
                    eprintln!("member encoder failed");
                    process::exit(42);
                }
                if case == "signal" {
                    // SAFETY: this sends TERM only to the mock companion.
                    unsafe { libc::raise(libc::SIGTERM) };
                    unreachable!();
                }
                if case == "invalid" {
                    io::stdout().write_all(&[0xff]).unwrap();
                    return;
                }
                print!("{EXTRACT_DOCUMENT}");
                return;
            }
            if env::var_os("CHECK_OPERANDS").is_some() {
                println!("{args:?}");
                process::exit(39);
            }
            assert_eq!(args.len(), 2);
            assert_eq!(args[1], "one argument");
            println!("{}", args[0]);
            process::exit(39);
        }
        if name != "python3" {
            assert_eq!(name, "git");
            assert_eq!(args, ["--version"]);
            if env::var_os("INNER_GIT").is_some() {
                // The second checkout's Git is a distinct executable.
                assert_eq!(
                    env::current_exe().unwrap(),
                    bin.join("git").canonicalize().unwrap()
                );
            }
            println!("{name}");
            return;
        }
        assert_eq!(env::args_os().next().unwrap(), bin.join("python3"));
        if args.first().map(String::as_str) != Some("-B") {
            println!("original {args:?}");
            return;
        }
        let root = host();
        assert_eq!(env::current_dir().unwrap(), root);
        assert_eq!(
            Path::new(&args[1]),
            root.parent().unwrap().join("report_progress.py")
        );
        assert!(&args[2..] == WORK || &args[2..] == FINAL);
        env_assert("TRURETURING_REPORT_TARGETS", bin.join("targets"));
        env_assert("TRURETURING_SHARD_READER_HOST", &root);
        for key in [
            "STRATALINT_LEAN_PRODUCER_DLL",
            "TRURETURING_SHARD_READER_DLL",
        ] {
            env_assert(key, package.join("managed/StrataLint.Lean.dll"));
        }
        let path: Vec<_> = env::split_paths(&env::var_os("PATH").unwrap()).collect();
        let stage = &path[0];
        assert!(env::var_os("TRURETURING_CI_GIT_STAGE").is_none());
        assert_eq!(stage.parent().unwrap(), root.join(CACHE));
        if env::var_os("INNER_GIT").is_some() {
            assert!(env::var_os("STRATALINT_LEAN_READER_GIT").is_none());
            env_assert("TRURETURING_SHARD_READER_GIT", bin.join("git"));
            let git = Command::new("git").arg("--version").output().unwrap();
            Fixture::assert_run(git, 0, "");
            return;
        }
        assert_eq!(path[1..], [bin.clone()]);
        env_assert("TRURETURING_SHARD_READER_GIT", bin.join("git"));
        assert!(env::var_os("TRURETURING_SHARD_READER_DOTNET").is_none());
        for tool in ["git", "dotnet", "bash"] {
            assert_eq!(
                fs::read_link(stage.join(tool)).unwrap(),
                package.join(RUNTIME)
            );
        }
        env_assert("TRURETURING_REPORT_WORKER_PYTHON", bin.join("python3"));
        env_assert("TRURETURING_REPORT_WORKER_STAGE", stage);
        assert_eq!(
            fs::read_link(stage.join("python3")).unwrap(),
            package.join(RUNTIME)
        );
        if let Ok(case) = env::var("TEST_EXTRACT") {
            invoke_extract(&package, &case);
        }
        if env::var_os("TEST_WRITER").is_some() {
            invoke_writer();
        }
        if env::var_os("CHECK_PROXY").is_some() {
            check_transport(&root, &package, stage);
        }
        if env::var_os("NESTED").is_some() {
            let status = Command::new(package.join(RUNTIME))
                .arg("--host-root")
                .arg(&root)
                .args(["report-worker", "run"])
                .arg(&args[1])
                .args(FINAL)
                .env_remove("NESTED")
                .env("TRURETURING_CI_GIT_STAGE", stage)
                .env_remove("TRURETURING_REPORT_WORKER_PYTHON")
                .env_remove("TRURETURING_REPORT_WORKER_STAGE")
                .status()
                .unwrap();
            assert!(status.success());
        }
        if env::var_os("HOLD").is_none() {
            println!("{}", args[2]);
        }
        driver_exit();
    }

    fn reject_script(cmd: &mut Command) {
        let out = cmd.output().unwrap();
        assert!(out.stdout.is_empty(), "{cmd:?} forwarded: {out:?}");
        Fixture::assert_run(out, 1, "unbound Report script");
    }

    fn check_transport(root: &Path, package: &Path, stage: &Path) {
        let out = Command::new("git").arg("--version").output().unwrap();
        assert_eq!(out.stdout, b"git\n");
        Fixture::assert_run(out, 0, "");
        let miss = Command::new("dotnet").arg("--version").output().unwrap();
        Fixture::assert_run(miss, 1, "missing shard reader command");
        let native = root.join("tools/lean-inspector/native.py");
        let native = native.to_str().unwrap();
        let stream = [
            "-I",
            "tools/lean-inspector/materials.py",
            "stream",
            "one argument",
        ];
        let materials = root.join(stream[1]);
        let absolute = ["-I", materials.to_str().unwrap(), "stream", "one argument"];
        let batch = [native, "batch", "one argument"];
        let call = |args: &[&str]| {
            let mut cmd = Command::new("python3");
            cmd.args(args);
            cmd
        };
        // lean-cache-run.sh puts the Lake reader's Git adapter ahead of the worker.
        let git = root.join(GIT_ADAPTER);
        let reader = git.parent().unwrap();
        fs::create_dir_all(reader).unwrap();
        symlink(env::current_exe().unwrap(), git.as_path()).unwrap();
        let path = env::var_os("PATH").unwrap();
        let adapted =
            env::join_paths(std::iter::once(reader.to_owned()).chain(env::split_paths(&path)))
                .unwrap();
        for (args, expected) in [
            (
                &[native, "prepare", "one argument"][..],
                "inspector-prepare",
            ),
            (&batch[..], "inspector-batch"),
            (&stream[..], "inspector-materials-stream"),
            (&absolute[..], "inspector-materials-stream"),
        ] {
            let out = call(args).env("PATH", &adapted).output().unwrap();
            assert_eq!(out.stdout, format!("{expected}\n").as_bytes(), "{out:?}");
            Fixture::assert_run(out, 39, "");
        }
        // The companion owns diagnostics for missing and extra native operands.
        for (args, expected) in [
            (&[native, "prepare"][..], &["inspector-prepare"][..]),
            (
                &[native, "batch", "one argument", "extra"],
                &["inspector-batch", "one argument", "extra"],
            ),
        ] {
            let out = call(args).env("CHECK_OPERANDS", "1").output().unwrap();
            assert_eq!(out.stdout, format!("{expected:?}\n").as_bytes());
            Fixture::assert_run(out, 39, "");
        }
        for cmd in [
            call(&batch).env("STRATALINT_LEAN_PRODUCER_DLL", "override"),
            call(&batch).env("TRURETURING_SHARD_READER_DLL", "other"),
            call(&batch).current_dir(package),
            call(&batch).env("TRURETURING_REPORT_WORKER_STAGE", package),
            call(&batch).env_remove("TRURETURING_SHARD_READER_HOST"),
        ] {
            reject_script(cmd);
        }
        let alias = format!("{}/./tools/lean-inspector/native.py", root.display());
        for args in [
            &[native, "module", "one argument"][..],
            &[alias.as_str(), "batch", "one argument"],
            &["tools/lean-inspector/native.py", "prepare", "one argument"],
            &stream[..3],
            &["-I", stream[1], "stream", "one argument", "extra"],
            &["-B", stream[1], "stream", "one argument"],
            &["--", native, "prepare"],
            &["-X", "utf8", native, "prepare"],
            &["-IB", stream[1], "stream", "one argument"],
        ] {
            reject_script(&mut call(args));
        }
        reject_script(call(&stream).env_remove("TRURETURING_SHARD_READER_HOST"));
        // The interpreter must not execute an alias of the original even
        // when a binding was lost. Only inspect the script, never its data.
        let original = root.join(stream[1]);
        fs::create_dir_all(original.parent().unwrap()).unwrap();
        fs::write(&original, "input").unwrap();
        symlink(&original, root.join("alias.py")).unwrap();
        fs::hard_link(&original, root.join("link.py")).unwrap();
        for path in [
            "alias.py",
            "link.py",
            "Reg/../tools/lean-inspector/materials.py",
        ] {
            reject_script(&mut call(&["-I", path, "stream", "one argument"]));
            reject_script(
                call(&["-I", &format!("../{path}"), "stream", "one argument"])
                    .current_dir(root.join("Reg"))
                    .env_remove("TRURETURING_SHARD_READER_HOST")
                    .env_remove("TRURETURING_REPORT_WORKER_STAGE"),
            );
        }
        for args in [
            &["-c", native][..],
            &["-Bc", "pass", native],
            &["-m", "another", stream[1]],
            &["other/native.py", native],
            &["-I", "other/materials.py", "stream", stream[1]],
        ] {
            let out = call(args).output().unwrap();
            assert_eq!(out.stdout, format!("original {args:?}\n").as_bytes());
            Fixture::assert_run(out, 0, "");
        }
        let companion = package.join(REPORT_COMPANION);
        fs::set_permissions(&companion, fs::Permissions::from_mode(0o644)).unwrap();
        let out = call(&batch).output().unwrap();
        assert!(out.stdout.is_empty());
        Fixture::assert_run(out, 126, "python3");
        fs::set_permissions(companion, fs::Permissions::from_mode(0o755)).unwrap();
        Fixture::assert_run(call(&batch).output().unwrap(), 39, "");
        fs::remove_file(stage.join("dotnet")).unwrap();
        reject_script(&mut call(&batch));
        symlink(package.join(RUNTIME), stage.join("dotnet")).unwrap();
        Fixture::assert_run(call(&batch).output().unwrap(), 39, "");
    }

    fn report_run() {
        let f = Fixture::worker();
        let receipt = f.host.join("receipt");
        let output = f
            .launch(WORK)
            .env("GITHUB_OUTPUT", &receipt)
            .env("CHECK_PROXY", "1")
            .output()
            .unwrap();
        Fixture::assert_run(output.clone(), 0, "");
        assert_eq!(output.stdout, b"work\n");
        assert!(!receipt.exists());
        let output = f
            .launch(FINAL)
            .env("NESTED", "1")
            .env("FULL_BUILD", "1")
            .output()
            .unwrap();
        Fixture::assert_run(output.clone(), 0, "");
        assert_eq!(output.stdout, b"cache-final-lane\ncache-final-lane\n");
        Fixture::assert_run(
            f.launch(WORK).env("DRIVER_STATUS", "41").output().unwrap(),
            41,
            "driver diagnostic",
        );
        Fixture::assert_run(
            f.launch(FINAL).env("TERMINATE", "1").output().unwrap(),
            143,
            "",
        );
        // Missing bindings fail even if a system dotnet is present.
        let pin = f.host.join("Meta/tools-release.json");
        fs::write(&pin, "{}").unwrap();
        f.refuse(&mut f.launch(FINAL), UNBOUND);
        fs::remove_file(pin).unwrap();
        let companion = f.package.join(REPORT_COMPANION);
        fs::remove_file(&companion).unwrap();
        f.refuse(&mut f.launch(FINAL), UNBOUND);
        fs::copy(env::current_exe().unwrap(), companion).unwrap();
        let python = f.bin.join("python3");
        fs::remove_file(&python).unwrap();
        // PATH may include a regular file. Its ENOTDIR must not mask a
        // missing interpreter or a real permission failure in a later entry.
        let path = env::join_paths([f.bin.join("git"), f.bin.clone()]).unwrap();
        let run = || f.launch(WORK).env("PATH", &path).output().unwrap();
        Fixture::assert_run(run(), 127, "Report worker");
        fs::write(&python, "not executable").unwrap();
        Fixture::assert_run(run(), 126, "Report worker");
        assert_eq!(fs::read_dir(f.host.join(CACHE)).unwrap().count(), 1);
        fs::remove_file(&python).unwrap();
        symlink(env::current_exe().unwrap(), python).unwrap();
        Fixture::assert_run(f.launch(WORK).output().unwrap(), 0, "");
    }

    const UNBOUND: &str = "expected a bound Report publisher command";

    fn ordinary_publisher() {
        let f = Fixture::worker();
        let publisher = f.bin.join(RUNTIME);
        fs::copy(env::current_exe().unwrap(), &publisher).unwrap();
        fs::remove_file(f.bin.join("python3")).unwrap();
        let probe = Command::new(f.package.join(RUNTIME))
            .env_clear()
            .arg("--report-publish-protocol")
            .output()
            .unwrap();
        assert!(probe.status.success() && probe.stderr.is_empty());
        assert_eq!(probe.stdout, b"report-publish-v1\n");
        let native = |tail: &[&str]| {
            let mut cmd = f.runtime();
            cmd.env("REPORT_CHILD", "1")
                .env("NATIVE_PUBLISHER", "1")
                .env("FULL_BUILD", "1")
                .env("INPUT_OPERATION", "publish")
                .env("TRURETURING_REPORT_TARGETS", f.bin.join("targets"))
                .env("TRURETURING_REPORT_PUBLICATION", &publisher)
                .env("TRURETURING_REPORT_WORKER_OWNER", &publisher)
                .env("TRURETURING_REPORT_CACHE", &publisher)
                .args(["report-worker", "publish"])
                .args(tail);
            cmd
        };
        for key in [
            "TRURETURING_REPORT_PUBLICATION",
            "TRURETURING_REPORT_CACHE",
            "TRURETURING_REPORT_WORKER_OWNER",
        ] {
            let missing = "missing bound ordinary Report publisher";
            f.refuse(native(WORK).env_remove(key), missing);
            f.refuse(native(WORK).env(key, f.bin.join("targets")), missing);
        }
        for key in [
            "TRURETURING_REPORT_TARGETS",
            "FULL_BUILD",
            "INPUT_OPERATION",
        ] {
            f.refuse(native(WORK).env_remove(key), UNBOUND);
        }
        f.refuse(
            native(WORK).env("INPUT_OPERATION", "finalize-lane"),
            UNBOUND,
        );
        f.refuse(
            native(FINAL).env("INPUT_OPERATION", "finalize-lane"),
            UNBOUND,
        );
        f.refuse(&mut native(&WORK[1..]), UNBOUND);
        for i in [0, 1, 3, 5, 7, 9] {
            let mut changed = WORK.to_vec();
            changed[i] = "--unknown";
            f.refuse(&mut native(&changed), UNBOUND);
        }
        cancel_report(&f, native(WORK), true, libc::SIGINT);
        cancel_report(&f, native(WORK), false, libc::SIGTERM);
        Fixture::assert_run(native(WORK).output().unwrap(), 37, "");
        let stage = fs::read_to_string(f.host.join("private-stage")).unwrap();
        assert!(!Path::new(&stage).exists());
        File::open(f.host.join(CACHE).join("install.lock"))
            .unwrap()
            .try_lock()
            .unwrap();
    }

    fn native_report_lanes() {
        {
            let f = Fixture::worker();
            let publisher = f.bin.join(RUNTIME);
            fs::copy(env::current_exe().unwrap(), &publisher).unwrap();
            fs::remove_file(f.bin.join("python3")).unwrap();
            let plan = f.host.parent().unwrap().join(FINAL[2]);
            fs::create_dir_all(plan.parent().unwrap()).unwrap();
            fs::write(&plan, "opened plan").unwrap();
            let native = |tail: &[&str]| {
                let mut cmd = f.runtime();
                cmd.env("REPORT_CHILD", "1")
                    .env("NATIVE_PUBLISHER", "1")
                    .env("FULL_BUILD", "1")
                    .env("INPUT_OPERATION", "finalize-lane")
                    .env("TRURETURING_REPORT_TARGETS", f.bin.join("targets"))
                    .env("TRURETURING_REPORT_PUBLICATION", &publisher)
                    .args(["report-worker", "run"])
                    .arg(&publisher)
                    .args(tail);
                cmd
            };
            f.refuse(
                native(FINAL).env_remove("TRURETURING_REPORT_PUBLICATION"),
                "missing pinned final Report publisher",
            );
            f.refuse(
                native(FINAL).env("TRURETURING_REPORT_PUBLICATION", f.bin.join("targets")),
                "unbound final Report publisher",
            );
            f.refuse(native(FINAL).env("INPUT_OPERATION", "publish"), UNBOUND);
            f.refuse(&mut native(WORK), UNBOUND);
            f.refuse(&mut native(&FINAL[..4]), UNBOUND);
            let mut nested = native(FINAL);
            nested.env("NESTED_CANCEL", "1");
            cancel_report(&f, nested, true, libc::SIGINT);
            cancel_report(&f, native(FINAL), false, libc::SIGTERM);
            Fixture::assert_run(native(FINAL).output().unwrap(), 37, "");
            let stage = fs::read_to_string(f.host.join("private-stage")).unwrap();
            assert!(!Path::new(&stage).exists());
            File::open(f.host.join(CACHE).join("install.lock"))
                .unwrap()
                .try_lock()
                .unwrap();
        }
        let f = Fixture::worker();
        let proxy = f.bin.join("dotnet");
        let reader = f.bin.join("targets");
        let lane = |args: &[&str], operation: &str| {
            let mut cmd = f.launch(args);
            cmd.env("INPUT_OPERATION", operation)
                .env("TRURETURING_SHARD_READER_DOTNET", f.bin.join("git"));
            cmd
        };
        cancel_report(&f, f.launch(WORK), false, libc::SIGINT);
        let mut resistant = f.launch(FINAL);
        resistant.env("RESIST_CANCEL", "1");
        cancel_report(&f, resistant, true, libc::SIGTERM);
        for (args, operation) in [(WORK, "publish"), (FINAL, "finalize-lane")] {
            Fixture::assert_run(lane(args, operation).output().unwrap(), 0, "");
            f.refuse(&mut lane(args, "coordinate"), UNBOUND);
            f.refuse(lane(args, operation).env_remove("INPUT_OPERATION"), UNBOUND);
            f.refuse(lane(args, operation).env_remove("FULL_BUILD"), UNBOUND);
        }
        fs::remove_file(&proxy).unwrap();
        for (args, operation) in [(WORK, "publish"), (FINAL, "finalize-lane")] {
            Fixture::assert_run(lane(args, operation).output().unwrap(), 0, "");
            let refusal = UNBOUND;
            f.refuse(lane(args, operation).env_remove("FULL_BUILD"), refusal);
            f.refuse(
                lane(args, operation).env_remove("TRURETURING_REPORT_TARGETS"),
                refusal,
            );
            f.refuse(
                lane(args, operation).env("TRURETURING_REPORT_TARGETS", "targets"),
                refusal,
            );
            f.refuse(&mut lane(args, "reuse"), refusal);
            f.refuse(lane(args, operation).env("FULL_BUILD", "0"), refusal);
            f.refuse(&mut lane(&args[..args.len() - 1], operation), refusal);
            let mut wrong = args.to_vec();
            wrong[0] = "extract";
            f.refuse(&mut lane(&wrong, operation), refusal);
            f.refuse(lane(args, operation).arg("extra"), refusal);
            for i in (1..args.len()).step_by(2) {
                let mut other = args.to_vec();
                other[i] = "--other";
                f.refuse(&mut lane(&other, operation), refusal);
            }
        }
        Fixture::assert_run(
            lane(FINAL, "finalize-lane")
                .env("NESTED", "1")
                .output()
                .unwrap(),
            0,
            "",
        );
        let publish = || lane(WORK, "publish");
        let script = f.host.parent().unwrap().join("report_progress.py");
        fs::rename(&script, script.with_extension("other")).unwrap();
        symlink(script.with_extension("other"), &script).unwrap();
        f.refuse(&mut publish(), UNBOUND);
        fs::remove_file(&script).unwrap();
        fs::rename(script.with_extension("other"), &script).unwrap();
        let python = f.bin.join("python3");
        fs::remove_file(&python).unwrap();
        Fixture::assert_run(publish().output().unwrap(), 127, "Report worker");
        symlink(env::current_exe().unwrap(), &python).unwrap();
        let issuer = f.host.join("Meta/tools-release.json");
        fs::write(&issuer, "{}").unwrap();
        f.refuse(&mut publish(), UNBOUND);
        fs::remove_file(issuer).unwrap();
        let companion = f.package.join(REPORT_COMPANION);
        fs::remove_file(&companion).unwrap();
        f.refuse(&mut publish(), UNBOUND);
        fs::copy(env::current_exe().unwrap(), &companion).unwrap();
        fs::remove_file(&reader).unwrap();
        f.refuse(&mut publish(), UNBOUND);
        fs::write(&reader, "not executable").unwrap();
        f.refuse(&mut publish(), UNBOUND);
        fs::remove_file(&reader).unwrap();
        symlink(env::current_exe().unwrap(), &reader).unwrap();
        let dll = f.package.join("managed/StrataLint.Lean.dll");
        let saved = f.package.join("saved");
        fs::rename(&dll, &saved).unwrap();
        f.refuse(&mut publish(), "StrataLint.Lean.dll");
        fs::rename(saved, dll).unwrap();
        Fixture::assert_run(
            publish().env("DRIVER_STATUS", "41").output().unwrap(),
            41,
            "driver diagnostic",
        );
        assert_eq!(fs::read_dir(f.host.join(CACHE)).unwrap().count(), 1);
    }

    fn report_run_snapshot() {
        let f = Fixture::worker();
        let dir = f.host.join(CACHE);
        fs::create_dir_all(&dir).unwrap();
        let writer = File::create(dir.join("install.lock")).unwrap();
        writer.lock().unwrap();
        f.refuse(
            f.runtime().args(["report-worker", "run"]),
            "expected report-worker prepare",
        );
        for name in [
            "StrataLint.Lean.dll",
            "StrataLint.Lean.deps.json",
            "StrataLint.Lean.runtimeconfig.json",
        ] {
            let file = f.package.join("managed").join(name);
            let backup = file.with_extension("saved");
            fs::rename(&file, &backup).unwrap();
            f.refuse(
                f.runtime().args(["report-worker", "run", "."]),
                &format!(
                    "expected a regular file at {}\n",
                    f.host.parent().unwrap().display()
                ),
            );
            f.refuse(&mut f.launch(WORK), name);
            fs::rename(backup, file).unwrap();
        }
        f.refuse(&mut f.launch(WORK), "installation guard is busy");
        writer.unlock().unwrap();
        fs::remove_file(f.bin.join("dotnet")).unwrap();
        f.refuse(f.launch(WORK).env_remove("INPUT_OPERATION"), UNBOUND);
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 1);
        shared_snapshot(&f, || f.launch(WORK), false);
    }

    const NATIVE: &str = "tools/lean-inspector/native.py";
    const UTILITY: &str = "tools/StrataLint.Lean/Lean/LeanUtilityInputCommand.cs";
    const PUBLISH: &str = "tools/scripts/worktree/lean-cache-publish.sh";

    fn report_prepare() {
        use sha2::{Digest, Sha256};
        let measured = env::var_os("REPORT_TEST_PAYLOAD");
        let f = if let Some(ref package) = measured {
            let mut f = Fixture::with_package(|_| {});
            f.package = Path::new(package).canonicalize().unwrap();
            assert!(!f
                .package
                .join("tools/scripts/worktree/lean-cache-ensure.sh")
                .exists());
            f
        } else {
            let f = Fixture::report();
            fs::remove_file(
                f.package
                    .join("tools/scripts/worktree/lean-cache-ensure.sh"),
            )
            .unwrap();
            f
        };
        let readers = f.package.join("tools/scripts/worktree");
        let receipt = f.host.join("output");
        fs::write(&receipt, "x=1\n").unwrap();
        let cold = f.prepare().env("GITHUB_OUTPUT", &receipt).output().unwrap();
        assert!(cold.status.success(), "{cold:?}");
        let line = format!("{}\n", readers.display());
        assert_eq!(cold.stdout, line.as_bytes());
        assert_eq!(
            fs::read_to_string(&receipt).unwrap(),
            format!("x=1\ntest_tools={line}")
        );
        assert!(readers.join("lean_module_remote.py").is_file());
        let manifest = fs::read_to_string(f.package.join("runtime-files.txt")).unwrap();
        assert_eq!(manifest, report_manifest());
        assert_eq!(manifest.lines().count(), 169);
        // The two readers share a package with the worker. Keep the other
        // commands, reader-only sources and archive inventory out of the host.
        for name in EXCLUDED_FROM_REPORT
            .into_iter()
            .chain(ARCHIVE_INPUTS.lines())
            .chain([FACETS])
        {
            assert!(!f.host.join(name).exists(), "{name}");
        }
        let mut names: Vec<_> = manifest.lines().chain(FROZEN_INPUTS.lines()).collect();
        names.sort_unstable();
        assert!(names.windows(2).all(|pair| pair[0] != pair[1]));
        let mut material = Sha256::new();
        let mut installed = Vec::new();
        for name in names.into_iter().chain(RECOVERY.lines()) {
            let file = f.host.join(name);
            let source = f.package.join(name);
            assert!(file.is_file(), "{name}");
            let data = fs::read(&file).unwrap();
            let meta = fs::metadata(&file).unwrap();
            assert_eq!(data, fs::read(&source).unwrap(), "{name}");
            assert_eq!(
                meta.mode() & 0o111,
                fs::metadata(source).unwrap().mode() & 0o111,
                "{name}"
            );
            installed.push((file, meta.ino()));
            if !RECOVERY.lines().any(|s| s == name) {
                material.update(name);
                material.update([0, (meta.mode() & 0o111) as u8]);
                material.update(Sha256::digest(data));
            }
        }
        assert_eq!(installed.len(), 151 + 183);
        if env::var_os("COMPILED_JUDGE_TEST_PAYLOAD").is_some() {
            // #858 and the authenticated runtime have identical originals.
            assert_eq!(
                format!("{:x}", material.finalize()),
                "9e71e08a65345953dfc8c128143ac5b3f1ce379fd278f3abed083c43c3fd4246"
            );
        }
        for space in SPACES {
            assert_eq!(
                fs::read(f.host.join(space).join(".lake/package-overrides.json")).unwrap(),
                b"live Reg lock"
            );
        }
        if measured.is_some() {
            for name in ["dotnet", "python3", "targets"] {
                symlink(env::current_exe().unwrap(), f.bin.join(name)).unwrap();
            }
            fs::write(
                f.host.parent().unwrap().join("report_progress.py"),
                "control",
            )
            .unwrap();
            for lane in [WORK, FINAL] {
                let output = f.launch(lane).output().unwrap();
                Fixture::assert_run(output.clone(), 0, "");
                assert_eq!(output.stdout, format!("{}\n", lane[0]).as_bytes());
            }
        }
        let guard = File::open(f.host.join(CACHE).join("install.lock")).unwrap();
        guard.lock_shared().unwrap();
        let warm = f.prepare().output().unwrap();
        assert!(warm.status.success(), "{warm:?}");
        assert_eq!(warm.stdout, cold.stdout);
        for (file, inode) in installed {
            assert_eq!(fs::metadata(file).unwrap().ino(), inode);
        }
        fs::remove_file(f.host.join(PROBE)).unwrap();
        f.refuse(
            &mut f.prepare(),
            "tools installation guard is busy or unavailable",
        );
        guard.unlock().unwrap();
        f.refuse(
            f.prepare().env("INDEXED", PROBE),
            "restore the indexed host path",
        );
        Fixture::assert_run(f.prepare().output().unwrap(), 0, "");
        assert_eq!(fs::read_dir(f.host.join(CACHE)).unwrap().count(), 1);
    }

    fn report_producer_conflicts() {
        let f = Fixture::report();
        let source = f.package.join(PUBLISH);
        let original = f.package.join("saved");
        fs::rename(&source, &original).unwrap();
        f.refuse(
            f.prepare().env("PREPARE_FAIL", "1"),
            "prepare Reg workspace",
        );
        f.refuse(&mut f.prepare(), PUBLISH);
        symlink(&original, &source).unwrap();
        f.refuse(&mut f.prepare(), "expected a regular file");
        fs::remove_file(&source).unwrap();
        let fifo = std::ffi::CString::new(source.as_os_str().as_encoded_bytes()).unwrap();
        // SAFETY: NUL-terminated path in this fixture.
        assert_eq!(unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) }, 0);
        f.refuse(&mut f.prepare(), "expected a regular file");
        fs::remove_file(&source).unwrap();
        fs::rename(&original, &source).unwrap();
        f.refuse(
            f.prepare().env("INDEXED", PUBLISH),
            "restore the indexed host path",
        );
        assert!(!f.host.join("tools").exists());

        let dest = f.host.join(PUBLISH);
        fs::create_dir_all(dest.parent().unwrap()).unwrap();
        fs::write(&dest, "local edit").unwrap();
        f.refuse(&mut f.prepare(), "runtime file collision");
        assert_eq!(fs::read(&dest).unwrap(), b"local edit");
        fs::copy(&source, &dest).unwrap();
        let mode = fs::metadata(&source).unwrap().mode() ^ 0o100;
        fs::set_permissions(&dest, fs::Permissions::from_mode(mode)).unwrap();
        f.refuse(&mut f.prepare(), "runtime file collision");
        assert_eq!(fs::metadata(&dest).unwrap().mode(), mode);
        assert!(!f.host.join(NATIVE).exists());
        assert!(!f.host.join(PROBE).exists());
        fs::remove_file(&dest).unwrap();
        Fixture::assert_run(f.prepare().output().unwrap(), 0, "");
        assert_eq!(fs::read(&dest).unwrap(), fs::read(&source).unwrap());
        fs::remove_file(f.host.join(UTILITY)).unwrap();
        let guard = File::open(f.host.join(CACHE).join("install.lock")).unwrap();
        guard.lock_shared().unwrap();
        f.refuse(
            &mut f.prepare(),
            "tools installation guard is busy or unavailable",
        );
        guard.unlock().unwrap();
        Fixture::assert_run(f.prepare().output().unwrap(), 0, "");
        assert!(f.host.join(UTILITY).is_file());
    }

    fn report_host_argument() {
        let f = Fixture::report();
        let cwd = f.host.parent().unwrap();
        let receipt = cwd.join("output");
        symlink(&f.host, cwd.join("--live")).unwrap();
        for host in ["", "--live"] {
            let result = Command::new(f.package.join(RUNTIME))
                .current_dir(cwd)
                .env_clear()
                .env("PATH", &f.bin)
                .env("GITHUB_OUTPUT", &receipt)
                .args(["--host-root", host, "report-worker", "prepare"])
                .output()
                .unwrap();
            assert!(result.stdout.is_empty());
            Fixture::assert_run(result, 2, "Usage:");
            assert!(!receipt.exists());
            assert!(!f.host.join("build").exists());
            assert!(!f.host.join("tools").exists());
        }
    }

    fn report_refusals() {
        let f = Fixture::report();
        let issuer = f.host.join("Meta/tools-release.json");
        let facets = f.package.join(FACETS);
        let saved = fs::read(&facets).unwrap();
        fs::remove_file(&facets).unwrap();
        fs::write(&issuer, "{}").unwrap();
        f.refuse(f.prepare().arg("extra"), FACETS);
        fs::write(facets, saved).unwrap();
        f.refuse(f.prepare().arg("extra"), "expected report-worker prepare");
        f.refuse(
            &mut f.prepare(),
            "historical Report sources use their pinned workspace",
        );
        assert!(!f.host.join(CACHE).exists());
        fs::remove_file(&issuer).unwrap();
        symlink("missing", &issuer).unwrap();
        f.refuse(&mut f.prepare(), "expected a regular file");
        fs::remove_file(&issuer).unwrap();

        fs::create_dir_all(f.host.join(CACHE)).unwrap();
        let lock = File::create(f.host.join(CACHE).join("install.lock")).unwrap();
        lock.lock().unwrap();
        let interface = f.host.join("custom mise/config/reg-interface.toml");
        fs::remove_file(&interface).unwrap();
        f.refuse(&mut f.prepare(), "reg-interface.toml");
        fs::write(&interface, "pin").unwrap();
        f.refuse(
            &mut f.prepare(),
            "tools installation guard is busy or unavailable",
        );
        lock.unlock().unwrap();

        let recovery = f.package.join("recovery-sources.txt");
        let files = f.package.join("runtime-files.txt");
        fs::write(&files, "changed").unwrap();
        fs::write(&recovery, "changed").unwrap();
        f.refuse(&mut f.prepare(), "package recovery source manifest differs");
        fs::write(&recovery, RECOVERY).unwrap();
        f.refuse(&mut f.prepare(), "package source manifest differs");
        let manifest = report_manifest();
        let mut reordered: Vec<_> = manifest.lines().collect();
        reordered.swap(0, 1);
        for wrong in [
            FILES.to_owned(),
            manifest.trim_end().to_owned(),
            manifest.split_once('\n').unwrap().1.to_owned(),
            format!("{manifest}{ROOTS}\n"),
            format!("{manifest}{RECOVERY}"),
            format!("{manifest}tools/scripts/worktree/lean-cache-ensure.sh\n"),
            format!("{}\n", reordered.join("\n")),
        ] {
            fs::write(&files, wrong).unwrap();
            f.refuse(
                f.prepare().env("PREPARE_FAIL", "1"),
                "package source manifest differs",
            );
            assert!(!f.host.join("tools").exists());
        }
        fs::write(&files, manifest).unwrap();
        let late = f.package.join(ROOTS);
        let saved = fs::read(&late).unwrap();
        fs::remove_file(&late).unwrap();
        f.refuse(
            f.prepare().env("PREPARE_FAIL", "1"),
            "prepare Reg workspace",
        );
        f.refuse(&mut f.prepare(), ROOTS);
        fs::write(&late, saved).unwrap();
        f.refuse(
            f.prepare().env("ADD_ISSUER", "1"),
            "compiler recovery requires the installed tools archive",
        );
        fs::remove_file(issuer).unwrap();
        assert!(!f.host.join("tools").exists());
        let manifest = f.host.join("tools/lean-inspector/lake-manifest.json");
        Fixture::assert_run(
            f.prepare().env("CHANGE_STAGE", "1").output().unwrap(),
            0,
            "",
        );
        assert_eq!(fs::read(&manifest).unwrap(), b"Reg replacement");
        f.refuse(&mut f.prepare(), "runtime file collision");
        assert_eq!(fs::read(&manifest).unwrap(), b"Reg replacement");
        fs::remove_file(&manifest).unwrap();
        Fixture::assert_run(f.prepare().output().unwrap(), 0, "");
        assert_eq!(fs::read_dir(f.host.join(CACHE)).unwrap().count(), 1);
    }

    fn report_output() {
        use std::os::unix::ffi::OsStrExt;
        let mut f = Fixture::report();
        let original = f.package.clone();
        for (bytes, reason) in [
            (b"a\nb".as_slice(), "contains a newline"),
            (b"a\rb", "contains a newline"),
            // APFS rejects non-UTF-8 file names before the worker can start.
            #[cfg(target_os = "linux")]
            (b"a\xff", "must be UTF-8"),
        ] {
            f.package = original.with_file_name(OsStr::from_bytes(bytes));
            fs::rename(&original, &f.package).unwrap();
            f.refuse(&mut f.prepare(), &format!("tools path {reason}"));
            let result = f.prepare().output().unwrap();
            assert!(result.stdout.is_empty());
            Fixture::assert_run(result, 1, &format!("Report reader path {reason}"));
            fs::rename(&f.package, &original).unwrap();
        }
        f.package = original;
        Fixture::assert_run(f.prepare().output().unwrap(), 0, "");
    }

    const JUDGE_SOURCE: &str = "tools/lean-inspector/Inspector.lean";

    fn cold_warm_clean() {
        let f = Fixture::judge();
        assert!(!f.package.join("managed").exists());
        fs::create_dir_all(f.host.join("tools/local")).unwrap();
        fs::write(f.host.join("tools/local/notes"), "unrelated").unwrap();
        symlink("notes", f.host.join("tools/local/reference")).unwrap();
        let exact = f.host.join(JUDGE_SOURCE);
        fs::create_dir_all(exact.parent().unwrap()).unwrap();
        fs::copy(f.package.join(JUDGE_SOURCE), &exact).unwrap();
        let inode = fs::metadata(&exact).unwrap().ino();
        for _ in 0..2 {
            Fixture::assert_run(
                f.runtime()
                    .env("INDEXED", JUDGE_SOURCE)
                    .env("EXPECT_INVENTORY", "/caller inventory")
                    .env("TRURETURING_INTERFACE_INVENTORY", "/caller inventory")
                    .env("_TRURETURING_COMPILED_JUDGE_MAKE_PATH", "/stale")
                    .env("_TRURETURING_COMPILED_JUDGE_MAKE_ROOT", &f.host)
                    .env("LEAN_SRC_PATH", "/another/worktree")
                    .env("LEAN_PATH", "/another/worktree")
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
        let manifest = fs::read_to_string(f.package.join("runtime-files.txt")).unwrap();
        let mut installed = 0;
        for name in manifest.lines() {
            if name == "LICENSE" || name == crate::lake_inputs::MAIN {
                assert!(!f.host.join(name).exists(), "{name}");
            } else {
                assert_eq!(
                    fs::read(f.host.join(name)).unwrap(),
                    fs::read(f.package.join(name)).unwrap(),
                    "{name}"
                );
                installed += 1;
            }
        }
        assert_eq!(installed, 145);
        for name in [
            PROBE,
            GIT_ADAPTER,
            NATIVE,
            UTILITY,
            "tools/lean-inspector/tests",
        ] {
            assert!(!f.host.join(name).exists(), "{name}");
        }
        assert_eq!(fs::read_dir(f.host.join(CACHE)).unwrap().count(), 1);
    }

    fn refusals_and_recovery() {
        let f = Fixture::judge();
        let pin = f.host.join("Meta/tools-release.json");
        symlink("missing", &pin).unwrap();
        Fixture::assert_run(f.invoke(), 1, "Meta/tools-release.json is present");
        fs::remove_file(&pin).unwrap();
        fs::write(&pin, "{}").unwrap();
        for entry in ["ensure-cache", "fetch-mathlib"] {
            for args in [&[entry][..], &[entry, "extra"]] {
                let output = f.runtime().args(args).output().unwrap();
                assert!(output.stdout.is_empty());
                Fixture::assert_run(output, 2, "Usage:");
            }
        }
        for args in [
            &[][..],
            &["build", "Reg"],
            &["read-dependencies", "request"],
            &["frozen-refresh"],
        ] {
            Fixture::assert_run(
                f.runtime().args(args).output().unwrap(),
                1,
                "Meta/tools-release.json is present",
            );
        }
        assert!(!f.host.join(CACHE).exists());
        assert!(!f.host.join("tools").exists());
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
            f.runtime().env("INDEXED", JUDGE_SOURCE).output().unwrap(),
            1,
            "restore the indexed host path",
        );
        assert!(!f.host.join("tools").exists());

        let list = f.package.join("runtime-files.txt");
        let saved = f.package.join("saved");
        fs::rename(&list, &saved).unwrap();
        Fixture::assert_run(f.invoke(), 1, "runtime-files.txt");
        symlink(&saved, &list).unwrap();
        Fixture::assert_run(f.invoke(), 1, "runtime-files.txt");
        fs::remove_file(&list).unwrap();
        let names = fs::read_to_string(&saved).unwrap();
        for wrong in [
            names.trim_end().to_owned(),
            names.replace(JUDGE_SOURCE, PROBE),
            format!("{names}{JUDGE_SOURCE}\n"),
        ] {
            fs::write(&list, wrong).unwrap();
            Fixture::assert_run(f.invoke(), 1, "package source manifest");
        }
        fs::rename(&saved, &list).unwrap();
        let input = f.package.join(JUDGE_SOURCE);
        fs::rename(&input, &saved).unwrap();
        Fixture::assert_run(f.invoke(), 1, JUDGE_SOURCE);
        symlink(&saved, &input).unwrap();
        Fixture::assert_run(f.invoke(), 1, JUDGE_SOURCE);
        fs::remove_file(&input).unwrap();
        fs::rename(&saved, &input).unwrap();
        assert!(!f.host.join("tools").exists());
        assert!(!f.host.join("judge-order").exists());

        let owned = f.host.join(JUDGE_SOURCE);
        fs::create_dir_all(owned.parent().unwrap()).unwrap();
        fs::write(&owned, "user change").unwrap();
        Fixture::assert_run(f.invoke(), 1, "runtime file collision");
        assert_eq!(fs::read(&owned).unwrap(), b"user change");
        fs::remove_file(&owned).unwrap();
        symlink(f.package.join(JUDGE_SOURCE), &owned).unwrap();
        Fixture::assert_run(f.invoke(), 1, "runtime file collision");
        fs::remove_file(&owned).unwrap();
        fs::copy(f.package.join(JUDGE_SOURCE), &owned).unwrap();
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

    fn frozen_reader_entry() {
        let f = Fixture::judge();
        let verb = "read-frozen-dependencies";
        for args in [
            &[verb][..],
            &[verb, "request"],
            &[verb, "request", "out", "extra"],
        ] {
            Fixture::assert_run(
                f.runtime().args(args).output().unwrap(),
                2,
                "read-frozen-dependencies REQUEST OUTPUT",
            );
        }
        let run = || f.runtime().args([verb, "request", "out"]).output().unwrap();
        Fixture::assert_run(run(), 1, "expected a regular file");
        fs::write(f.host.join("request"), br#"["D5.X"]"#).unwrap();
        fs::write(f.host.join("out"), "prior").unwrap();
        Fixture::assert_run(run(), 1, "occupied frozen destination");
        assert_eq!(fs::read(f.host.join("out")).unwrap(), b"prior");
        let install = File::open(f.host.join(CACHE).join("install.lock")).unwrap();
        install.try_lock().unwrap();
        Fixture::assert_run(run(), 1, "installation guard is busy");
        drop(install);
        let writer = File::open(&f.host).unwrap();
        writer.try_lock().unwrap();
        for home in [&f.host, &f.bin] {
            let output = f
                .runtime()
                .env("HOME", home)
                .args([verb, "request", "out"])
                .output()
                .unwrap();
            Fixture::assert_run(output, 1, "Lake output is busy");
        }
        drop(writer);
        Fixture::assert_run(run(), 1, "occupied frozen destination");
    }

    fn frozen_entry() {
        let f = Fixture::judge();
        let profile = f.host.join("Meta/frozen-refresh");
        let general = f.host.parent().unwrap().join("frozen");
        Fixture::general_package(&general);
        let launch = || {
            let mut cmd = f.launcher(&general.join(RUNTIME));
            cmd.env("FAKE_PACKAGE", &general);
            cmd
        };
        let call = || launch().arg("frozen-refresh").output().unwrap();
        for args in [
            &["other"][..],
            &["prepare-cache"],
            &["prepare-cache", "--regenerate"],
        ] {
            Fixture::assert_run(f.runtime().args(args).output().unwrap(), 2, "--host-root");
            assert!(!f.host.join("tools").exists());
        }
        Fixture::assert_run(
            f.runtime()
                .args(["frozen-refresh", "extra"])
                .output()
                .unwrap(),
            2,
            "--host-root",
        );
        Fixture::assert_run(launch().output().unwrap(), 1, "package source manifest");
        let selection = f.host.join("selection");
        fs::write(&selection, r#"{"roots":[],"members":[]}"#).unwrap();
        for args in [
            &["frozen-refresh"][..],
            &["restore-published-reports", "targets"],
            &["restore-pr-reports", selection.to_str().unwrap()],
        ] {
            Fixture::assert_run(
                f.runtime().args(args).output().unwrap(),
                1,
                "package source manifest",
            );
        }
        assert!(!f.host.join("tools").exists());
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

        fs::copy(general.join(project), &project_path).unwrap();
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

    const TEST_TARGETS: [&str; 5] = [
        "Reg.Example",
        "argument with space",
        "LeanInformationAudit.A",
        "regInspector/Y",
        "argument with space",
    ];

    fn wait_for_root(child: &mut process::Child) {
        let mut first = String::new();
        BufReader::new(child.stdout.as_mut().unwrap())
            .read_line(&mut first)
            .unwrap();
        assert_eq!(first, "root\n");
    }

    fn cancel(child: &mut process::Child, signal: i32) {
        let start = std::time::Instant::now();
        // SAFETY: this process owns the unreaped launcher child.
        assert_eq!(unsafe { libc::kill(child.id() as i32, signal) }, 0);
        assert_eq!(child.wait().unwrap().code(), Some(128 + signal));
        assert!(start.elapsed() < std::time::Duration::from_secs(2));
    }

    fn read_dependencies() {
        let mut f = Fixture::new();
        if let Some(package) = env::var_os("LAKE_TEST_PAYLOAD") {
            f.package = package.into();
            assert!(!f.package.join("managed").exists());
            assert!(!f.package.join("tools/scripts").exists());
            assert!(f
                .package
                .join("tools/lean-inspector/DependencyReadoutMain.lean")
                .is_file());
        }
        let dir = "compiled-dependencies-1Abc92";
        let tmp = f.host.join(".lake").join(dir);
        fs::create_dir_all(&tmp).unwrap();
        let read = || {
            let mut c = f.runtime();
            c.env("HOME", f.host.parent().unwrap())
                .arg("read-dependencies");
            c
        };
        Fixture::assert_run(read().output().unwrap(), 2, "Usage:");
        Fixture::assert_run(read().args([dir, dir]).output().unwrap(), 2, "Usage:");
        for bad in [
            "compiled-dependencies-",
            "compiled-dependencies-a/",
            "compiled-dependencies-a/..",
            "other",
        ] {
            Fixture::assert_run(read().arg(bad).output().unwrap(), 1, "request directory");
        }
        let run = || {
            let mut c = read();
            c.arg(dir);
            c
        };
        if env::var_os("LAKE_TEST_PAYLOAD").is_none() {
            Fixture::assert_run(run().output().unwrap(), 1, "package source manifest");
            return;
        }
        let link = f.host.join(".lake/compiled-dependencies-link");
        symlink(&tmp, &link).unwrap();
        Fixture::assert_run(
            read().arg(link.file_name().unwrap()).output().unwrap(),
            1,
            "expected a directory",
        );
        let input = tmp.join("request.json");
        symlink(f.host.join("Makefile"), &input).unwrap();
        Fixture::assert_run(run().output().unwrap(), 1, "regular file");
        fs::remove_file(&input).unwrap();
        fs::write(&input, "query").unwrap();
        Fixture::assert_run(run().output().unwrap(), 1, "dependencyReadout");
        let bin = f.host.join(".lake/build/lean-inspector/producer/bin");
        fs::create_dir_all(&bin).unwrap();
        let prog = bin.join("dependencyReadout");
        symlink(f.host.join("Makefile"), &prog).unwrap();
        Fixture::assert_run(run().output().unwrap(), 1, "regular file");
        fs::remove_file(&prog).unwrap();
        fs::write(&prog, "compiled").unwrap();
        Fixture::assert_run(run().output().unwrap(), 1, "not executable");
        fs::remove_file(&prog).unwrap();
        symlink(env::current_exe().unwrap(), f.bin.join("lake")).unwrap();
        let profile = f.host.join("Meta/lean-build-workspace");
        fs::create_dir(&profile).unwrap();
        fs::write(profile.join("mise.toml"), "planner pin").unwrap();
        let built = f
            .runtime()
            .env("HOME", f.host.parent().unwrap())
            .args(["build", "leanInspector/dependencyReadout", "Example"])
            .output()
            .unwrap();
        Fixture::assert_run(built, 0, "");
        assert!(prog.is_file());
        let out = tmp.join("raw.json");
        Fixture::assert_run(run().env("FAIL_READ", "1").output().unwrap(), 47, "");
        assert!(!out.exists());
        Fixture::assert_run(run().output().unwrap(), 0, "");
        Fixture::assert_run(run().output().unwrap(), 1, "destination already exists");
        assert_eq!(fs::read(out).unwrap(), b"facts");
        assert!(!fs::read_dir(&f.host).unwrap().any(|entry| entry
            .unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".lean-build-")));
        // Damage only a private fixture, never the supplied release.
        let broken = Fixture::new();
        fs::copy(
            f.package.join("runtime-files.txt"),
            broken.package.join("runtime-files.txt"),
        )
        .unwrap();
        let try_bad = || {
            broken
                .runtime()
                .env("HOME", broken.host.parent().unwrap())
                .args(["read-dependencies", dir])
                .output()
                .unwrap()
        };
        Fixture::assert_run(try_bad(), 1, "DependencyReadoutMain.lean");
        fs::write(
            broken
                .package
                .join("tools/lean-inspector/DependencyReadoutMain.lean"),
            "incomplete",
        )
        .unwrap();
        Fixture::assert_run(try_bad(), 1, "readout source mismatch");
        assert!(!f.host.join("tools").exists());
        assert!(!f.host.join(CACHE).exists());
    }

    fn public_build_entry() {
        let f = Fixture::new();
        let profile = f.host.join("Meta/lean-build-workspace");
        fs::create_dir(&profile).unwrap();
        fs::write(profile.join("mise.toml"), "planner pin").unwrap();
        fs::write(f.host.join("Reg/lakefile.toml"), "reg").unwrap();
        fs::remove_file(f.package.join("managed/StrataLint.Lean.dll")).unwrap();
        fs::remove_file(f.package.join(PROBE)).unwrap();
        let build = || {
            let mut cmd = f.runtime();
            cmd.arg("build")
                .env("HOME", f.host.parent().unwrap())
                .env("LEAN_SKIP_LOCK", "1")
                .env("FULL_BUILD", "0")
                .env("STRATALINT_WARM_DONOR", "1")
                .env("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY", "absent");
            cmd
        };
        Fixture::assert_run(
            build().output().unwrap(),
            2,
            "full build requires explicit FULL_BUILD=1",
        );
        for arg in ["", " \t", "\u{b}", "--help"] {
            Fixture::assert_run(build().arg(arg).output().unwrap(), 2, "empty module target");
        }
        let named = || {
            let mut c = build();
            c.args(TEST_TARGETS);
            c
        };
        Fixture::assert_run(named().env("PLAN_FAIL", "1").output().unwrap(), 73, "");
        Fixture::assert_run(
            named().env("PREPARE_FAIL", "1").output().unwrap(),
            1,
            "prepare Reg workspace",
        );
        if let Some(denied) = without_read(&f.host, || named().output().unwrap()) {
            assert!(denied.stdout.is_empty());
            Fixture::assert_run(
                denied,
                1,
                &format!("Access to the path '{}' is denied.", f.host.display()),
            );
        }
        Fixture::assert_run(named().output().unwrap(), 127, "lake");
        let lake = f.bin.join("lake");
        fs::write(&lake, "blocked").unwrap();
        Fixture::assert_run(named().output().unwrap(), 126, "lake");
        fs::set_permissions(&lake, fs::Permissions::from_mode(0o755)).unwrap();
        for text in ["", "echo unexpected\nexit 0\n"] {
            fs::write(&lake, text).unwrap();
            let invalid = named().output().unwrap();
            assert!(invalid.stdout.is_empty());
            Fixture::assert_run(invalid, 126, "lake");
        }
        fs::remove_file(&lake).unwrap();
        symlink(env::current_exe().unwrap(), &lake).unwrap();
        let truncated = named().env("TRUNCATE_PLAN", "1").output().unwrap();
        assert!(truncated.stdout.is_empty());
        Fixture::assert_run(truncated, 2, "incomplete Lake invocation");
        let failure = named().env("FAIL_REG", "1").output().unwrap();
        assert_eq!(failure.stdout, b"root\nReg\n");
        Fixture::assert_run(failure, 47, "");
        Fixture::assert_run(
            named().env("INTERRUPT_LAKE", "1").output().unwrap(),
            143,
            "",
        );
        let mut interrupted = named()
            .env("WAIT_FOR_STOP", "1")
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        wait_for_root(&mut interrupted);
        cancel(&mut interrupted, libc::SIGTERM);

        let mut preparing = named().env("BLOCK_PREPARE", "1").spawn().unwrap();
        let start = std::time::Instant::now();
        while !f.host.join("preparing").exists() {
            assert!(preparing.try_wait().unwrap().is_none());
            assert!(start.elapsed() < std::time::Duration::from_secs(8));
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        let guard = File::open(&f.host).unwrap();
        guard.try_lock().unwrap();
        cancel(&mut preparing, libc::SIGTERM);
        guard.unlock().unwrap();
        // output() drains inherited pipes, so a surviving grandchild will
        // have written its sentinel by the time this assertion is reached.
        Fixture::assert_run(named().env("LEAVE_CHILD", "1").output().unwrap(), 47, "");
        assert!(!f.host.join("late output").exists());
        let measured = named()
            .env("CHECK_WRITER", "1")
            .env("FULL_BUILD", "1")
            .output()
            .unwrap();
        Fixture::assert_run(measured.clone(), 0, "");
        assert_eq!(measured.stdout, b"root\nReg\nlean-inspector-reg\n");
        let full = build().env("FULL_BUILD", "1").output().unwrap();
        Fixture::assert_run(full.clone(), 0, "");
        assert_eq!(
            full.stdout,
            b"root\nlean-inspector\nReg\nlean-inspector-reg\n"
        );
        assert!(!f.host.join("tools").exists());
        assert!(!f.host.join(CACHE).exists());
        assert!(fs::read_dir(&f.host).unwrap().all(|e| !e
            .unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".lean-build-")));
        assert!(!f.host.parent().unwrap().join(".cache").exists());
        symlink(f.host.join("D5"), f.host.join(".lake")).unwrap();
        Fixture::assert_run(named().output().unwrap(), 1, "expected a directory");
    }

    fn judge_batch() {
        let f = Fixture::judge();
        let order = f.host.join("judge-order");
        let check = |expected: &str| {
            assert_eq!(fs::read_to_string(&order).unwrap(), expected);
            fs::remove_file(&order).unwrap();
            File::open(&f.host).unwrap().try_lock().unwrap();
        };
        for source in [f.bin.clone(), f.host.join("missing")] {
            Fixture::assert_run(
                f.runtime()
                    .env("STRATALINT_NATIVE_SOURCE_ROOT", source)
                    .output()
                    .unwrap(),
                1,
                "STRATALINT_NATIVE_SOURCE_ROOT",
            );
            assert!(!order.exists() && !f.host.join("tools").exists());
        }
        for plan in ["reordered", "wrong-workspace", "split"] {
            Fixture::assert_run(
                f.runtime().env("JUDGE_PLAN", plan).output().unwrap(),
                2,
                "ordered four-target",
            );
            assert!(!order.exists());
        }
        Fixture::assert_run(f.runtime().env("PLAN_FAIL", "1").output().unwrap(), 73, "");
        assert!(!order.exists());
        for (phase, exit, reason, events) in [
            ("build", 42, "", "build\n"),
            ("missing", 1, "compiledJudgeTests", "build\n"),
            ("symlink", 1, "expected a regular file", "build\n"),
            ("missing-lib", 1, "missing judge library", "build\n"),
            ("linked-lib", 1, "expected a directory", "build\n"),
            (
                "mode",
                1,
                "inputDiscovery is not executable",
                "build\ncompiled\n",
            ),
            (
                "double",
                47,
                "missing compiled fixture binding",
                "build\ncompiled\n",
            ),
            (
                "judge",
                47,
                "missing compiled fixture binding",
                "build\ncompiled\n",
            ),
            ("signal", 143, "", "build\ncompiled\n"),
            ("orphan", 49, "", "build\ncompiled\n"),
        ] {
            Fixture::assert_run(
                f.runtime().env("JUDGE_FAILURE", phase).output().unwrap(),
                exit,
                reason,
            );
            check(events);
            if phase == "linked-lib" {
                Fixture::assert_run(f.invoke(), 1, "expected a directory");
                assert!(!order.exists());
                fs::remove_file(f.host.join(JUDGE_LIBRARY)).unwrap();
            }
            if phase == "symlink" {
                Fixture::assert_run(f.invoke(), 1, "expected a regular file");
                assert!(!order.exists());
                fs::remove_file(f.host.join(JUDGE_PROGRAM)).unwrap();
            }
            assert!(!f.host.join("late").exists());
        }
        {
            let other = Fixture::judge();
            let writer = File::open(&other.host).unwrap();
            writer.try_lock().unwrap();
            let path = f.host.join(JUDGE_LIBRARY).join("Other.olean");
            symlink(other.host.join("D5/untracked.lean"), &path).unwrap();
            Fixture::assert_run(f.invoke(), 1, "unexpected judge library entry");
            assert!(!order.exists());
            fs::remove_file(path).unwrap();
        }
        for signal in [libc::SIGINT, libc::SIGTERM] {
            let mut cmd = f
                .runtime()
                .env("JUDGE_FAILURE", "hold")
                .stdout(Stdio::piped())
                .spawn()
                .unwrap();
            wait_for_root(&mut cmd);
            assert!(matches!(
                File::open(&f.host).unwrap().try_lock(),
                Err(fs::TryLockError::WouldBlock)
            ));
            cancel(&mut cmd, signal);
            // The late writer inherits stdout. EOF also accounts for that child.
            assert_eq!(
                BufReader::new(cmd.stdout.take().unwrap())
                    .read_line(&mut String::new())
                    .unwrap(),
                0
            );
            assert!(!f.host.join("late").exists());
            check("build\ncompiled\n");
        }
        for input in ["live revision one", "changed and untracked"] {
            fs::write(f.host.join("D5/untracked.lean"), input).unwrap();
            Fixture::assert_run(
                f.runtime()
                    .env("STRATALINT_NATIVE_SOURCE_ROOT", f.host.join("D5/.."))
                    .output()
                    .unwrap(),
                0,
                "",
            );
            check("build\ncompiled\ncapacity\n");
        }
        assert!(!f.host.join("late").exists());
    }

    fn capacity_budget() {
        let f = Fixture::judge();
        let path = f.host.join("compute budget");
        let invoke = || {
            let mut cmd = f.runtime();
            cmd.env("STRATALINT_CI_COMPUTE_BUDGET", &path);
            cmd
        };
        Fixture::assert_run(invoke().output().unwrap(), 2, "CI_COMPUTE_ERROR");
        for invalid in ["NaN", "inf", "-1", "21601", ""] {
            fs::write(&path, invalid).unwrap();
            Fixture::assert_run(invoke().output().unwrap(), 2, "invalid remaining");
            assert_eq!(fs::read_to_string(&path).unwrap(), invalid);
        }
        fs::write(&path, "0").unwrap();
        Fixture::assert_run(invoke().output().unwrap(), 124, "BUDGET_EXHAUSTED");
        let lock = File::open(&path).unwrap();
        lock.try_lock().unwrap();
        Fixture::assert_run(invoke().output().unwrap(), 2, "CI_COMPUTE_ERROR");
        Fixture::assert_run(
            invoke()
                .env("STRATALINT_CI_COMPUTE_ACTIVE", "1")
                .output()
                .unwrap(),
            0,
            "",
        );
        drop(lock);
        let left = || fs::read_to_string(&path).unwrap().parse::<f64>().unwrap();
        for status in [0, 41, 124, 137] {
            fs::write(&path, "21600").unwrap();
            Fixture::assert_run(
                invoke()
                    .env("STRATALINT_CI_COMPUTE_ACTIVE", "01")
                    .env("EXPECT_BUDGET", "1")
                    .env("DRIVER_STATUS", status.to_string())
                    .output()
                    .unwrap(),
                status,
                "CI_COMPUTE ",
            );
            assert!(left() < 21600.0);
            assert_eq!(left() == 0.0, matches!(status, 124 | 137));
        }
        for signal in [libc::SIGINT, libc::SIGTERM] {
            fs::write(&path, "90").unwrap();
            let mut cmd = invoke()
                .env("EXPECT_BUDGET", "1")
                .env("CANCEL_CAPACITY", "1")
                .stdout(Stdio::piped())
                .spawn()
                .unwrap();
            wait_for_root(&mut cmd);
            cancel(&mut cmd, signal);
            assert_eq!(
                BufReader::new(cmd.stdout.take().unwrap())
                    .read_line(&mut String::new())
                    .unwrap(),
                0
            );
            assert_eq!(left(), 0.);
            assert!(!f.host.join("late").exists());
            File::open(&f.host).unwrap().try_lock().unwrap();
            assert_eq!(fs::read_dir(f.host.join(CACHE)).unwrap().count(), 1);
        }
        fs::write(&path, "0.25").unwrap();
        Fixture::assert_run(
            invoke()
                .env("EXPECT_BUDGET", "1")
                .env("OVER_BUDGET", "1")
                .output()
                .unwrap(),
            124,
            "CI_COMPUTE ",
        );
        assert_eq!(left(), 0.);
        assert_eq!(fs::read_dir(f.host.join(CACHE)).unwrap().count(), 1);
        File::open(&f.host).unwrap().try_lock().unwrap();
    }

    fn exits_and_shared_snapshot() {
        let f = Fixture::judge();
        Fixture::assert_run(
            f.runtime().env("DRIVER_STATUS", "41").output().unwrap(),
            41,
            "driver diagnostic",
        );
        Fixture::assert_run(f.runtime().env("TERMINATE", "1").output().unwrap(), 143, "");

        shared_snapshot(&f, || f.runtime(), true);

        let shadow = f.host.join("shadow");
        fs::create_dir(&shadow).unwrap();
        let denied = shadow.join(DRIVER);
        fs::write(&denied, "wrong executable").unwrap();
        fs::set_permissions(&denied, fs::Permissions::from_mode(0o001)).unwrap();
        // A privileged process can execute a file with just the other bit.
        if rustix::fs::access(&denied, rustix::fs::Access::EXEC_OK).is_err() {
            let path = env::join_paths([&shadow, &f.bin]).unwrap();
            Fixture::assert_run(f.runtime().env("PATH", path).output().unwrap(), 0, "");
        }

        fs::remove_file(f.bin.join(DRIVER)).unwrap();
        let path = env::join_paths([f.bin.clone(), f.bin.join("git")]).unwrap();
        let with_file = || f.runtime().env("PATH", &path).output().unwrap();
        Fixture::assert_run(f.invoke(), 127, DRIVER);
        Fixture::assert_run(with_file(), 127, DRIVER);
        fs::write(f.bin.join(DRIVER), "unexecutable").unwrap();
        Fixture::assert_run(f.invoke(), 126, DRIVER);
        Fixture::assert_run(with_file(), 126, DRIVER);
    }

    fn shared_snapshot(f: &Fixture, launch: impl Fn() -> Command, judge: bool) {
        let mut runtime = launch()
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
        // A second reader can share the installation. A judge also needs the checkout.
        if judge {
            Fixture::assert_run(
                launch().env("HOME", &f.bin).output().unwrap(),
                1,
                "Lake output is busy",
            );
        } else {
            Fixture::assert_run(launch().output().unwrap(), 0, "");
        }
        let mut release = runtime.stdin.take().unwrap();
        runtime.kill().unwrap();
        assert!(!runtime.wait().unwrap().success());
        assert!(matches!(
            writer.try_lock(),
            Err(fs::TryLockError::WouldBlock)
        ));
        if judge {
            assert!(matches!(
                File::open(&f.host).unwrap().try_lock(),
                Err(fs::TryLockError::WouldBlock)
            ));
        }
        release.write_all(b"release\n").unwrap();
        // The last child closes stdout on exit. Wait for it before asserting recovery.
        assert_eq!(output.read_line(&mut String::new()).unwrap(), 0);
        writer.lock().unwrap();
        writer.unlock().unwrap();
        Fixture::assert_run(launch().output().unwrap(), 0, "");
    }

    fn isolated_report_reader() {
        let temp = tempfile::tempdir().unwrap();
        let host = temp.path().join("host");
        let readers = temp.path().join("package");
        let scripts = host.join(".github/scripts");
        let shared = host.join("tools/scripts/worktree");
        for path in [&readers, &scripts, &shared] {
            fs::create_dir_all(path).unwrap();
        }
        let bootstrap = readers.join("restore_pr_reports.py");
        fs::write(&bootstrap, super::report_bootstrap()).unwrap();
        fs::write(
            shared.join("lean_release_test_service.py"),
            super::release_service(),
        )
        .unwrap();
        fs::write(shared.join("lean_module_remote.py"), "").unwrap();
        fs::write(
            shared.join("lean_generation_facets.py"),
            "raise RuntimeError('loaded older shared reader')",
        )
        .unwrap();
        fs::write(shared.join("activated.py"), "value = 42").unwrap();
        fs::write(
            readers.join("lean_generation_facets.py"),
            "from activated import value",
        )
        .unwrap();
        fs::write(scripts.join("restore_report_progress.py"), r#"
from pathlib import Path
import sys
sys.path.insert(0, str(Path.cwd() / "tools/scripts/worktree"))
from lean_generation_facets import value
from lean_release_test_service import Service
service = Service()
release = service.api("releases", payload='{"tag_name":"fixture-report"}')
assert service.api("releases/tags/fixture-report") == release
assert value == 42 and sys.argv[1:] == ["--actions-only", "--report-selection", "protected selection"]
sys.exit(17)
"#).unwrap();
        let result = Command::new("python3")
            .current_dir(host)
            .args(["-I", "-B"])
            .arg(bootstrap)
            .args([
                "--actions-only",
                "--report-selection",
                "protected selection",
            ])
            .output()
            .unwrap();
        Fixture::assert_run(result, 17, "");
    }

    fn published_report_restore() {
        for aggregate in [true, false] {
            let f = Fixture::new();
            symlink(env::current_exe().unwrap(), f.bin.join("python3")).unwrap();
            if aggregate {
                fs::write(
                    f.host.join("Meta/tools-release.json"),
                    "existing pinned tools",
                )
                .unwrap();
            }
            let targets = f.host.join("published targets");
            fs::write(&targets, "D5.A\n").unwrap();
            let invoke = |path: &Path| {
                f.runtime()
                    .env("LEAN_MODULE_ACTIONS_CACHE", "1")
                    .arg("restore-published-reports")
                    .arg(path)
                    .output()
                    .unwrap()
            };
            for path in [targets.as_path(), Path::new("published targets")] {
                Fixture::assert_run(invoke(path), 17, "");
            }
            if !aggregate {
                fs::remove_file(f.package.join(PR_FACETS)).unwrap();
                Fixture::assert_run(invoke(&targets), 1, "lean_generation_facets.py");
            }
        }
    }

    fn pr_report_selection() {
        for aggregate in [true, false] {
            let f = Fixture::new();
            symlink(env::current_exe().unwrap(), f.bin.join("python3")).unwrap();
            if aggregate {
                fs::write(
                    f.host.join("Meta/tools-release.json"),
                    "existing pinned tools",
                )
                .unwrap();
            }
            let selection = f.host.join("protected selection.json");
            let invoke = || {
                f.runtime()
                    .arg("restore-pr-reports")
                    .arg(&selection)
                    .output()
                    .unwrap()
            };
            for invalid in [
                r#"{"roots":["D5.A"],"members":[]}"#,
                r#"{"roots":["D5..A"],"members":["D5..A"]}"#,
                r#"{"roots":4,"members":[]}"#,
                r#"{"roots":[],"members":[false]}"#,
            ] {
                fs::write(&selection, invalid).unwrap();
                Fixture::assert_run(invoke(), 1, "invalid PR Report selection");
                assert!(!f
                    .host
                    .join("tools/scripts/worktree/lean_module_cache.py")
                    .exists());
            }
            for valid in [
                r#"{"roots":["D5.A","D5.A"],"members":["D5.A","Utility.One-2"]}"#,
                r#"{"roots":[],"members":[]}"#,
            ] {
                fs::write(&selection, valid).unwrap();
                let observed = invoke();
                assert_eq!(observed.stdout, b"consumed protected report selection\n");
                Fixture::assert_run(observed, 17, "");
            }
            if !aggregate {
                fs::remove_file(f.package.join("managed/StrataLint.Lean.dll")).unwrap();
                Fixture::assert_run(invoke(), 1, "managed/StrataLint.Lean.dll");
            }
        }
    }

    fn report_fact_inputs() {
        use sha2::{Digest, Sha256};
        let f = Fixture::new();
        let invoke = |command: &str, request: serde_json::Value| {
            let mut child = Command::new(f.package.join(RUNTIME))
                .arg(command)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child
                .stdin
                .take()
                .unwrap()
                .write_all(request.to_string().as_bytes())
                .unwrap();
            child.wait_with_output().unwrap()
        };
        let run = |request| invoke("report-fact-inputs", request);
        let own = "a".repeat(64);
        let request = serde_json::json!([null,
            {"A":["Compiler"],"Compiler":["B","external"],"B":[],"U":[],"V":[],"Bad":[],"Blocked":["Bad"]},
            {"A":["A"],"B":[],"U":["V"],"V":["U"],"Bad":[],"Blocked":[]},
            {"A":own,"B":own,"U":own,"V":own,"Bad":"X".repeat(64),"Blocked":own}
        ]);
        let result = run(request.clone());
        assert!(result.status.success(), "{result:?}");
        let answer: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
        let b = format!(
            "{:x}",
            Sha256::digest(format!(
                r#"["lean-report-root-facts-v1",null,"B","{own}",[]]"#
            ))
        );
        let a = format!(
            "{:x}",
            Sha256::digest(format!(
                r#"["lean-report-root-facts-v1",null,"A","{own}",[["B","{b}"]]]"#
            ))
        );
        assert_eq!(answer[0], serde_json::json!({"A":a,"B":b}));
        assert_eq!(answer[1]["A"], serde_json::json!(["B"]));
        let check = |request| invoke("report-assigned-facts", request);
        let lane = serde_json::json!([null, {"A":a}, {"A":own}, {"A":{"B":b}}]);
        let checked = check(lane.clone());
        assert!(checked.status.success(), "{checked:?}");
        let graph: serde_json::Value = serde_json::from_slice(&checked.stdout).unwrap();
        assert_eq!(graph, serde_json::json!([answer[0], {"A":["B"]}]));
        let mut wrong_producer = lane.clone();
        wrong_producer[0] = serde_json::json!(own);
        Fixture::assert_run(check(wrong_producer), 1, "protected input");
        let mut incomplete = lane.clone();
        incomplete[3] = serde_json::json!({});
        Fixture::assert_run(check(incomplete), 1, "incomplete");
        let mut conflict =
            serde_json::json!([null,{"A":a,"B":b},{"A":own,"B":own},{"A":{"B":b},"B":{}}]);
        assert!(check(conflict.clone()).status.success());
        conflict[3]["A"]["B"] = serde_json::json!(own);
        Fixture::assert_run(check(conflict), 1, "inconsistent");
        for parents in [
            serde_json::json!({"A":a}),
            serde_json::json!({"B..C":b}),
            serde_json::json!({"B":"A".repeat(64)}),
        ] {
            let mut bad = lane.clone();
            bad[3]["A"] = parents;
            Fixture::assert_run(check(bad), 1, "invalid or inconsistent");
        }
        let mut cyclic = request;
        cyclic[1]["B"] = serde_json::json!(["A"]);
        Fixture::assert_run(run(cyclic), 1, "cycle in compiler imports");
        let escaped =
            run(serde_json::json!([null,{"\u{1f600}":[]},{"\u{1f600}":[]},{"\u{1f600}":own}]));
        let answer: serde_json::Value = serde_json::from_slice(&escaped.stdout).unwrap();
        let digest = Sha256::digest(format!(
            r#"["lean-report-root-facts-v1",null,"\ud83d\ude00","{own}",[]]"#
        ));
        assert_eq!(answer[0]["\u{1f600}"], format!("{digest:x}"));
    }

    fn report_shards() {
        use flate2::{Compression, GzBuilder};
        use serde_json::json;
        use sha2::{Digest, Sha256};
        let f = Fixture::new();
        let key = "a".repeat(64);
        let mut manifest = serde_json::Map::new();
        let mut files = vec![];
        for name in ["A", "B"] {
            let paths: Vec<_> = [".zip", ".zip.hash", ".zip.trace"]
                .iter()
                .map(|s| format!("lean-inspector/modules/{name}{s}"))
                .collect();
            manifest.insert(
                name.to_owned(),
                json!({"build":".","report":true,"paths":paths}),
            );
            files.extend(paths);
        }
        let pack = |name: &str, n: usize| {
            let path = f.package.join(name);
            let compressed = GzBuilder::new()
                .filename(key.as_bytes())
                .write(Vec::new(), Compression::fast());
            let mut tar = tar::Builder::new(compressed);
            let mut add = |path: &str, bytes: &[u8]| {
                let mut header = tar::Header::new_gnu();
                header.set_size(bytes.len() as u64);
                header.set_mode(0o644);
                tar.append_data(&mut header, path, bytes).unwrap();
            };
            add(
                "shard-members.json",
                &serde_json::to_vec(&manifest).unwrap(),
            );
            for path in &files[..n] {
                add(path, b"report");
            }
            let raw = tar.into_inner().unwrap().finish().unwrap();
            fs::write(&path, &raw).unwrap();
            (path, raw.len(), format!("{:x}", Sha256::digest(raw)))
        };
        let (path, size, digest) = pack("one.tar.gz", files.len());
        let (incomplete, short, short_key) = pack("two.tar.gz", files.len() - 1);
        let link = f.package.join("link.tar.gz");
        std::os::unix::fs::symlink(&path, &link).unwrap();
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        for (i, (source, length, sha, fp)) in [
            (&path, size, &digest, &key),
            (&path, size + 1, &digest, &key),
            (&path, size, &key, &key),
            (&path, size, &digest, &digest),
            (&incomplete, short, &short_key, &key),
            (&link, size, &digest, &key),
        ]
        .into_iter()
        .enumerate()
        {
            let stage = f.package.join(format!("stage-{i}"));
            writeln!(
                input,
                "{}",
                json!([
                    "report-shard",
                    [source, length, sha, fp, ["A", "B"], ["A"], stage]
                ])
            )
            .unwrap();
        }
        let live = f.package.join("live");
        let stage = f.package.join("stage-0");
        fs::create_dir_all(live.join("lean-inspector/modules")).unwrap();
        fs::write(live.join(&files[0]), b"wrong!").unwrap();
        fs::write(live.join(&files[5]), b"trace").unwrap();
        let groups = json!({"A":manifest["A"]["paths"],"B":manifest["B"]["paths"]});
        let selected = json!({"A":manifest["A"]["paths"]});
        let rollback = f.package.join("rollback");
        let installed = f.package.join("installed");
        let unsafe_stage = f.package.join("unsafe");
        fs::create_dir_all(unsafe_stage.join("lean-inspector/modules")).unwrap();
        fs::write(unsafe_stage.join(&files[0]), b"report").unwrap();
        symlink(stage.join(&files[1]), unsafe_stage.join(&files[1])).unwrap();
        let collision = f.package.join("collision");
        fs::create_dir_all(collision.join("lean-inspector/modules")).unwrap();
        fs::write(collision.join(&files[0]), b"report").unwrap();
        fs::write(collision.join("preserve"), b"existing").unwrap();
        let projected = f.package.join("projected");
        let out = f.package.join("projected-build");
        let unsafe_lock = f.package.join("unsafe-lock");
        fs::create_dir_all(unsafe_lock.join("lean-inspector")).unwrap();
        symlink(
            collision.join("preserve"),
            unsafe_lock.join("lean-inspector/report-candidates.lock"),
        )
        .unwrap();
        let selection = json!([path, size, digest, key, ["A", "B"], ["A", "B"], projected]);
        let proof = json!({"projection":{"inputs":[],"module":"B"}});
        for request in [
            json!(["report-members", path]),
            json!(["report-members", link]),
            json!(["report-conflicts", [live, stage, groups, []]]),
            json!(["report-conflicts", [live, stage, groups, ["B"]]]),
            json!(["report-conflicts",[f.package,stage,{"A":["link.tar.gz"]},[]]]),
            json!(["report-install", [rollback, stage, groups, []]]),
            json!(["report-install", [rollback, unsafe_stage, selected, []]]),
            json!(["report-install", [rollback, stage, {"A":["outside"]}, []]]),
            json!(["report-install", [collision, unsafe_stage, selected, []]]),
            json!(["report-install", [live, stage, selected, []]]),
            json!(["report-install", [installed, stage, selected, []]]),
            json!(["report-install", [installed, stage, selected, []]]),
            json!(["report-projection-shard", [selection, ["C"]]]),
            json!(["report-projection-shard", [selection, ["B"]]]),
            json!(["report-projections", [projected, out, ["../B"], {}]]),
            json!(["report-projections", [projected, unsafe_lock, ["B"], {}]]),
            json!(["report-projections", [projected, out, ["B"], {"B": proof}]]),
        ] {
            writeln!(input, "{request}").unwrap();
        }
        drop(input);
        let output = child.wait_with_output().unwrap();
        let replies: Vec<serde_json::Value> = serde_json::Deserializer::from_slice(&output.stdout)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
        Fixture::assert_run(output, 0, "");
        assert_eq!(replies.len(), 23);
        assert_eq!(replies[0]["members"]["A"], manifest["A"]["paths"]);
        assert!(replies[1..6].iter().all(|r| r.get("error").is_some()));
        assert_eq!(replies[6], json!(["A", "B"]));
        assert!(replies[7].is_null());
        assert_eq!(replies[8], json!([["B"], [files[3], files[4]]]));
        assert_eq!(replies[9], json!([[], []]));
        assert!(replies[10].is_null());
        assert!(replies[11..15].iter().all(serde_json::Value::is_null));
        assert!(!rollback.exists());
        assert_eq!(fs::read(collision.join(&files[0])).unwrap(), b"report");
        assert_eq!(fs::read(collision.join("preserve")).unwrap(), b"existing");
        assert_eq!(replies[15], json!([]));
        assert_eq!(fs::read(live.join(&files[0])).unwrap(), b"wrong!");
        assert!(!live.join(&files[1]).exists());
        assert_eq!(replies[16..18], [json!(["A"]), json!(["A"])]);
        assert!(replies[18].get("error").is_some());
        assert_eq!(replies[19]["members"], selected);
        assert!(replies[20].is_null() && replies[21].is_null());
        assert_eq!(replies[22], json!(true));
        let area = out.join("lean-inspector/report-candidates");
        for suffix in [".zip", ".zip.hash", ".zip.trace"] {
            assert_eq!(
                fs::read(area.join(format!("B{suffix}"))).unwrap(),
                b"report"
            );
            assert!(projected
                .join(format!("lean-inspector/modules/A{suffix}"))
                .is_file());
            assert!(!out
                .join(format!("lean-inspector/modules/B{suffix}"))
                .exists());
        }
        let stored: serde_json::Value =
            serde_json::from_slice(&fs::read(area.join("B.classification.json")).unwrap()).unwrap();
        assert_eq!(stored, proof);
        for path in &files[..3] {
            assert_eq!(
                fs::metadata(installed.join(path)).unwrap().ino(),
                fs::metadata(stage.join(path)).unwrap().ino()
            );
        }
        assert_eq!(
            fs::read(f.package.join("stage-0").join(&files[0])).unwrap(),
            b"report"
        );
        assert!(!f.package.join("stage-0").join(&files[3]).exists());
    }

    fn report_traces() {
        use serde_json::json;
        let f = Fixture::new();
        let stage = f.package.join("stage");
        let live = f.package.join("live");
        let base = "lean-inspector/modules";
        fs::create_dir_all(stage.join(base)).unwrap();
        fs::create_dir_all(live.join(base)).unwrap();
        let key = "abc0123456789def";
        let trace = json!({"schemaVersion":1,"depHash":key,"outputs":format!("{key}.zip")});
        for name in ["A", "B", "C"] {
            fs::write(
                stage.join(base).join(format!("{name}.zip.trace")),
                trace.to_string(),
            )
            .unwrap();
            fs::write(stage.join(base).join(format!("{name}.zip.hash")), key).unwrap();
        }
        fs::write(
            stage.join(base).join("B.zip.trace"),
            r#"{"x":{"a":1,"a":2},"depHash":"abc0123456789def","outputs":"abc0123456789def.zip"}"#,
        )
        .unwrap();
        fs::write(stage.join(base).join("C.zip.hash"), "ABC0123456789DEF").unwrap();
        fs::write(live.join(base).join("A.zip.trace"), "{}").unwrap();
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        for request in [
            json!(["report-traces", [stage, live, ["A"], false]]),
            json!(["report-traces", [stage, live, ["B"], false]]),
            json!(["report-traces", [stage, live, ["C"], false]]),
            json!(["report-traces", [stage, live, ["A"], true]]),
        ] {
            writeln!(input, "{request}").unwrap();
        }
        drop(input);
        let output = child.wait_with_output().unwrap();
        let replies: Vec<serde_json::Value> = serde_json::Deserializer::from_slice(&output.stdout)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
        Fixture::assert_run(output, 0, "");
        assert_eq!(
            json!(replies),
            json!([[{"A":key},["A"],["A"]],null,null,[{},["A"],["A"]]])
        );
    }

    fn report_sources() {
        let f = Fixture::new();
        let script = r#"
import hashlib, io, json, pathlib, subprocess, sys, zipfile
root = pathlib.Path.cwd()
source = root / 'A.lean'
source.write_bytes(b'theorem')
claim = root / 'C.lean'
claim.write_bytes(b'claim')
digest = lambda file: 'sha256:' + hashlib.sha256(file.read_bytes()).hexdigest()
row = dict(module='A', source_path=source.name, source_sha256=digest(source), imports=[], declarations=[])
utility = dict(resultModule='A', modulePath=source.name, resultGid='r', claimGid='c',
               claimSourcePath=claim.name, claimSourceSha256=digest(claim))
def bundle(bad=False):
    raw = 'raw-lean-report.json'
    data = (json.dumps(dict(schema='stratalint-raw-lean-report-v4', modules=[row]), sort_keys=True)+'\n').encode()
    origin = dict(module='A', report_sha256='0'*64 if bad else hashlib.sha256(data).hexdigest(),
                  input_projection=dict(schema='stratalint-judge-input-projection-v1',module='A',inputs=[]),
                  producer_sources_sha256='a'*64, inspector_executable_sha256='b'*64)
    materials = io.BytesIO()
    with zipfile.ZipFile(materials, 'w'):
        pass
    with zipfile.ZipFile('A.zip', 'w') as out:
        out.writestr(raw, data)
        out.writestr(raw+'.materials.zip', materials.getvalue())
        out.writestr(raw+'.provenance.json', json.dumps(origin))

with subprocess.Popen([sys.argv[1], 'report-archive-checks'], text=True, stdin=subprocess.PIPE,
                      stdout=subprocess.PIPE, env={'PATH': ''}) as worker:
    def check(expected, obligation=None, module='A', path=source.name):
        args = [str(root), str(root/'A.zip'), module, path, obligation]
        print(json.dumps(['report-source', args]), file=worker.stdin, flush=True)
        assert json.loads(worker.stdout.readline()) is expected, args
    bundle(True)
    check(False)
    bundle()
    check(True)
    archive = root / 'A.zip'
    # Flip stored bytes without updating the central directory CRC.
    original = archive.read_bytes()
    damaged = original.replace(b'"source_path"', b'"source_Path"', 1)
    assert original != damaged
    archive.write_bytes(damaged)
    check(False)
    archive.write_bytes(original.replace(b'raw-lean-report.json',b'bad-lean-report.json',1))
    check(False)
    bundle()
    with zipfile.ZipFile(archive, 'a') as out:
        import warnings
        with warnings.catch_warnings():
            warnings.simplefilter('ignore', UserWarning)
            out.writestr('raw-lean-report.json', b'{}')
    check(False)
    bundle()
    check(True)
    check(False, utility)
    check(False, module='B')
    check(False, path='../A.lean')
    row['utility_refutation'] = dict(claim_gid='c', result_gid='r', claim_source_path=claim.name,
                                   claim_source_sha256=digest(claim), is_closed_negation=True)
    bundle()
    check(False)
    check(True, utility)
    check(False, dict(utility, claimGid='other'))
    claim.write_bytes(b'stale')
    check(False, utility)
    claim.write_bytes(b'claim')
    source.write_bytes(b'changed')
    check(False, utility)
    source.write_bytes(b'theorem')
    check(True, utility)
    real = claim.rename('linked.lean')
    claim.symlink_to(real)
    check(False, utility)
assert worker.returncode == 0
"#;
        let output = Command::new("python3")
            .current_dir(&f.host)
            .args(["-I", "-B", "-c", script])
            .arg(f.package.join(RUNTIME))
            .output()
            .unwrap();
        Fixture::assert_run(output, 0, "");
    }

    fn mock_hash_reader(args: &[String]) {
        use serde_json::{json, Value};
        assert_eq!(
            args,
            ["--run", &env::var("PACKAGED_READER").unwrap(), "--stream"]
        );
        let mut starts = File::options()
            .create(true)
            .append(true)
            .open("starts")
            .unwrap();
        writeln!(starts, "start").unwrap();
        for line in io::stdin().lock().lines() {
            let request: Value = serde_json::from_str(&line.unwrap()).unwrap();
            let mut values = Vec::new();
            for path in request["files"].as_array().unwrap() {
                let path = path.as_str().unwrap();
                assert!(path.ends_with(".zip"));
                values.push(Path::new(path).file_stem().unwrap().to_str().unwrap());
            }
            let traces: Vec<_> = request["files"]
                .as_array()
                .unwrap()
                .iter()
                .map(|p| format!("{}.trace", p.as_str().unwrap()))
                .collect();
            assert_eq!(request["traces"], json!(traces));
            for path in request["localTraces"].as_array().unwrap() {
                let path = path.as_str().unwrap();
                assert!(path.ends_with(".zip.trace"));
                values.push(if path.ends_with("/Good.zip.trace") {
                    "valid"
                } else {
                    "invalid"
                });
            }
            match values.first().copied() {
                Some("Broken") => {
                    println!("{}", json!("malformed trace"));
                    return;
                }
                Some("Short") => {
                    values.pop();
                }
                Some("Extra") => values.push("extra"),
                Some("Reverse") => values.reverse(),
                _ => (),
            }
            println!("{}", json!(values));
        }
    }

    fn report_rows_and_hash_stream() {
        use serde_json::json;
        let f = Fixture::new();
        symlink(env::current_exe().unwrap(), f.bin.join("lean")).unwrap();
        let mut child = Command::new(f.package.join(RUNTIME))
            .env_clear()
            .env("PATH", &f.bin)
            .env("FAKE_HOST", &f.host)
            .env(
                "PACKAGED_READER",
                f.package
                    .join("tools/scripts/worktree/ModuleArtifactHashes.lean"),
            )
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let key = "a".repeat(64);
        let prefix = "é".repeat(505);
        let members = json!([["B", key], ["A", key]]);
        for request in [
            json!(["report-row", ["lib", prefix, members]]),
            json!(["report-row", ["lib", format!("{prefix}x"), members]]),
            json!(["report-fingerprint", ["lib", members]]),
            json!(["report-hash-stream",[f.host,f.host,f.host,{"B":"B","A":"A"},["C"],["D"]]]),
            json!([
                "report-hash-stream",
                [f.host, f.host, f.host, {}, [], ["D"]]
            ]),
            json!([
                "report-hash-stream",
                [f.host, f.host, f.host, {}, ["Good", "C"], ["Good", "D"]]
            ]),
            json!(["report-hash-stream",[f.host,f.host,f.host,{"Short":"Short"},["Good"],[]]]),
            json!(["report-hash-stream",[f.host,f.host,f.host,{"Extra":"Extra"},[],[]]]),
            json!(["report-hash-stream",[f.host,f.host,f.host,{"Z":"Z","Reverse":"Reverse"},[],[]]]),
            json!(["report-hash-stream",[f.host,f.host,f.host,{"A":"A"},["Good"],[]]]),
            json!(["report-hash-stream",[f.host,f.host,f.host,{"A":"wrong"},[],[]]]),
            json!(["report-hash-stream",[f.package,f.host,f.host,{"Broken":"hash"},[],[]]]),
            json!(["report-hash-stream",[f.package,f.host,f.host,{"A":"A"},[],[]]]),
        ] {
            writeln!(input, "{request}").unwrap();
        }
        drop(input);
        let output = child.wait_with_output().unwrap();
        let replies: Vec<serde_json::Value> = serde_json::Deserializer::from_slice(&output.stdout)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
        Fixture::assert_run(output, 0, "");
        let expected = format!("{prefix}-report");
        assert_eq!(
            replies[0],
            json!({"asset":expected,"key":expected,"members":["A","B"],
                                       "fingerprint":replies[2],"artifact_kind":"report"})
        );
        assert!(replies[1].is_null());
        assert_eq!(
            json!(&replies[3..]),
            json!([
                ["C", "D"],
                ["D"],
                ["C", "D", "Good"],
                null,
                null,
                null,
                [],
                null,
                null,
                []
            ])
        );
        assert_eq!(
            fs::read_to_string(f.host.join("starts")).unwrap(),
            "start\n"
        );
        assert_eq!(
            fs::read_to_string(f.package.join("starts")).unwrap(),
            "start\nstart\n"
        );
    }

    fn published_report_selection() {
        use serde_json::json;
        let f = Fixture::new();
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let rows = json!({
            "A":["x",["x","Z",true]],
            "B":["y",["y","A",false]],
            "C":["z",["old","Z",true]],
            "D":[null,["old","A",true]],
            "E":["k",null],
            "F":["z",["z","Z",true]]
        });
        for (separate, capture) in [(true, true), (true, false), (false, true)] {
            writeln!(
                input,
                "{}",
                json!(["report-index", [separate, capture, rows]])
            )
            .unwrap();
        }
        drop(input);
        let output = child.wait_with_output().unwrap();
        let replies: Vec<serde_json::Value> = serde_json::Deserializer::from_slice(&output.stdout)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
        Fixture::assert_run(output, 0, "");
        let mut misses =
            json!({"C":"report-key-mismatch","D":"missing-key","E":"published-target-unavailable"});
        assert_eq!(
            replies[0],
            json!([[["Z", ["A", "C", "F"]], ["A", ["B"]]], ["C"], misses])
        );
        assert_eq!(
            replies[1],
            json!([[["Z", ["A", "F"]], ["A", ["B"]]], [], misses])
        );
        misses["B"] = json!("missing-key");
        assert_eq!(replies[2], json!([[["Z", ["A", "F"]]], [], misses]));
    }

    fn compiler_owner_selection() {
        use serde_json::json;
        let f = Fixture::new();
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let key = "b".repeat(64);
        let keys = json!({"A.B.C":key,"D":key,"E":key});
        let layout = json!({"Z":{"members":keys,"count":3}});
        let current = json!({"A.B.C":key,"D":"old","F":key});
        for (groups, wanted) in [
            (layout.clone(), current.clone()),
            (layout.clone(), json!({"D":null})),
            (json!({"A.B.C":{"members":keys}}), current.clone()),
            (
                json!({"Z":{"members":keys},"Y":{"members":{"E":key}}}),
                current.clone(),
            ),
            (json!({"Z":{"members":{"A..C":key}}}), current.clone()),
            (json!({"../Z":{"members":{}}}), current.clone()),
            (json!({"Z":{"members":{"E":"bad"}}}), current.clone()),
            (json!({"Z":{}}), current),
        ] {
            writeln!(
                input,
                "{}",
                json!(["report-owners", ["commit", "v1", groups, wanted]])
            )
            .unwrap();
        }
        drop(input);
        let output = child.wait_with_output().unwrap();
        let replies: Vec<serde_json::Value> = serde_json::Deserializer::from_slice(&output.stdout)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
        Fixture::assert_run(output, 0, "");
        let mut names = Vec::new();
        for owner in ["A", "A.B", "A.B.C", "Z"] {
            names.push(format!("commit-{owner}-report"));
            names.push(format!("commit-{owner}.tar.gz-report"));
            names.push(format!("v1-{owner}.tar.gz-report"));
        }
        names.sort();
        assert_eq!(replies.len(), 8);
        assert_eq!(replies[0], json!([keys, ["A.B.C"], names]));
        assert_eq!(replies[1], json!([keys, [], []]));
        names.retain(|name| !name.contains("-Z"));
        assert_eq!(replies[2], json!([keys, ["A.B.C"], names]));
        assert!(replies[3..].iter().all(|value| value.is_null()));
    }

    fn report_worker_owner() {
        use serde_json::{json, Value};
        let f = Fixture::new();
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let mut output = std::io::BufReader::new(child.stdout.take().unwrap());
        let mut check = |request: &Value| {
            writeln!(input, "{}", json!(["report-worker-owner", request])).unwrap();
            let mut line = String::new();
            output.read_line(&mut line).unwrap();
            serde_json::from_str::<Value>(&line).unwrap()
        };
        let repo = "the-omega-institute/trureturing";
        let workflow = |sha: &str| {
            json!({
            "path":format!("{repo}/.github/workflows/ci-lean-report-source.yml@{sha}"),
            "sha":sha,"ref":"refs/heads/dev"})
        };
        let revision = "f".repeat(40);
        let source = "e".repeat(40);
        let head = "c".repeat(40);
        let parent = json!({"id":42,"run_attempt":2,"path":".github/workflows/report-release-publish.yml",
            "repository":{"full_name":repo},"head_repository":{"full_name":repo},"head_branch":"dev",
            "head_sha":head,"status":"in_progress","event":"workflow_run",
            "referenced_workflows":[workflow(&revision), workflow(&revision)]});
        let mut args = json!([42, 2, "current", 1, source, parent, null, null]);
        assert_eq!(check(&args), "parent");
        args[6] = json!([
            "report-work-current-2-1",
            source,
            false,
            42,
            head,
            format!("sha256:{}", "d".repeat(64)),
            10
        ]);
        assert_eq!(check(&args), "artifact");
        let job = json!(["writer / current / coordinate", 42, 2, "in_progress", 10]);
        args[7] = json!([job, ["pin", 42, 2, "queued", null]]);
        assert_eq!(check(&args), revision);
        for (field, value) in [
            ("/5/id", json!(41)),
            ("/5/run_attempt", json!(3)),
            ("/5/status", json!("completed")),
            ("/5/head_branch", json!("fork")),
            ("/5/event", json!("workflow_dispatch")),
            ("/5/head_repository/full_name", json!("fork/repo")),
            (
                "/5/referenced_workflows",
                json!([workflow(&source), workflow(&revision)]),
            ),
            ("/6/0", json!("report-work-backlog-2-1")),
            ("/6/1", json!(head)),
            ("/6/2", json!(true)),
            ("/6/3", json!(7)),
            ("/6/4", json!(source)),
            ("/6/5", json!("invalid")),
            ("/7", json!([job, job])),
            ("/7/0/0", json!("backlog / coordinate")),
            ("/7/0/2", json!(1)),
            ("/7/0/3", json!("completed")),
            ("/7/0/4", json!(11)),
        ] {
            let mut denied = args.clone();
            *denied.pointer_mut(field).unwrap() = value;
            assert!(check(&denied).is_null(), "{field}");
        }
        args[6][1] = Value::Null;
        args[5]["event"] = json!("workflow_dispatch");
        args[5]["actor"] = json!({"login":"loning"});
        args[5]["triggering_actor"] = json!({"login":"loning"});
        args[7][0][0] = json!("current / coordinate");
        assert_eq!(check(&args), revision);
        drop(input);
        assert!(child.wait().unwrap().success());
    }

    fn report_session() {
        use serde_json::{json, Value};
        let f = Fixture::new();
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let mut output = std::io::BufReader::new(child.stdout.take().unwrap());
        let mut check = |command: &str, args: Value| {
            writeln!(input, "{}", json!([command, args])).unwrap();
            let mut line = String::new();
            output.read_line(&mut line).unwrap();
            serde_json::from_str::<Value>(&line).unwrap()
        };
        let mut phase = |step, rows| check("report-phase", json!([step, rows]));
        assert_eq!(
            phase(
                "backlog",
                json!([
                    ["new", "other", "old", "base"],
                    ["base", "old", "new", "side"],
                    "base"
                ])
            ),
            json!(["old", "new"])
        );
        assert_eq!(phase("release", json!(["published", false, null])), "skip");
        for report in ["missing", "staged"] {
            assert_eq!(phase("release", json!([report, false, null])), "plan");
            assert_eq!(
                phase("release", json!([report, true, "published"])),
                "ready"
            );
            for compiler in ["missing", "staged", "legacy"] {
                assert_eq!(phase("release", json!([report, true, compiler])), "parent");
            }
        }
        for rows in [
            Value::Null,
            json!(["missing", false]),
            json!(["missing", false, null, 0]),
            json!([null, false, null]),
            json!(["missing", 0, null]),
            json!(["staged", true, false]),
            json!(["bad", true, "published"]),
            json!(["legacy", false, null]),
            json!(["published", true, "published"]),
            json!(["published", false, "missing"]),
            json!(["missing", false, "published"]),
            json!(["staged", true, null]),
            json!(["missing", true, "unknown"]),
        ] {
            assert!(phase("release", rows.clone()).is_null(), "{rows}");
        }
        for rows in [
            Value::Null,
            json!(["missing", null]),
            json!(["missing", null, null, 0]),
            json!([false, null, null]),
            json!(["published", null, null]),
            json!(["unknown", [42, 2], [42, 1, "waiting", null]]),
            json!(["staged", [42], null]),
            json!(["staged", [42, -1], null]),
            json!(["legacy", null, [42, 1, "waiting"]]),
            json!(["legacy", null, ["42", 1, "waiting", null]]),
            json!(["legacy", null, [42, 1.5, "waiting", null]]),
            json!(["missing", null, [0, 0, null, null]]),
            json!(["missing", [42, 2], [42, 1, "completed", false]]),
        ] {
            assert!(phase("pending", rows.clone()).is_null(), "{rows}");
        }
        for compiler in ["missing", "staged", "legacy"] {
            assert_eq!(
                phase("pending", json!([compiler, null, null])),
                format!("compiler-{compiler}")
            );
        }
        for status in ["in_progress", "waiting", "pending", "queued", "requested"] {
            assert_eq!(
                phase("pending", json!(["missing", null, [1, 1, status, null]])),
                "compiler-active"
            );
        }
        // Only a matching saved run imposes a minimum, including at u64::MAX.
        let max = u64::MAX;
        for (saved, run, attempt, outcome) in [
            ([0, max], 1, 1, "compiler-active"),
            ([42, 0], 42, 1, "compiler-active"),
            ([42, 2], 43, 1, "compiler-active"),
            ([max, max], max, max - 1, "stale"),
            ([max, max], max, max, "compiler-active"),
        ] {
            let rows = json!(["legacy", saved, [run, attempt, "waiting", null]]);
            assert_eq!(phase("pending", rows.clone()), outcome, "{rows}");
        }
        // A stale attempt takes precedence over activity and completion.
        for (parent, outcome) in [
            (json!(null), "compiler-staged"),
            (json!([0, 1, "waiting", null]), "stale"),
            (json!([1, 0, "completed", "failure"]), "stale"),
            (json!([42, 1, "in_progress", null]), "stale"),
            (json!([42, 1, "completed", "failure"]), "stale"),
            (json!([42, 1, "completed", "success"]), "stale"),
            (json!([42, 2, "waiting", null]), "compiler-active"),
            (json!([43, 1, "in_progress", null]), "compiler-active"),
            (json!([42, 3, "completed", "failure"]), "compiler-failed"),
            (json!([42, 3, "completed", null]), "compiler-failed"),
            (json!([42, 3, "completed", "success"]), "compiler-staged"),
            (json!([42, 3, "waiting", ""]), "compiler-staged"),
            (json!([42, 3, "unknown", null]), "compiler-staged"),
        ] {
            let rows = json!(["staged", [42, 2], parent]);
            assert_eq!(phase("pending", rows.clone()), outcome, "{rows}");
        }
        assert_eq!(phase("current", json!([])), "published");
        assert_eq!(
            phase(
                "current",
                json!([["01", 12, 1], ["02", 13, 2], ["02", 14, 1]])
            ),
            json!([2, 1, 0])
        );
        // Equal (start, run) keys keep input order across attempts and exact duplicates.
        let tied = json!([
            ["new", 7, 2],
            ["new", 8, 1],
            ["new", 7, 1],
            ["earlier", 9, 1],
            ["new", 7, 3],
            ["new", 7, 2]
        ]);
        assert_eq!(phase("current", tied), json!([1, 0, 2, 4, 5, 3]));

        // Start strings sort lexically, while run IDs retain full unsigned precision.
        let max = u64::MAX;
        let rows = json!([
            ["9", 1, max],
            ["10", max, 1],
            [" ", max, max],
            ["9", max - 1, 1],
            ["9", max, max]
        ]);
        assert_eq!(phase("current", rows), json!([4, 3, 0, 1, 2]));

        for rows in [Value::Null, json!({}), json!(["start", 1, 1])] {
            assert!(phase("current", rows.clone()).is_null(), "{rows}");
        }
        for tail in [
            Value::Null,
            json!({"start":"a","run":1,"attempt":1}),
            json!(["a", 1]),
            json!(["a", 1, 1, null]),
            json!([1, 1, 1]),
            json!(["", 1, 1]),
            json!(["a", 0, 1]),
            json!(["a", 1, 0]),
            json!(["a", -1, 1]),
            json!(["a", 1, -1]),
            json!(["a", "1", 1]),
            json!(["a", 1, true]),
            json!(["a", 1.5, 1]),
            json!(["a", 1, null]),
        ] {
            let rows = json!([["z", 2, 1], ["y", 1, 1], tail]);
            assert!(phase("current", rows.clone()).is_null(), "{rows}");
        }
        assert_eq!(phase("current", json!([["start", 1, 1]])), json!([0]));
        for (row, outcome) in [
            (json!([1, null, null, null]), "pin"),
            (json!([1, true, null, null]), "session"),
            (json!([1, true, true, null]), "admit"),
            (json!([1, false, null, null]), "jobs"),
            (json!([1, true, false, null]), "jobs"),
            (json!([2, null, null, null]), "jobs"),
            (json!([2, true, true, null]), "jobs"),
            (json!([2, null, null, true]), "await"),
            (json!([2, null, null, false]), "next"),
        ] {
            assert_eq!(phase("writer", row), outcome);
        }
        // Replay the complete optional observation table from publisher #741.
        let flags = [None, Some(true), Some(false)];
        for attempt in [0, 1, 2, u64::MAX] {
            for pin in flags {
                for active in flags {
                    for started in flags {
                        let row = json!([attempt, pin, active, started]);
                        let expected = match (attempt, pin, active, started) {
                            (0, ..) => Value::Null,
                            (_, _, _, Some(true)) => json!("await"),
                            (_, _, _, Some(false)) => json!("next"),
                            (1, None, None, _) => json!("pin"),
                            (1, Some(true), None, _) => json!("session"),
                            (1, Some(true), Some(true), _) => json!("admit"),
                            _ => json!("jobs"),
                        };
                        assert_eq!(phase("writer", row.clone()), expected, "{row}");
                    }
                }
            }
        }
        for row in [
            json!([]),
            json!([-1, null, null, null]),
            json!([1, 2, 3, 4]),
            json!(["2", true, true, null]),
            json!({}),
            Value::Null,
        ] {
            assert!(phase("writer", row).is_null());
        }
        for status in ["requested", "queued", "pending", "waiting", "in_progress"] {
            assert_eq!(
                check("report-session", json!([42, 2, 42, 2, status, null])),
                "active"
            );
        }
        for (run, attempt, status, conclusion, state) in [
            (42, 2, "in_progress", Some("failure"), "ended"),
            (42, 2, "completed", None, "ended"),
            (42, 3, "in_progress", None, "changed"),
            (43, 2, "in_progress", None, "changed"),
        ] {
            assert_eq!(
                check(
                    "report-session",
                    json!([42, 2, run, attempt, status, conclusion])
                ),
                state
            );
        }
        for (job, expected) in [
            (json!([42, 2, "writer / publish / plan", 7]), true),
            (json!([42, 2, "deployment / status", 2]), true),
            (json!([42, 2, "pin", 9]), true),
            (json!([41, 2, "pin", 9]), false),
            (json!([42, 1, "pin", 9]), false),
            (json!([42, 2, "pin", 0]), false),
            (json!([42, 2, "intake", 7]), false),
        ] {
            assert_eq!(check("report-writer", json!([42, 2, [job]])), expected);
        }
        let digest = format!("sha256:{}", "e".repeat(64));
        let mut row =
            json!({"id":12,"expired":false,"digest":digest,"name":"module-plan-42","created":10});
        for created in [10, 15, 20] {
            row["created"] = json!(created);
            assert_eq!(
                check("report-plan-artifact", json!([42, 10, 20, [row]])),
                json!({"artifact_id":12,"digest":digest})
            );
        }
        assert_eq!(
            check("report-plan-artifact", json!([43, 10, 20, [row]])),
            "wait"
        );
        assert!(check("report-plan-artifact", json!([42, 10, 20, [row, row]])).is_null());
        for (key, value) in [
            ("id", json!(0)),
            ("created", json!(9)),
            ("created", json!(21)),
            ("expired", json!(true)),
            ("digest", json!("sha256:bad")),
        ] {
            let mut invalid = row.clone();
            invalid[key] = value;
            assert!(check("report-plan-artifact", json!([42, 10, 20, [invalid]])).is_null());
        }
        drop(input);
        assert!(child.wait().unwrap().success());
    }

    fn report_workers() {
        use serde_json::{json, Value};
        let f = Fixture::new();
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let mut output = std::io::BufReader::new(child.stdout.take().unwrap());
        let mut poll = |args: Value| {
            writeln!(input, "{}", json!(["report-workers", args])).unwrap();
            let mut line = String::new();
            output.read_line(&mut line).unwrap();
            serde_json::from_str::<Value>(&line).unwrap()
        };
        let pending = json!({"late": [["A"], "start"]});
        let active = json!([[12, [["B"], "older"]]]);
        let live = json!([[12, "other", null]]);
        let waiting = poll(json!([2, false, 10, active, pending, {"C": 10, "D": 11}, live]));
        assert_eq!(waiting["occupied"], json!(["A", "B", "D"]));
        assert_eq!(waiting["free"], 0);
        assert_eq!(waiting["pending"], pending);
        let confirmed = poll(json!([
            3,
            false,
            10,
            active,
            pending,
            {},
            [[12, "other", "failure"], [7, "late", null]]
        ]));
        assert_eq!(confirmed["active"], json!([[7, [["A"], "start"]]]));
        assert_eq!(confirmed["confirmed"], json!({"late":7}));
        assert_eq!(confirmed["free"], 2);
        assert_eq!(confirmed["cooldown"], json!({"B":300000000010u64}));
        let success = poll(json!([
            2,
            false,
            0,
            [],
            pending,
            {},
            [[7, "late", "success"]]
        ]));
        assert_eq!(success["cooldown"], json!({"A":60000000000u64}));
        assert_eq!(success["free"], 2);
        let drain = poll(json!([2, true, 0, active, {}, {}, live]));
        assert_eq!(drain["free"], 0);
        assert_eq!(drain["done"], false);
        assert_eq!(poll(json!([1, true, 0, [], pending, {}, []]))["done"], true);
        for invalid in [
            json!([1, false, 0, active, pending, {}, live]),
            json!([2, false, 0, active, pending, {}, [[12, "late", null]]]),
            json!([
                2,
                false,
                0,
                [],
                pending,
                {},
                [[12, "late", null], [13, "late", null]]
            ]),
            json!([2, false, 0, active, {}, {}, []]),
            json!([2,false,0,active,{"late":[["B"],"start"]},{},live]),
            json!([65, false, 0, [], {}, {}, []]),
        ] {
            assert!(poll(invalid).is_null());
        }
        drop(input);
        assert!(child.wait().unwrap().success());
    }

    fn report_dispatch() {
        use serde_json::json;
        let f = Fixture::new();
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let mut output = std::io::BufReader::new(child.stdout.take().unwrap());
        for (request, expected) in [
            (json!([2, ["X"], [["A"], ["B"]]]), json!("admit")),
            (json!([1, [], [["A"], ["B"]]]), json!("capacity")),
            (json!([65, [], [["A"]]]), json!("capacity")),
            (json!([1, [], [[]]]), json!("conflict")),
            (json!([1, ["X"], [["A", "X"]]]), json!("conflict")),
            (json!([2, [], [["A"], ["B", "A"]]]), json!("conflict")),
            (json!([1, [], [[null]]]), json!(null)),
            (json!([64, [], [["A"]]]), json!("admit")),
        ] {
            writeln!(input, "{}", json!(["report-dispatch", request])).unwrap();
            let mut line = String::new();
            output.read_line(&mut line).unwrap();
            assert_eq!(
                serde_json::from_str::<serde_json::Value>(&line).unwrap(),
                expected
            );
        }
        let names: Vec<_> = (0..65).map(|i| format!("A{i}")).collect();
        let lanes: Vec<_> = names.iter().map(|name| json!([[name], []])).collect();
        for (request, expected) in [
            (json!([true, &names, &lanes[..64]]), json!("admit")),
            (json!([true, names, lanes]), json!("layout")),
            (json!([false, ["A"], [[["A"], []]]]), json!("layout")),
            (json!([true, ["A"], [[[], []]]]), json!("conflict")),
            (json!([true, ["A"], [[["B"], []]]]), json!("conflict")),
            (json!([true, ["A"], [[["A", "A"], []]]]), json!("conflict")),
            (
                json!([true, ["A"], [[["A"], ["x", "x"]]]]),
                json!("conflict"),
            ),
            (
                json!([true, ["A"], [[["A"], []], [["A"], []]]]),
                json!("conflict"),
            ),
            (
                json!([true, ["A", "B"], [[["A"], ["x"]], [["B"], ["x"]]]]),
                json!("conflict"),
            ),
            (json!([true, ["A"], [[["A"], [null]]]]), json!(null)),
            (
                json!([true, ["A", "B"], [[["A"], ["x"]], [["B"], []]]]),
                json!("admit"),
            ),
        ] {
            writeln!(input, "{}", json!(["report-wave", request])).unwrap();
            let mut line = String::new();
            output.read_line(&mut line).unwrap();
            assert_eq!(
                serde_json::from_str::<serde_json::Value>(&line).unwrap(),
                expected
            );
        }
        let mut check = |op: &str, request, expected| {
            writeln!(input, "{}", json!([op, request])).unwrap();
            let mut line = String::new();
            output.read_line(&mut line).unwrap();
            assert_eq!(
                serde_json::from_str::<serde_json::Value>(&line).unwrap(),
                expected
            );
        };
        for count in [0, 1, 64, 65, 256, 257] {
            let groups = (0..count).map(|i| i.to_string()).collect::<Vec<_>>();
            let lanes = groups.iter().rev().map(|name| [name]).collect::<Vec<_>>();
            check(
                "report-lanes",
                json!([groups, lanes]),
                json!(if count <= 256 { "admit" } else { "layout" }),
            );
        }
        for (request, expected) in [
            (json!([["a"], [[]]]), json!("layout")),
            (json!([["a", "b"], [["a"], ["a"]]]), json!("assignment")),
            (json!([["a", "b"], [["a"]]]), json!("assignment")),
            (json!([["a"], [["unknown"]]]), json!("assignment")),
            (json!([["a"], [[null]]]), json!(null)),
            (json!([["a", "b"], [["b", "a"]]]), json!("admit")),
        ] {
            check("report-lanes", request, expected);
        }
        for (request, expected) in [
            (json!([1, {}]), json!([])),
            (json!([0, {"a": 1}]), json!(null)),
            (json!([1, {"a": u64::MAX, "b": 1}]), json!(null)),
            (json!([3, {"a": 1, "b": 2}]), json!([["b"], ["a"]])),
            (
                json!([2, {"z": 4, "b": 2, "a": 2, "c": 1}]),
                json!([["z", "c"], ["a", "b"]]),
            ),
        ] {
            check("report-owner-lanes", request, expected);
        }
        for (request, expected) in [
            (json!([]), json!(false)),
            (json!([[false, true]]), json!(false)),
            (json!([[true, false]]), json!(false)),
            (json!([[true, true], [false, false]]), json!(false)),
            (json!([[false, true], [true, true]]), json!(true)),
            (json!([[true, true], [true, true]]), json!(true)),
            (json!(null), json!(null)),
            (json!([true, true]), json!(null)),
            (json!([[true]]), json!(null)),
            (json!([[true, true, false]]), json!(null)),
            (json!([[1, true]]), json!(null)),
            (json!([[false, false], [true, null]]), json!(null)),
            (json!([[true, true]]), json!(true)),
        ] {
            check("report-paired-shard", request, expected);
        }
        let miss = "report-prebuilt-misses";
        let failure = "error: target is out-of-date and needs to be rebuilt";
        let a = format!("✖ [1/3] Building A._2\n{failure}\n");
        let b = format!("✖ [٢/३] Building B\n{failure}\n");
        let marker = "Some required targets logged failures:\n";
        let end = "error: build failed\n";
        let single = format!("{a}{marker}- A._2\n{end}");
        check(miss, json!(&single), json!(["A._2"]));
        for text in [
            String::new(),
            format!("{marker}{end}"),
            format!("{a}{marker}- B\n{end}"),
            format!("{a}{a}{b}{marker}- A._2\n- B\n- B\n{end}"),
            format!("{a}{marker}- A._2\n- A._2\n{end}"),
            format!("{single}{marker}- A._2\n{end}"),
            format!("{single}\n"),
            format!("error: other\n{single}"),
            format!("✖\n{single}"),
            format!("warning: {single}"),
            single.replace("Building", "Running"),
            single.replace("A._2", "A._2:olean"),
            single.replace("A._2", "A..B"),
            single.replace("A._2", "A-B"),
            single.replace("A._2", "É"),
            single.replace("1/3", "²/3"),
            single.replace('\n', "\r\n"),
            single.replace(failure, "error: build failed"),
        ] {
            check(miss, json!(text), json!([]));
        }
        for malformed in [json!([]), json!({}), json!(null), json!(false), json!(0)] {
            check(miss, malformed, json!(null));
        }
        // Same publisher process after malformed records; retain summary order and repeats.
        check(
            miss,
            json!(format!(
                "{marker}{b}{a}{a}{marker}- A._2\r\n- B\u{2028}- A._2{end}"
            )),
            json!(["A._2", "B", "A._2"]),
        );
        let prefix = "published compiler prerequisite unavailable: ";
        for (request, expected) in [
            (json!(format!("{prefix}A.B_2-c")), json!("A.B_2-c")),
            (json!(prefix), json!(false)),
            (
                json!("published compiler prerequisite unavailable:A"),
                json!(false),
            ),
            (json!(format!("other: {prefix}A")), json!(false)),
            (json!(format!("{prefix}A..B")), json!(false)),
            (json!(format!("{prefix}A: B")), json!(false)),
            (json!(format!("{prefix}A\n")), json!(false)),
            (json!(null), json!(null)),
            (json!(["A"]), json!(null)),
        ] {
            check("report-repair-missing", request, expected);
        }
        let rows = json!([
            ["Z", true, true],
            ["B", false, true],
            ["A", true, true],
            ["C", true, false],
            ["Z", true, true],
            ["D", false, false]
        ]);
        for (request, expected) in [
            (json!(["A", []]), json!(false)),
            (json!(["B", rows]), json!(false)),
            (json!(["C", rows]), json!(false)),
            (json!(["absent", rows]), json!(false)),
            (json!([1, rows]), json!(null)),
            (json!(["A", [[1, true, true]]]), json!(null)),
            (json!(["A", [["A", true]]]), json!(null)),
            (
                json!(["A", [["A", true, true], ["B", false, 1]]]),
                json!(null),
            ),
            (json!(["A", rows]), json!(["Z", "A", "Z"])),
        ] {
            check("report-repair-members", request, expected);
        }
        let plan = "report-ready-wave";
        let mut request = json!([2, 4, {"a":["a"], "b":["b"], "c":["d"]}, ["a","b"], ["x"], ["y"],
            ["b"], {"shard":["a","x"], "done":["z"]}, ["done"],
            [["busy",["b"]],["cold",["c"]],["taken",["a"]],["reuse",["y","z"]]], {}]);
        let pack = json!({"modules":["a","x"],"owners":["shard"]});
        check(
            plan,
            request.clone(),
            json!([pack, {"modules":["y","z"],"owners":[],"units":["reuse"]}]),
        );
        request[0] = json!(1);
        check(plan, request.clone(), json!([pack]));
        request[0] = json!(65);
        check(plan, request, json!(null));
        check(
            plan,
            json!([1, 4, {}, [], [], [], [], {}, [], [], {}]),
            json!([]),
        );
        check(
            plan,
            json!([1, 4, {}, [], [], [], [], {}, ["missing"], [], {}]),
            json!(null),
        );
        let large: Vec<_> = (0..65).map(|i| format!("M{i:02}")).collect();
        check(
            plan,
            json!([1, 4, {}, [], [], large, [], {}, [], null, {"owner":large}]),
            json!([{"modules":&large[..64], "owners":[]}]),
        );
        check(
            plan,
            json!([2, 2, {}, [], large, ["x","y"], [], {"a":large,"b":["x"],"c":["y"]},
            [], [], {}]),
            json!([{"modules": ([large.as_slice(), &["x".to_string()]].concat()), "owners":["a","b"]},
                {"modules":["y"], "owners":["c"]}]),
        );
        let reads = "report-group-reads";
        let a = json!(["a", [["A", "s1"]]]);
        let b = json!(["b", [["B", "s2"]]]);
        let c = json!(["c", [["C", "s1"]]]);
        let d = json!(["d", [["D", "s2"]]]);
        let cold = json!(["cold", [["E", null]]]);
        let mixed = json!(["mixed", [["F", "s3"], ["G", null]]]);
        check(
            reads,
            json!([[a, cold, b], [c, d, mixed]]),
            json!([
                [["a", "cold", "c"], ["A", "C", "E"]],
                [["b", "d", "mixed"], ["B", "D", "F", "G"]]
            ]),
        );
        check(reads, json!([[b], [a]]), json!([]));
        check(reads, json!([[a], [a]]), json!(null));
        drop(input);
        assert!(child.wait().unwrap().success());
    }

    fn report_plan() {
        use serde_json::json;
        let f = Fixture::new();
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let mut output = std::io::BufReader::new(child.stdout.take().unwrap());
        let plan = json!(["publish / plan", 12, 1, "success", null]);
        let active = json!(["publish / coordinate", 12, 2, null, "in_progress"]);
        let nested = json!(["writer / publish / coordinate", 12, 2, null, "in_progress"]);
        let failure = json!(["publish / plan", 12, 2, "failure", null]);
        let writer = json!(["writer / publish / plan", 12, 1, "success", null]);
        let newer = json!(["publish / plan", 12, 2, "success", null]);
        let foreign = json!(["other", 13, 1, null, null]);
        let zero = json!(["publish / plan", 12, 0, "success", null]);
        let zero_run = json!(["publish / plan", 0, 1, "success", null]);
        let coordinate = |run, attempt, conclusion: Option<&str>, status| {
            json!(["publish / coordinate", run, attempt, conclusion, status])
        };
        let wrong_run = coordinate(13, 2, None, "in_progress");
        let previous_attempt = coordinate(12, 1, None, "in_progress");
        let queued = coordinate(12, 2, None, "queued");
        let concluded = coordinate(12, 2, Some("failure"), "in_progress");
        let max = u64::MAX;
        let last = json!(["publish / plan", max, max, "success", null]);
        let previous = json!(["publish / plan", max, max - 1, "success", null]);
        let consumer = json!(["publish / coordinate", max, max, null, "in_progress"]);
        for (request, expected) in [
            // History validates even unrelated and superseded rows before selection.
            (json!([12, 2, true, [foreign]]), json!("invalid")),
            (json!([12, 2, true, [failure, foreign]]), json!("invalid")),
            (
                json!([12, 2, true, [plan, writer, foreign]]),
                json!("invalid"),
            ),
            (json!([12, 2, true, [zero, newer]]), json!("invalid")),
            (json!([12, 1, true, [plan, active]]), json!("invalid")),
            (json!([12, 1, false, [plan, foreign]]), json!(0)),
            // Keep all ties at each exact name's newest attempt and return the original index.
            (json!([12, 2, true, [plan, plan, newer]]), json!(2)),
            (json!([12, 2, true, [newer, plan]]), json!(0)),
            (json!([12, 2, true, [plan, active, failure]]), json!("wait")),
            (
                json!([12, 2, true, [plan, active, failure, failure]]),
                json!("ambiguous"),
            ),
            (json!([12, 2, true, [writer, newer]]), json!("ambiguous")),
            (json!([12, 2, false, [plan, writer]]), json!("ambiguous")),
            (json!([12, 2, false, [plan, plan]]), json!("ambiguous")),
            // Latest jobs check ambiguity, then success, then the selected plan's identity.
            (json!([13, 1, false, [failure, zero]]), json!("ambiguous")),
            (json!([13, 1, false, [failure]]), json!("wait")),
            (json!([13, 1, true, [failure]]), json!("invalid")),
            (json!([13, 2, false, [plan]]), json!("invalid")),
            (json!([12, 1, false, [newer]]), json!("invalid")),
            (json!([12, 2, false, [zero, active]]), json!("invalid")),
            (json!([12, 2, false, []]), json!("wait")),
            // Inherited plans require the matching current coordinate job.
            (json!([12, 1, false, [plan]]), json!(0)),
            (json!([12, 2, false, [plan]]), json!("wait")),
            (json!([12, 2, false, [plan, nested]]), json!("wait")),
            (json!([12, 2, false, [active, plan]]), json!(1)),
            (json!([12, 2, true, [plan, active]]), json!(0)),
            (json!([12, 2, true, [writer, active]]), json!("wait")),
            (json!([12, 2, true, [nested, writer]]), json!(1)),
            (json!([12, 2, false, [plan, wrong_run]]), json!("wait")),
            (
                json!([12, 2, true, [plan, previous_attempt]]),
                json!("wait"),
            ),
            (json!([12, 2, true, [plan, queued]]), json!("wait")),
            (json!([12, 2, true, [plan, concluded]]), json!(0)),
            (json!([12, 2, true, [queued, plan, active]]), json!(1)),
            // Deserialize the entire request before applying any semantic verdict.
            (json!([12, 2, false, [null]]), json!(null)),
            (json!([12, 2, true, [foreign, null]]), json!(null)),
            (json!([12, 2, false, [plan, writer, null]]), json!(null)),
            (json!([12, -1, true, []]), json!(null)),
            (json!([0, 0, true, []]), json!("wait")),
            (json!([0, 1, false, [zero_run]]), json!("invalid")),
            (json!([12, 0, false, [plan]]), json!("invalid")),
            (json!([max, max - 1, true, [last]]), json!("invalid")),
            (json!([max, max, true, [previous, last]]), json!(1)),
            (json!([max, max, false, [previous]]), json!("wait")),
            (json!([max, max, false, [consumer, previous]]), json!(1)),
        ] {
            writeln!(input, "{}", json!(["report-plan-job", request])).unwrap();
            let mut line = String::new();
            output.read_line(&mut line).unwrap();
            assert_eq!(
                serde_json::from_str::<serde_json::Value>(&line).unwrap(),
                expected,
                "{request}"
            );
        }
        let source = "a".repeat(40);
        let version = format!("lean-modules-{source}");
        let schema = "lean-module-shards-v1";
        for (actual, tag, kind, dag, expected) in [
            (&source, &version, "compiler", true, true),
            (&"b".repeat(40), &version, "compiler", true, false),
            (&source, &source, "compiler", true, false),
            (&source, &version, "report", true, false),
            (&source, &version, "compiler", false, false),
        ] {
            let request = json!([source, schema, actual, tag, kind, dag]);
            writeln!(input, "{}", json!(["report-plan-source", request])).unwrap();
            let mut line = String::new();
            output.read_line(&mut line).unwrap();
            assert_eq!(serde_json::from_str::<bool>(&line).unwrap(), expected);
        }
        drop(input);
        assert!(child.wait().unwrap().success());
    }

    fn report_address_page() {
        use serde_json::{json, Value};
        use sha2::{Digest, Sha256};
        let f = Fixture::new();
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let mut output = BufReader::new(child.stdout.take().unwrap());
        for units in [true, false] {
            let mut page = |since: Value, rows: &[Value]| {
                writeln!(
                    input,
                    "{}",
                    json!(["report-address-page", [units, since, rows]])
                )
                .unwrap();
                let mut line = String::new();
                output.read_line(&mut line).unwrap();
                serde_json::from_str::<Value>(&line).unwrap()
            };
            let (prefix, wire, other) = if units {
                (
                    "lean-report-unit-v1",
                    "raw-unit-tar.gz",
                    "lean-report-facet-v1",
                )
            } else {
                (
                    "lean-report-facet-v1",
                    "raw-singleton-tar.gz",
                    "lean-report-unit-v1",
                )
            };
            let version = format!("{:x}", Sha256::digest(format!("{prefix}/{wire}")));
            let second = "2026-01-01T00:00:00Z";
            let fractional = "2026-01-01T00:00:00.125Z";
            let older = "2025-12-31T23:59:59Z";
            let row = |identity: &str, digest: u64, created: &str| {
                json!({
                    "key": format!("{prefix}-{identity}-{digest:064x}-123-{:040x}", 2),
                    "ref": "refs/heads/dev", "size_in_bytes": "123",
                    "version": version, "created_at": created
                })
            };
            let a = "a".repeat(64);
            let b = "b".repeat(64);
            let first = row(&b, 1, older);
            let middle = row(&a, 2, second);
            let last = row(&b, 3, fractional);
            // The host applies setdefault. Preserve even identical rows, in input order.
            let matches = json!([
                [b, first["key"]],
                [a, middle["key"]],
                [b, last["key"]],
                [b, first["key"]]
            ]);
            let mut rows = vec![first.clone(), middle, last, first.clone()];
            assert_eq!(page(Value::Null, &[Value::Null]), json!(["invalid", "key"]));
            assert_eq!(page(Value::Null, &[json!({})]), json!(["missing", "key"]));
            let mut partial = json!({"key":first["key"]});
            for field in ["ref", "version", "size_in_bytes"] {
                assert_eq!(
                    page(Value::Null, &[partial.clone()]),
                    json!(["missing", field])
                );
                partial[field] = first[field].clone();
            }
            partial["size_in_bytes"] = json!("123");
            assert_eq!(
                page(Value::Null, &[partial]),
                json!(["replace", [[b, first["key"]]]])
            );
            let filtered = [
                json!({"key":"other"}),
                json!({"key":first["key"],"ref":"other"}),
            ];
            assert_eq!(page(Value::Null, &filtered), json!(["replace", []]));
            let key = first["key"].as_str().unwrap();
            for (field, value) in [
                ("ref", json!("refs/pull/1/merge")),
                ("version", json!("other")),
                ("size_in_bytes", json!("124")),
                ("key", json!(key.replace(prefix, other))),
                ("key", json!(key.replace("-123-", "-0123-"))),
                ("key", json!(format!("{key}-extra"))),
            ] {
                let mut rejected = first.clone();
                rejected[field] = value;
                rows.push(rejected);
            }
            rows.push(row(&"A".repeat(64), 4, older));
            rows.resize(99, json!({"key":"unrelated", "created_at":older}));
            assert_eq!(page(Value::Null, &[]), json!(["replace", []]));
            assert_eq!(page(json!(second), &[]), json!(["replace", []]));
            assert_eq!(page(json!(second), &rows), json!(["replace", matches]));

            // Page length and the lexical cutoff use the raw rows, including a filtered tail.
            rows.push(json!({"key":"unrelated", "created_at":older}));
            assert_eq!(page(json!(42), &rows), json!(["invalid", "created_at"]));
            for (since, tail, action) in [
                (Value::Null, older, "next"),
                (json!(""), older, "next"),
                (json!(second), older, "merge"),
                (json!(second), second, "next"),
                (json!(second), fractional, "merge"),
                (json!(fractional), second, "next"),
            ] {
                rows[99]["created_at"] = json!(tail);
                assert_eq!(page(since, &rows), json!([action, matches]));
            }
        }
        drop(input);
        assert!(child.wait().unwrap().success());
    }

    fn report_unit_writes() {
        use serde_json::json;
        let f = Fixture::new();
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let mut rows = vec![json!([["A"], ["B"]])];
        rows.extend(vec![json!([["A"], []]); 16]);
        rows.push(json!([["C"], []]));
        rows.push(json!([["B", "B"], ["A"]]));
        let mut broken = rows.clone();
        broken.push(json!([null, []]));
        for request in [
            json!([[], [], []]),
            json!([rows, ["A", "B"], ["A"]]),
            json!([broken, ["A", "B"], ["A"]]),
            json!([rows, [], []]),
            json!([[[["A"], ["A"]]], ["A"], ["A"]]),
        ] {
            writeln!(input, "{}", json!(["report-unit-writes", request])).unwrap();
        }
        writeln!(
            input,
            "{}",
            json!(["report-backfill-units", [rows, ["A", "B"], ["A"]]])
        )
        .unwrap();
        drop(input);
        let output = child.wait_with_output().unwrap();
        let replies = serde_json::Deserializer::from_slice(&output.stdout)
            .into_iter::<serde_json::Value>()
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        Fixture::assert_run(output, 0, "");
        assert_eq!(
            replies,
            [
                json!([]),
                json!([(1..=16).collect::<Vec<_>>(), [18]]),
                json!({"batches": [(1..=16).collect::<Vec<_>>()], "error_at": 19}),
                json!([]),
                json!([[0]]),
                json!({
                    "plan": [(1..=16).collect::<Vec<_>>(), [18]],
                    "expected": (1..=16).chain([18]).collect::<Vec<_>>()
                })
            ]
        );
    }

    fn report_unit_rows() {
        use serde_json::json;
        let f = Fixture::new();
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let key = "a".repeat(64);
        let origin = json!(["c".repeat(64), "d".repeat(64), 123]);
        let members = json!([["B", "2".repeat(64)], ["A", "1".repeat(64)]]);
        let partial = json!({"A":"e".repeat(64)});
        let full = json!({"B":"f".repeat(64),"A":"e".repeat(64)});
        let mut input = child.stdin.take().unwrap();
        for (receipt, facts) in [
            (origin.clone(), json!(null)),
            (origin.clone(), partial.clone()),
            (origin.clone(), full.clone()),
            (origin.clone(), json!({})),
            (origin.clone(), json!({"C":"a".repeat(64)})),
            (origin.clone(), json!({"A":"bad"})),
            (json!([key, key, 0]), json!(null)),
            (json!([key, "bad", 1]), json!(null)),
        ] {
            writeln!(
                input,
                "{}",
                json!([
                    "report-unit-row",
                    [key, receipt, "v4.35-\u{1f603}", members, facts]
                ])
            )
            .unwrap();
        }
        drop(input);
        let output = child.wait_with_output().unwrap();
        let replies: Vec<serde_json::Value> = serde_json::Deserializer::from_slice(&output.stdout)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
        Fixture::assert_run(output, 0, "");
        assert_eq!(replies.len(), 8);
        let mut row = json!({"members":["A","B"],"compiler_receipt":origin,
            "fingerprint":"75cc226b18c11504c3b66eb1996d5d671d5646645a2adf8724aba08ab479a2dc",
            "id":"5a81a590214eb54fec0d1f109d6f2b486ca78c7addea0bc0c13b01c310246500"});
        assert_eq!(replies[0], row);
        row["facts"] = partial;
        row["id"] = json!("5feed5626e4061c97857ea3d4a2cee4dab61f996420b0af9a3665f6304b2ec4c");
        assert_eq!(replies[1], row);
        row["facts"] = full;
        row["id"] = json!("56c994f77241a5901736f9f80fbf8c94bea13b9800b3d267e28ee03b0af77377");
        assert_eq!(replies[2], row);
        assert!(replies[3..].iter().all(|reply| reply.is_null()));
    }

    fn report_fingerprints() {
        use serde_json::json;
        use sha2::{Digest, Sha256};
        let f = Fixture::new();
        let a = "a".repeat(64);
        let b = "b".repeat(64);
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        for members in [
            json!([["B", b], ["A", a]]),
            json!([["A", a], ["B", b]]),
            json!([["A", a], ["B", a]]),
            json!([["A", a], ["A", a]]),
            json!([["A", "BAD"]]),
            json!([]),
        ] {
            writeln!(
                input,
                "{}",
                json!(["report-fingerprint", ["lib\u{1f600}", members]])
            )
            .unwrap();
        }
        drop(input);
        let output = child.wait_with_output().unwrap();
        let replies: Vec<serde_json::Value> = serde_json::Deserializer::from_slice(&output.stdout)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
        Fixture::assert_run(output, 0, "");
        let digest = Sha256::digest(format!(
            r#"[["lean-module-shards-v1","report"],"lib\ud83d\ude00",[["A","{a}"],["B","{b}"]]]"#
        ));
        assert_eq!(replies.len(), 6);
        assert_eq!(replies[0], format!("{digest:x}"));
        assert_eq!(replies[0], replies[1]);
        assert_ne!(replies[0], replies[2]);
        assert!(replies[3..].iter().all(|value| value.is_null()));
    }

    fn report_archives() {
        use serde_json::json;
        let f = Fixture::new();
        let key = "a".repeat(64);
        let address = format!("sha256:{key}");
        let candidate = json!([
            "candidates",
            [
                ["A", "first", "uploaded", 75, address],
                ["A", "second", "uploaded", 75, address],
                ["B", "one", "uploaded", 75, address],
                ["B", "two", "uploaded", 76, address],
                ["C", "one", "uploaded", 75, address],
                [
                    "C",
                    "two",
                    "uploaded",
                    75,
                    format!("sha256:{}", "b".repeat(64))
                ],
                ["D", "one", "uploaded", 74, address],
                ["E", "one", "uploaded", true, address],
                ["F", "one", "draft", 80, address],
                ["G", "one", "uploaded", 80, address.to_uppercase()]
            ]
        ]);
        let mut child = Command::new(f.package.join(RUNTIME))
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        writeln!(input, "{candidate}").unwrap();
        let mut header = vec![31, 139, 8, 8, 0, 0, 0, 0, 0, 0];
        header.extend_from_slice(key.as_bytes());
        header.push(0);
        let mut bad_flag = header.clone();
        bad_flag[3] = 0;
        let mut bad_end = header.clone();
        bad_end[74] = 1;
        let mut wrong = header.clone();
        wrong[12] = b'b';
        for (i, bytes) in [&header[..], &header[..74], &bad_flag, &bad_end, &wrong]
            .iter()
            .enumerate()
        {
            let path = f.package.join(format!("sample-{i}"));
            fs::write(&path, bytes).unwrap();
            writeln!(input, "{}", json!(["fingerprint", [path, key]])).unwrap();
        }
        drop(input);
        let output = child.wait_with_output().unwrap();
        let replies: Vec<serde_json::Value> = serde_json::Deserializer::from_slice(&output.stdout)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
        Fixture::assert_run(output, 0, "");
        assert_eq!(
            json!(replies),
            json!([{"A":["first",75,key]},true,false,false,false,false])
        );
    }

    fn report_frontiers() {
        let f = Fixture::new();
        let run = |command: &str, input: &str| {
            let mut child = Command::new(f.package.join(RUNTIME))
                .arg(command)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child
                .stdin
                .take()
                .unwrap()
                .write_all(input.as_bytes())
                .unwrap();
            child.wait_with_output().unwrap()
        };
        let invoke = |input: &str| run("report-frontiers", input);
        let graph = r#"[["A"],["A","B","C","X","U","V"],{"A":["B","C"],"B":["X"],"C":["X"],"U":["V"],"V":["U"]}]"#;
        let mixed = invoke(&format!(
            "{graph}\n{{}}\n{{\"B\":[\"B\",\"X\"]}}\n{{}}\n{{}}\n"
        ));
        let replies: Vec<serde_json::Value> = serde_json::Deserializer::from_slice(&mixed.stdout)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
        Fixture::assert_run(mixed, 0, "");
        assert_eq!(
            replies,
            vec![
                serde_json::json!({"request":["A"]}),
                serde_json::json!({"request":["B","C"]}),
                serde_json::json!({"request":["U"]}),
                serde_json::json!({"request":["V"]}),
                serde_json::json!({"visited":["A","B","C","U","V"],"covered":["B","X"]}),
            ]
        );
        for bad in [r#"{"B":["B"]}"#, r#"{"A":["B"]}"#] {
            let output = invoke(&format!("{graph}\n{bad}\n"));
            assert_eq!(output.status.code(), Some(1));
            assert!(!String::from_utf8_lossy(&output.stdout).contains("visited"));
        }
        let compose = |input: &str| run("report-compose-facts", input);
        let graph = r#"[["A","B","C"],{"A":["Warm","X"],"B":["X"],"C":[],"Warm":["Cut"],"X":[],"Loose":[]},["A","B","C"],true,true]"#;
        for (input, ready) in [
            (r#"["C"]"#, r#"["C","Warm"]"#),
            (
                "[\"C\",\"X\"]\n[\"A\",\"B\"]",
                r#"["A","B","C","Warm","X"]"#,
            ),
        ] {
            let output = compose(&format!(
                "{graph}\n[]\n[]\n[\"Warm\"]\n[\"Warm\"]\n[\"X\"]\n{input}\n"
            ));
            let rows = String::from_utf8(output.stdout.clone()).unwrap();
            Fixture::assert_run(output, 0, "");
            assert_eq!(
                rows.lines().take(6).collect::<Vec<_>>(),
                vec![
                    r#"{"available":["A","B","C"]}"#,
                    r#"{"available":["Warm","X"]}"#,
                    r#"{"parents":["Warm","X"]}"#,
                    r#"{"available":["Warm","X"]}"#,
                    r#"{"raw":["X"]}"#,
                    r#"{"compose":["C","X"]}"#
                ]
            );
            assert!(rows.ends_with(&format!("{{\"ready\":{ready}}}\n")));
        }
        let lane = r#"[["A"],{"A":["External"]},["A"],false,false]"#;
        let blocked = compose(&format!("{lane}\n[]\n[]\n"));
        assert!(blocked.status.success());
        assert!(blocked.stdout.ends_with(b"{\"ready\":[]}\n"));
        Fixture::assert_run(
            compose(&format!("{lane}\n[\"External\"]\n")),
            1,
            "unrequested report",
        );
        Fixture::assert_run(
            compose(&format!("{lane}\n")),
            1,
            "missing composition reply",
        );
        Fixture::assert_run(
            compose("[[\"A\"],{\"A\":[\"A\"]},[\"A\"],false,false]\n[]\n"),
            1,
            "cycle",
        );
    }

    pub fn run() {
        let invoked = env::args_os().next().unwrap();
        let name = Path::new(&invoked).file_name().unwrap().to_str().unwrap();
        if env::var_os("CI_DELAYED").is_some() {
            std::thread::sleep(std::time::Duration::from_millis(350));
            fs::write(host().join("late"), "late").unwrap();
            return;
        }
        if env::var_os("FAKE_HOST").is_some() {
            mock(name);
            return;
        }
        for test in [
            report_prepare,
            report_producer_conflicts,
            report_run,
            ci_preparation_receipts,
            ci_dependencies,
            report_lake,
            native_report_lanes,
            ordinary_publisher,
            report_run_snapshot,
            report_host_argument,
            report_refusals,
            report_output,
            cold_warm_clean,
            refusals_and_recovery,
            judge_batch,
            capacity_budget,
            exits_and_shared_snapshot,
            frozen_reader_entry,
            frozen_entry,
            bindonly_probe,
            public_build_entry,
            read_dependencies,
            isolated_report_reader,
            pr_report_selection,
            published_report_restore,
            report_frontiers,
            report_fact_inputs,
            report_archives,
            report_fingerprints,
            report_sources,
            report_rows_and_hash_stream,
            published_report_selection,
            compiler_owner_selection,
            report_unit_rows,
            report_unit_writes,
            report_address_page,
            report_dispatch,
            report_workers,
            report_session,
            report_worker_owner,
            report_plan,
            report_traces,
            report_shards,
        ] {
            test();
        }
        io::stdout()
            .write_all(b"compiled judge runtime activation controls passed\n")
            .unwrap();
    }
}
