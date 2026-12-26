#![cfg(not(verus_keep_ghost))]

//! Exercise the no-argument refresh driver. Only this Rust binary is on PATH.
use rustix::process::{getpid, kill_process, Signal};
use std::env;
use std::fs;
use std::io::{self, Read, Write};
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

static INVOCATIONS: AtomicUsize = AtomicUsize::new(0);

const STATE: &str = "Golden/Frozen/state";
const PROFILE: &str = "Meta/research-deposit-ledger";
const VERSION: &str = "0.1.0-alpha.40.pr.521";
const PRODUCER: &str = "STRATALINT_LEAN_PRODUCER_DLL";
const DEFAULT_DLL: &str = "tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll";
const CUSTOM_DLL: &str = "caller supplied.dll";
const MEASURER: &str = "STRATALINT_FROZEN_REFRESH_MEASURER";
const INTERFACE: &str = "TRURETURING_FROZEN_INTERFACE_INVENTORY";
const STEPS: [&str; 3] = ["prepare", "report", "align"];
const VALID_SEGMENTS: &str = "A Z9 A_b AZa09 D5 X_Frontier";
const INVALID_SEGMENTS: &str = "a 0A _A A.z A-b Aé";

fn state(root: &Path, source: &str) -> PathBuf {
    root.join(STATE).join(format!("{source}.json"))
}

fn write(path: &Path, data: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, data).unwrap();
}

fn select(root: &Path, module: &str) -> String {
    let source = format!("{module}.lean");
    write(&root.join(&source), "");
    write(&state(root, &source), "original");
    source
}

fn trace(step: &str) {
    let mut calls = fs::OpenOptions::new().append(true).open("calls").unwrap();
    writeln!(calls, "{step}").unwrap();
}

const RUNTIME: &str = "TRURETURING_FROZEN_RUNTIME";
const SELECTOR: &str = "STRATALINT_LEAN_SCOPE_SELECTOR";
// The synthetic 0.1.0-test.921 package supports both entry points.
// Earlier releases such as #901 can prepare but cannot produce.
const PREPARE: &str = "trureturing-report-prepare";
const REPORTER: &str = "trureturing-lean-report";
const READER: &str = "tools/lean-inspector/bin/trureturing-scoped-report";
const BINDINGS: [&str; 4] = ["prepare pin", "prepare root", "report pin", "report root"];

fn binding(root: &Path, step: usize, args: &[String], failure: &str) {
    let (profile, tool, version) = if step < 2 {
        ("Meta/report-prepare", PREPARE, "0.1.0-test.921")
    } else {
        ("Meta/frozen-membership", REPORTER, "0.1.0-alpha.19.pr.517")
    };
    let profile = root.join(profile);
    let call = BINDINGS[step];
    trace(call);
    if step % 2 == 0 {
        assert_eq!(
            args,
            [
                "--quiet",
                "config",
                "get",
                "--file",
                profile.join("mise.toml").to_str().unwrap(),
                &format!("tools.\"http:{tool}\".version")
            ]
        );
        if failure == "blank version" {
            println!("   ");
            return;
        }
        if let Some(previous) = failure.strip_prefix("legacy:") {
            println!("0.1.0-alpha.{previous}");
            return;
        }
        if failure == "moving version" {
            println!("latest");
            return;
        }
        println!("{version}");
    } else {
        let spec = format!("http:{tool}@{version}");
        assert_eq!(
            args,
            [
                "--quiet",
                "-C",
                profile.to_str().unwrap(),
                "exec",
                &spec,
                "--",
                "mise",
                "--quiet",
                "where",
                &spec
            ]
        );
        assert_eq!(env::var("MISE_ACTIVATE_AGGRESSIVE").unwrap(), "1");
        match failure {
            "wrong release" => println!(
                "{}",
                root.join("pinned packages")
                    .join(tool)
                    .join("other")
                    .display()
            ),
            "relative install" => println!("install"),
            "two roots" => println!("{}\n{}", root.display(), root.display()),
            "bad encoding" => io::stdout().write_all(&[0xff]).unwrap(),
            _ => println!(
                "{}",
                root.join("pinned packages")
                    .join(tool)
                    .join(version)
                    .display()
            ),
        }
    }
    eprintln!("private lookup log");
    if failure == call {
        process::exit(19);
    }
}

fn configured(cmd: &mut Command, root: &Path) {
    cmd.env(RUNTIME, root.join("B54 runtime"))
        .env(SELECTOR, root.join("wrong program"))
        .env("GIT_COMMON_DIR", "shared directory")
        .env("STRATALINT_REPORT_FACT_SELECTION", "selected report.json")
        .env("STRATALINT_SCOPED_REPORT_DRIVER", "direct");
}

fn prepare_args(root: &Path, args: &[String], targets: &str) {
    let installs = root.join("pinned packages");
    let prepare = installs.join(PREPARE).join("0.1.0-test.921").join(PREPARE);
    assert_eq!(
        args,
        [
            "-C",
            root.join("Meta/report-prepare").to_str().unwrap(),
            "exec",
            "http:trureturing-report-prepare@0.1.0-test.921",
            "--",
            "/usr/bin/env",
            "-C",
            root.to_str().unwrap(),
            prepare.to_str().unwrap(),
            "--targets",
            targets
        ]
    );
    assert_eq!(env::var("MISE_ACTIVATE_AGGRESSIVE").unwrap(), "1");
    assert_eq!(
        env::var_os(SELECTOR).unwrap(),
        installs
            .join(REPORTER)
            .join("0.1.0-alpha.19.pr.517")
            .join(READER)
    );
    assert_eq!(env::var_os(RUNTIME).unwrap(), root.join("B54 runtime"));
    assert_eq!(env::var("GIT_COMMON_DIR").unwrap(), "shared directory");
    assert!(env::var_os(PRODUCER).is_none());
}

fn worker_args(root: &Path, args: &[String], targets: &str) {
    let installs = root.join("pinned packages");
    let prepare = installs.join(PREPARE).join("0.1.0-test.921").join(PREPARE);
    let profile = root.join("Meta/frozen-membership");
    let cwd = root.to_str().unwrap();
    let mut expected = vec![
        "-C",
        profile.to_str().unwrap(),
        "exec",
        "http:trureturing-lean-report@0.1.0-alpha.19.pr.517",
        "--",
        "/usr/bin/env",
        "-C",
        cwd,
    ];
    if matches!(env::var("CASE").unwrap().as_str(), "slot" | "empty facts") {
        expected.extend([
            "mise",
            "-C",
            "Meta/lean-report-slot",
            "exec",
            "http:trureturing-lean-slot",
            "--",
            "/usr/bin/env",
            "-C",
            cwd,
            "trureturing-lean-slot",
            "run",
        ]);
    }
    let supervisor = env::var("DRIVER").unwrap();
    expected.extend([
        supervisor.as_str(),
        "--role",
        "lean-producer",
        "--lean-slot",
        "--",
        prepare.to_str().unwrap(),
        "produce-scoped-report",
        targets,
    ]);
    assert_eq!(&args[..args.len() - 1], expected);
    let dir = Path::new(args.last().unwrap());
    assert_eq!(dir.canonicalize().unwrap(), dir);
    assert_eq!(dir.parent().unwrap(), root.join("temp files"));
    let report = dir.join("report.json");
    if let Ok(previous) = fs::read_to_string("last report") {
        assert_eq!(Path::new(&previous), report);
    }
    assert_eq!(
        env::var_os(SELECTOR).unwrap(),
        installs
            .join(REPORTER)
            .join("0.1.0-alpha.19.pr.517")
            .join(READER)
    );
    assert_eq!(env::var_os(RUNTIME).unwrap(), root.join("B54 runtime"));
    assert_eq!(env::var("GIT_COMMON_DIR").unwrap(), "shared directory");
    match env::var("CASE").unwrap().as_str() {
        "plain" => assert!(env::var_os("LAKE_BIN").is_none()),
        "empty facts" => assert_eq!(env::var_os("LAKE_BIN").unwrap(), ""),
        _ => assert_eq!(env::var_os("LAKE_BIN").unwrap(), root.join("lake path")),
    }
    assert_eq!(
        env::var("STRATALINT_LEAN_REPORT_LOG_DIR").unwrap(),
        "retained logs"
    );
    assert_eq!(env::var("MISE_ACTIVATE_AGGRESSIVE").unwrap(), "1");
    assert!(env::var_os(PRODUCER).is_none());
    fs::write("last report", report.to_str().unwrap()).unwrap();
    if let Some(mode) = env::var_os("SUPERVISE") {
        // The activation double has verified the entire command. Now
        // re-enter the candidate driver with or without delegated admission.
        let mut child = Command::new(&supervisor);
        child.args(["--role", "lean-producer"]);
        if mode == "delegated" {
            child.arg("--lean-slot");
        }
        let status = child
            .arg("--")
            .args(&args[args.len() - 4..])
            .status()
            .unwrap();
        process::exit(status.code().unwrap());
    }
    // Even a late diagnostic failure can leave a complete report.
    if env::var("FAIL").unwrap() == "1:report"
        && env::var_os("ROLLBACK_FAILED").is_some()
        && report.is_file()
    {
        // A real failed final install leaves the old report in place.
        // Model the publisher's failed restoration of the provenance file.
        let sidecar = dir.join("report.json.provenance.json");
        let backup = dir.join(".previous-attempt/raw-lean-report.json.provenance.json");
        fs::create_dir(backup.parent().unwrap()).unwrap();
        fs::hard_link(&sidecar, &backup).unwrap();
        fs::remove_file(&sidecar).unwrap();
        fs::create_dir(&sidecar).unwrap();
        assert!(fs::rename(&backup, &sidecar).is_err());
        return;
    }
    fs::write(dir.join("report.json.provenance.json"), targets).unwrap();
    fs::write(report, targets).unwrap();
}

fn selected_cases(root: &Path, one: &[String]) {
    let packages = root.join("pinned packages");
    let preparer = packages.join(PREPARE).join("0.1.0-test.921").join(PREPARE);
    let inspector = packages.join(REPORTER).join("0.1.0-alpha.19.pr.517");
    let frontend = inspector.join("tools/lean-inspector").join(REPORTER);
    let selector = inspector.join(READER);
    let runtime = root.join("B54 runtime");
    // Same-name binaries on PATH exist even if the selected package does not.
    for path in [
        root.join("bin").join(REPORTER),
        root.join("bin").join(PREPARE),
        root.join("bin/trureturing-scoped-report"),
        runtime.clone(),
        packages.join(PREPARE).join("other").join(PREPARE),
        preparer.clone(),
        frontend.clone(),
        selector.clone(),
    ] {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::copy(env::current_exe().unwrap(), path).unwrap();
    }
    let reject = |key: &str, failure: &str, count: usize| {
        let mut cmd = command(root);
        configured(&mut cmd, root);
        cmd.env(key, failure);
        let mut calls = vec!["pin"];
        calls.extend(&BINDINGS[..count]);
        let result = invoke(root, &mut cmd, &calls, 1);
        assert!(result.stdout.is_empty());
        let diagnostic = String::from_utf8(result.stderr).unwrap();
        assert!(
            !diagnostic.is_empty()
                && !diagnostic.contains("private")
                && !diagnostic.contains("panicked")
        );
    };
    for invalid in [
        "",
        "B54 runtime",
        root.join("missing runtime").to_str().unwrap(),
    ] {
        reject(RUNTIME, invalid, 0);
    }
    for (i, phase) in BINDINGS.iter().enumerate() {
        reject("FAIL", phase, i + 1);
    }
    for old in [
        "1.pr.87", "2.pr.185", "3.pr.188", "4.pr.190", "5.pr.233", "6.pr.233", "7.pr.233",
    ] {
        reject("FAIL", &format!("legacy:{old}"), 1);
    }
    for (case, n) in [
        ("blank version", 1),
        ("moving version", 1),
        ("wrong release", 2),
        ("relative install", 2),
        ("two roots", 2),
        ("bad encoding", 2),
    ] {
        reject("FAIL", case, n);
    }
    for (path, n) in [(&preparer, 2), (&frontend, 4), (&selector, 4)] {
        let kept = path.with_extension("saved");
        fs::rename(path, &kept).unwrap();
        reject("FAIL", "", n);
        symlink(root.join("bin").join(REPORTER), path).unwrap();
        reject("FAIL", "", n);
        fs::remove_file(path).unwrap();
        fs::write(path, b"not executable").unwrap();
        reject("FAIL", "", n);
        fs::rename(kept, path).unwrap();
    }
    // A same-name executable on PATH must not repair a withdrawn pin.
    for (path, count) in [(&preparer, 2), (&selector, 4)] {
        let kept = path.with_extension("saved");
        fs::rename(path, &kept).unwrap();
        reject("STRATALINT_SCOPED_REPORT_DRIVER", "lake", count);
        fs::rename(kept, path).unwrap();
    }
    for code in [19, -15] {
        run_batches(root, one, true, Some((0, "prepare", code)), true);
    }
    // Stop at a report fault before any ledger call, then restore that same request.
    run_batches(root, one, false, Some((0, "report", 19)), true);
    run_batches(root, one, false, None, true);
}

fn shim(tool: &str, args: &[String]) {
    let root = env::current_dir().unwrap();
    assert_eq!(root, Path::new(&env::var_os("HOST").unwrap()));
    assert_eq!(io::stdin().read(&mut [0]).unwrap(), 0);
    let profile = root.join(PROFILE);
    let failure = env::var("FAIL").unwrap();
    let calls = fs::read_to_string("calls").unwrap();
    if tool == "mise" && args.first().is_some_and(|arg| arg == "--quiet") {
        if !calls.is_empty() {
            return binding(&root, calls.lines().count() - 1, args, &failure);
        }
        trace("pin");
        assert!(calls.is_empty(), "repeated version lookup");
        assert_eq!(
            args,
            [
                "--quiet",
                "config",
                "get",
                "--file",
                profile.join("mise.toml").to_str().unwrap(),
                r#"tools."http:trureturing-lean-deposit".version"#,
            ]
        );
        eprintln!("private mise diagnostic");
        match failure.as_str() {
            "empty" => (),
            "non-UTF8" => io::stdout().write_all(&[0xff]).unwrap(),
            "blank" => println!("  \t "),
            "bad pin" => {
                println!("{VERSION}");
                process::exit(19);
            }
            _ => println!(" {VERSION} "),
        }
        return;
    }

    let selected = env::var_os(RUNTIME).is_some();
    let step = match tool {
        "mise" if args.iter().any(|s| s == "--targets") => "prepare",
        "python3" if !selected => "prepare",
        "mise" if args.iter().any(|s| s == "produce-scoped-report") => "report",
        "bash" => "report",
        "mise" => "align",
        _ => {
            trace(tool);
            panic!("unexpected tool {tool}");
        }
    };
    trace(step);
    let index = calls
        .lines()
        .filter(|line| *line != "native worker")
        .count()
        .checked_sub(if selected { 1 + BINDINGS.len() } else { 1 })
        .expect("missing pin");
    assert_eq!(step, STEPS[index % 3]);
    let batch = index / 3;
    let all = env::var("SOURCES").unwrap();
    let sources: Vec<_> = all.lines().skip(batch * 32).take(32).collect();
    assert!(!sources.is_empty());
    let targets = sources
        .iter()
        .map(|s| s.strip_suffix(".lean").unwrap().replace('/', "."))
        .collect::<Vec<_>>()
        .join(" ");
    let route = env::var("CASE").unwrap_or_default();
    let ordinary = matches!(route.as_str(), "slot" | "plain" | "empty facts");
    if ordinary && step == "report" {
        assert_eq!(tool, "mise", "ordinary batch must use pinned activation");
        worker_args(&root, args, &targets);
    } else if selected && step == "prepare" {
        prepare_args(&root, args, &targets);
    } else if step != "align" {
        assert_eq!(
            env::var_os(PRODUCER).unwrap(),
            env::var_os("EXPECTED_DLL").unwrap()
        );
    }
    match step {
        "prepare" if selected => (),
        "prepare" => assert_eq!(
            args,
            [
                "-B",
                "tools/lean-inspector/build_inputs.py",
                "prepare",
                "--targets",
                &targets,
            ]
        ),
        "report" if ordinary => (),
        "report" => {
            assert_eq!(tool, "bash");
            if selected {
                let facts = env::var("STRATALINT_REPORT_FACT_SELECTION").ok();
                let driver = env::var("STRATALINT_SCOPED_REPORT_DRIVER").ok();
                let expected = match route.as_str() {
                    "facts" => (Some("selected report.json"), None),
                    "driver" => (None, Some("direct")),
                    _ => (Some("selected report.json"), Some("direct")),
                };
                assert_eq!((facts.as_deref(), driver.as_deref()), expected);
                assert_eq!(env::var_os(SELECTOR).unwrap(), root.join("wrong program"));
            }
            assert_eq!(args.len(), 5);
            assert_eq!(
                &args[..4],
                [
                    "tools/scripts/report/lean-report-scoped.sh",
                    "--targets",
                    &targets,
                    "--output",
                ]
            );
            let report = Path::new(&args[4]);
            assert!(report.is_absolute());
            assert_eq!(
                report.parent().unwrap().parent().unwrap(),
                root.join("temp files")
            );
            fs::write("last report", &args[4]).unwrap();
            fs::write(report, targets).unwrap();
        }
        "align" => {
            // A producer selected for preparation alone must not leak into
            // the writer. An explicit caller setting is still inherited.
            let expected = env::var_os("EXPECTED_DLL").unwrap();
            assert_eq!(
                env::var_os(PRODUCER),
                (Path::new(&expected) != root.join(DEFAULT_DLL)).then_some(expected)
            );
            assert_eq!(env::var("MISE_ACTIVATE_AGGRESSIVE").unwrap(), "1");
            assert_eq!(
                env::var_os(MEASURER).unwrap(),
                env::var_os("DRIVER").unwrap()
            );
            assert_eq!(
                PathBuf::from(env::var_os(INTERFACE).unwrap()),
                root.join("interface inventory")
            );
            let report = fs::read_to_string("last report").unwrap();
            let spec = format!("http:trureturing-lean-deposit@{VERSION}");
            let mut expected = vec![
                "-C",
                profile.to_str().unwrap(),
                "exec",
                &spec,
                "--",
                "/usr/bin/env",
                "-C",
                root.to_str().unwrap(),
                "trureturing-lean-deposit",
                "ledger-align",
                "--refresh-annotations",
                "--candidate-lean-report",
                &report,
            ];
            for &source in &sources {
                expected.extend(["--selector", source]);
            }
            assert_eq!(args, expected.as_slice());
            assert_eq!(fs::read_to_string(report).unwrap(), targets);
        }
        _ => unreachable!(),
    }
    if env::var_os("NOISY").is_some() {
        writeln!(io::stdout(), "{step} progress").unwrap();
        eprintln!("{step} diagnostic");
    }
    if failure == format!("{batch}:{step}") {
        if env::var_os("SIGNAL").is_some() {
            kill_process(getpid(), Signal::TERM).unwrap();
        }
        process::exit(env::var("EXIT_CODE").unwrap().parse().unwrap());
    }
    if step == "align" {
        for source in sources {
            fs::write(state(&root, source), "aligned").unwrap();
        }
    }
}

fn invoke(root: &Path, cmd: &mut Command, expected: &[&str], status: i32) -> Output {
    let calls = root.join("calls");
    fs::write(&calls, "").unwrap();
    let report = root.join("last report");
    if report.exists() {
        fs::remove_file(&report).unwrap();
    }
    let result = cmd.output().unwrap();
    INVOCATIONS.fetch_add(1, Ordering::Relaxed);
    assert_eq!(result.status.code(), Some(status), "{cmd:?}: {result:?}");
    assert_eq!(
        fs::read_to_string(calls)
            .unwrap()
            .lines()
            .collect::<Vec<_>>(),
        expected,
        "{result:?}"
    );
    if report.exists() {
        let path = fs::read_to_string(report).unwrap();
        let parent = Path::new(&path).parent().unwrap();
        if cmd.get_envs().any(|(name, _)| name == "ROLLBACK_FAILED") {
            assert_eq!(parent.parent().unwrap(), root.join("temp files"));
            let prior = fs::read_to_string(
                parent.join(".previous-attempt/raw-lean-report.json.provenance.json"),
            )
            .unwrap();
            assert_eq!(
                prior,
                (0..32)
                    .map(|n| format!("D5.A{n:02}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            );
            assert_eq!(fs::read_to_string(&path).unwrap(), prior);
            assert!(parent.join("report.json.provenance.json").is_dir());
            fs::remove_dir_all(parent).unwrap();
        }
        assert!(!parent.exists(), "{path}");
    }
    assert_eq!(fs::read_dir(root.join("temp files")).unwrap().count(), 0);
    result
}

fn command(root: &Path) -> Command {
    let driver = env::var_os("FROZEN_REFRESH_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-frozen-refresh").into());
    let driver = fs::canonicalize(driver).unwrap();
    let mut cmd = Command::new(&driver);
    cmd.current_dir(root)
        .env_clear()
        .env("PATH", root.join("bin"))
        .env("TMPDIR", root.join("temp files"))
        .env("HOST", root)
        .env("DRIVER", &driver)
        .env(MEASURER, root.join("wrong measurer"))
        .env(INTERFACE, root.join("interface inventory"))
        .env("MISE_ACTIVATE_AGGRESSIVE", "0")
        .env("FAIL", "");
    cmd
}

fn invalid(root: &Path, error: &str) {
    let result = invoke(root, &mut command(root), &[], 1);
    assert!(result.stdout.is_empty());
    assert_eq!(
        result.stderr,
        format!("FROZEN_REFRESH_INVALID {error}\n").as_bytes()
    );
}

fn empty(root: &Path) {
    let result = invoke(root, &mut command(root), &[], 0);
    assert_eq!(result.stdout, b"FROZEN_REFRESH_OK selectors=0\n");
    assert!(result.stderr.is_empty());
}

fn validation(root: &Path) {
    empty(root);
    for missing in ["lakefile.toml", "lean-toolchain", ""] {
        let mut cmd = command(root);
        if missing.is_empty() {
            cmd.arg("unexpected");
        } else {
            fs::remove_file(root.join(missing)).unwrap();
        }
        let result = invoke(root, &mut cmd, &[], 2);
        assert!(result.stdout.is_empty());
        assert!(String::from_utf8(result.stderr)
            .unwrap()
            .contains("from the consumer root"));
        if !missing.is_empty() {
            write(&root.join(missing), "");
        }
    }
    let dir = root.join(STATE);
    write(&dir, "");
    invalid(root, &format!("state root {STATE}"));
    fs::remove_file(&dir).unwrap();
    for target in [root.to_owned(), root.join("missing")] {
        symlink(target, &dir).unwrap();
        invalid(root, &format!("state root {STATE}"));
        fs::remove_file(&dir).unwrap();
    }
    fs::create_dir(&dir).unwrap();
    empty(root);
    let source = select(root, "D5/Valid");
    let link = dir.join("D5/Link.lean.json");
    for target in [root.to_owned(), root.join(&source), root.join("missing")] {
        symlink(target, &link).unwrap();
        invalid(root, &format!("state path {STATE}/D5/Link.lean.json"));
        fs::remove_file(&link).unwrap();
    }
    let mut bad = vec![
        "Bad.lean".to_owned(),
        "X.json".into(),
        "M.lean.json.json".into(),
    ];
    bad.extend(
        INVALID_SEGMENTS
            .split_whitespace()
            .map(|s| format!("{s}.lean.json")),
    );
    for name in bad {
        let path = dir.join("D5").join(&name);
        write(&path, "");
        invalid(root, &format!("state path {STATE}/D5/{name}"));
        fs::remove_file(path).unwrap();
    }
    fs::remove_file(root.join(&source)).unwrap();
    invalid(root, &format!("missing source {source}"));
    fs::remove_file(state(root, &source)).unwrap();
}

fn batches(root: &Path, paths: &[String], custom: bool, fail: Option<(usize, &str, i32)>) {
    run_batches(root, paths, custom, fail, false);
}
fn run_batches(
    root: &Path,
    paths: &[String],
    custom: bool,
    fail: Option<(usize, &str, i32)>,
    selected: bool,
) {
    route_batches(
        root,
        paths,
        custom,
        fail,
        if selected { "both" } else { "host" },
    );
}
fn route_batches(
    root: &Path,
    paths: &[String],
    custom: bool,
    fail: Option<(usize, &str, i32)>,
    route: &str,
) {
    let selected = route != "host";
    let recovery = fail == Some((1, "report", 2));
    let mut sources = paths.to_vec();
    sources.sort();
    let mut cmd = command(root);
    cmd.env("SOURCES", sources.join("\n"));
    if recovery {
        cmd.env("ROLLBACK_FAILED", "1");
    }
    if custom && paths.len() == 1 {
        cmd.env(PRODUCER, "").env("EXPECTED_DLL", "");
    } else if custom {
        cmd.env(PRODUCER, CUSTOM_DLL)
            .env("EXPECTED_DLL", CUSTOM_DLL);
    } else {
        cmd.env("EXPECTED_DLL", root.join(DEFAULT_DLL));
    }
    // Check both silent and noisy downstream commands, including signal exits.
    let noisy = custom || fail.is_some_and(|(_, _, exit)| exit < 0);
    if noisy {
        cmd.env("NOISY", "1");
    }
    let mut calls = vec!["pin"];
    if selected {
        configured(&mut cmd, root);
        calls.extend(BINDINGS);
        cmd.env("CASE", route);
        if route != "both" {
            cmd.env_remove("STRATALINT_SCOPED_REPORT_DRIVER")
                .env_remove("STRATALINT_REPORT_FACT_SELECTION")
                .env("LAKE_BIN", root.join("lake path"))
                .env("STRATALINT_LEAN_REPORT_LOG_DIR", "retained logs");
            if matches!(route, "plain" | "slot" | "empty facts") {
                cmd.env("TMPDIR", root.join("temp alias"));
            }
            match route {
                "facts" => {
                    cmd.env("STRATALINT_REPORT_FACT_SELECTION", "selected report.json");
                }
                "driver" => {
                    cmd.env("STRATALINT_SCOPED_REPORT_DRIVER", "direct");
                }
                "empty facts" => {
                    cmd.env("STRATALINT_REPORT_FACT_SELECTION", "")
                        .env("LAKE_BIN", "");
                }
                "plain" => {
                    cmd.env_remove("LAKE_BIN");
                }
                "slot" => (),
                _ => panic!("unknown test case"),
            }
        }
    }
    let mut out = String::new();
    let mut err = String::new();
    let mut completed = 0;
    'batches: for (batch, group) in sources.chunks(32).enumerate() {
        out.push_str(&format!(
            "FROZEN_REFRESH_BATCH selectors={}-{}/{}\n",
            completed + 1,
            completed + group.len(),
            sources.len()
        ));
        for step in STEPS {
            calls.push(step);
            if noisy {
                out.push_str(&format!("{step} progress\n"));
                err.push_str(&format!("{step} diagnostic\n"));
            }
            if let Some((at, stage, exit)) = fail {
                if at == batch && stage == step {
                    cmd.env("FAIL", format!("{at}:{stage}"))
                        .env("EXIT_CODE", exit.to_string());
                    if exit < 0 {
                        cmd.env("SIGNAL", "1");
                    }
                    err.push_str(&format!("FROZEN_REFRESH_FAILED exit={exit}\n"));
                    break 'batches;
                }
            }
        }
        completed += group.len();
    }
    if fail.is_none() {
        out.push_str(&format!("FROZEN_REFRESH_OK selectors={}\n", sources.len()));
    }
    let start = Instant::now();
    let result = invoke(root, &mut cmd, &calls, i32::from(fail.is_some()));
    if recovery {
        let path = fs::read_to_string(root.join("last report")).unwrap();
        let parent = Path::new(&path).parent().unwrap();
        err.push_str(&format!(
            "Frozen report recovery directory: {}\n",
            parent.display()
        ));
    }
    assert_eq!(result.stdout, out.as_bytes(), "{fail:?}");
    assert_eq!(result.stderr, err.as_bytes(), "{fail:?}");
    for (i, source) in sources.iter().enumerate() {
        assert_eq!(
            fs::read_to_string(state(root, source)).unwrap(),
            if i < completed { "aligned" } else { "original" },
            "{source} {fail:?}"
        );
    }
    println!(
        "selectors={} failure={fail:?} pinned={selected} route={route} elapsed={:?}",
        sources.len(),
        start.elapsed()
    );
}

// The candidate traverses both invocations. No staged supervisor or
// script is installed. The exact selected worker and profile are doubles.
fn supervised(root: &Path, source: &str, delegated: bool, code: i32) {
    let pool = root.join("supervision");
    let mut cmd = command(root);
    configured(&mut cmd, root);
    cmd.env_remove("STRATALINT_SCOPED_REPORT_DRIVER")
        .env_remove("STRATALINT_REPORT_FACT_SELECTION")
        .env("CASE", if delegated { "plain" } else { "slot" })
        .env("SUPERVISE", if delegated { "delegated" } else { "held" })
        .env("STRATALINT_SUPERVISOR_ROOT", &pool)
        .env("STRATALINT_LEAN_REPORT_LOG_DIR", "retained logs")
        .env("SOURCES", source)
        .env("EXPECTED_DLL", root.join(DEFAULT_DLL))
        .env("WORKER_EXIT", code.to_string());
    if delegated {
        cmd.env_remove("LAKE_BIN");
    } else {
        cmd.env("LAKE_BIN", root.join("lake path"));
    }
    let mut calls = vec!["pin"];
    calls.extend(BINDINGS);
    calls.extend(["prepare", "report", "native worker"]);
    if code == 0 {
        calls.push("align");
    }
    write(&state(root, source), "original");
    let result = invoke(root, &mut cmd, &calls, i32::from(code != 0));
    let err = String::from_utf8(result.stderr).unwrap();
    assert_eq!(
        err.matches("RESOURCE_OBSERVATION stage=report-supervisor-lean-producer ")
            .count(),
        1,
        "{err}"
    );
    assert!(!err.contains("panicked"), "{err}");
    assert_eq!(
        fs::read_to_string(state(root, source)).unwrap(),
        if code == 0 { "aligned" } else { "original" }
    );
    if code != 0 {
        assert!(
            err.ends_with(&format!("FROZEN_REFRESH_FAILED exit={code}\n")),
            "{err}"
        );
    }
    for dir in ["runs", "slots"] {
        assert_eq!(fs::read_dir(pool.join(dir)).unwrap().count(), 0);
    }
}

// The host override entered the supervisor directly, even with a
// configured #94 profile. Use the real supervisor, not the mise double.
fn explicit_lake(
    root: &Path,
    sources: &[String],
    facts: Option<&str>,
    lake: Option<&str>,
    fail: Option<usize>,
) {
    let mut sources = sources.to_owned();
    sources.sort();
    let pool = root.join("supervision");
    let mut cmd = command(root);
    configured(&mut cmd, root);
    cmd.env("STRATALINT_SCOPED_REPORT_DRIVER", "lake")
        .env("STRATALINT_SUPERVISOR_ROOT", &pool)
        .env("STRATALINT_LEAN_REPORT_LOG_DIR", "retained logs")
        .env("CASE", "lake")
        .env("SOURCES", sources.join("\n"))
        .env(PRODUCER, CUSTOM_DLL)
        .env("EXPECTED_DLL", CUSTOM_DLL);
    if let Some(path) = facts {
        cmd.env("STRATALINT_REPORT_FACT_SELECTION", path)
            .env("EXPECTED_FACTS", path);
    } else {
        cmd.env_remove("STRATALINT_REPORT_FACT_SELECTION");
    }
    if let Some(path) = lake {
        let path = if path.is_empty() {
            PathBuf::new()
        } else {
            root.join(path)
        };
        cmd.env("LAKE_BIN", &path).env("EXPECTED_LAKE", path);
    }
    if let Some(at) = fail {
        cmd.env("FAIL", format!("{at}:report"))
            .env("EXIT_CODE", "19");
    }
    let mut calls = vec!["pin"];
    calls.extend(BINDINGS);
    let mut completed = 0;
    for (batch, paths) in sources.chunks(32).enumerate() {
        calls.extend(["prepare", "report"]);
        if Some(batch) == fail {
            break;
        }
        calls.push("align");
        completed += paths.len();
    }
    let started = Instant::now();
    let output = invoke(root, &mut cmd, &calls, i32::from(fail.is_some()));
    let err = String::from_utf8(output.stderr).unwrap();
    assert_eq!(
        err.matches("RESOURCE_OBSERVATION stage=report-supervisor-lean-producer ")
            .count(),
        calls.iter().filter(|&&call| call == "report").count(),
        "{err}"
    );
    let stdout = String::from_utf8(output.stdout).unwrap();
    let reports = calls.iter().filter(|&&step| step == "report").count();
    for n in 0..reports {
        assert_eq!(
            stdout
                .lines()
                .filter(|&s| s == format!("explicit worker {n}"))
                .count(),
            1
        );
        assert_eq!(
            err.lines()
                .filter(|&s| s == format!("explicit diagnostic {n}"))
                .count(),
            1
        );
    }
    assert!(!err.contains("panicked"), "{err}");
    assert_eq!(
        err.contains("FROZEN_REFRESH_FAILED exit=19"),
        fail.is_some(),
        "{err}"
    );
    assert_eq!(stdout.contains("FROZEN_REFRESH_OK"), fail.is_none());
    for (i, source) in sources.iter().enumerate() {
        assert_eq!(
            fs::read_to_string(state(root, source)).unwrap(),
            if i < completed { "aligned" } else { "original" }
        );
    }
    for path in ["runs", "slots"] {
        assert_eq!(fs::read_dir(pool.join(path)).unwrap().count(), 0);
    }
    println!(
        "explicit Lake selectors={} facts={facts:?} lake={lake:?} failed={fail:?} elapsed={:?}",
        sources.len(),
        started.elapsed()
    );
}

fn invalid_overrides(root: &Path, source: &str) {
    use std::os::unix::ffi::OsStrExt;
    let pool = root.join("supervision");
    write(&state(root, source), "original");
    for (raw, fault, exit) in [
        (b"".as_slice(), "prepare", 19),
        (b"Lake", "deadline", 2),
        (b"lake ", "slot", 2),
        (b"lake ", "old", 64),
        (b"direct ", "unexpected success", 2),
        (b"", "", 2),
        (b"DIRECT", "", 2),
        (b"lake\xff", "", 2),
        (b" ", "", 2),
    ] {
        let start = Instant::now();
        let mut cmd = command(root);
        configured(&mut cmd, root);
        let driver = std::ffi::OsStr::from_bytes(raw);
        cmd.env("SOURCES", source)
            .env("STRATALINT_SCOPED_REPORT_DRIVER", driver)
            .env("EXPECTED_DRIVER", driver)
            .env("STRATALINT_SUPERVISOR_ROOT", &pool)
            .env("CASE", "invalid")
            .env("FAULT", fault);
        let mut calls = vec!["pin"];
        calls.extend(BINDINGS);
        calls.push("prepare");
        match fault {
            "prepare" => {
                cmd.env("FAIL", "0:prepare").env("EXIT_CODE", "19");
            }
            "slot" => {
                write(
                    &pool.join("slots/slot-1.lock/owner"),
                    &format!("{}|Thu Jan 1 00:00:00 2026\n", process::id()),
                );
                cmd.env("HOLDER_PID", process::id().to_string())
                    .env("STRATALINT_LEAN_MAX_CONCURRENCY", "1")
                    .env("STRATALINT_LOCK_TIMEOUT_SECONDS", "1");
            }
            "deadline" => {
                cmd.env("PREFLIGHT_DEADLINE_AT", "1");
            }
            _ => calls.push("report"),
        }
        let result = invoke(root, &mut cmd, &calls, 1);
        let stderr = String::from_utf8(result.stderr).unwrap();
        assert!(
            stderr
                .lines()
                .any(|line| line == format!("FROZEN_REFRESH_FAILED exit={exit}")),
            "{stderr}"
        );
        assert_eq!(
            stderr.contains("PREFLIGHT_BUDGET_EXHAUSTED"),
            fault == "deadline",
            "{stderr}"
        );
        assert_eq!(
            stderr.contains("must be lake or direct"),
            fault.is_empty(),
            "{stderr}"
        );
        assert_eq!(
            stderr
                .matches("RESOURCE_OBSERVATION stage=report-supervisor-lean-producer ")
                .count(),
            usize::from(fault != "prepare"),
            "{stderr}"
        );
        assert!(!stderr.contains("panicked"), "{stderr}");
        assert_eq!(result.stdout, b"FROZEN_REFRESH_BATCH selectors=1-1/1\n");
        assert_eq!(fs::read(state(root, source)).unwrap(), b"original");
        assert_eq!(
            stderr.contains("timed out waiting for a Lean slot"),
            fault == "slot",
            "{stderr}"
        );
        if fault == "slot" {
            assert!(stderr.contains("command=test holder"), "{stderr}");
            let slot = pool.join("slots/slot-1.lock");
            let owner = slot.join("owner");
            assert_eq!(
                fs::read_to_string(&owner).unwrap(),
                format!("{}|Thu Jan 1 00:00:00 2026\n", process::id())
            );
            fs::remove_file(owner).unwrap();
            fs::remove_dir(slot).unwrap();
        }
        for name in ["runs", "slots"] {
            assert_eq!(fs::read_dir(pool.join(name)).unwrap().count(), 0);
        }
        println!(
            "invalid override {raw:?} {fault} elapsed={:?}",
            start.elapsed()
        );
    }
}

fn invalid_worker(args: &[String]) {
    let root = pinned_worker_root();
    assert_eq!(args.len(), 4);
    assert_eq!(args[1], "check-scoped-driver");
    assert_eq!(args[2], "D5.Selected");
    assert_eq!(
        Path::new(&args[3]).parent(),
        Some(root.join("temp files").as_path())
    );
    assert_eq!(
        env::var_os("STRATALINT_SCOPED_REPORT_DRIVER"),
        env::var_os("EXPECTED_DRIVER")
    );
    assert_eq!(
        env::var("STRATALINT_REPORT_FACT_SELECTION").unwrap(),
        "selected report.json"
    );
    trace("report");
    match env::var("FAULT").unwrap().as_str() {
        "old" => process::exit(64),
        "unexpected success" => {
            fs::write(Path::new(&args[3]).join("report.json"), "stale").unwrap();
        }
        _ => {
            eprintln!("lean-report-scoped: STRATALINT_SCOPED_REPORT_DRIVER must be lake or direct");
            process::exit(2)
        }
    }
}

fn pinned_worker_root() -> PathBuf {
    let root = env::current_dir().unwrap();
    assert_eq!(root, PathBuf::from(env::var_os("HOST").unwrap()));
    assert_eq!(
        env::current_exe().unwrap().canonicalize().unwrap(),
        root.join("pinned packages")
            .join(PREPARE)
            .join("0.1.0-test.921")
            .join(PREPARE)
    );
    assert_eq!(
        env::var_os(SELECTOR).unwrap(),
        root.join("pinned packages")
            .join(REPORTER)
            .join("0.1.0-alpha.19.pr.517")
            .join(READER)
    );
    assert_eq!(env::var_os(RUNTIME).unwrap(), root.join("B54 runtime"));
    assert_eq!(env::var_os("PATH").unwrap(), root.join("bin"));
    assert_eq!(env::var("MISE_ACTIVATE_AGGRESSIVE").unwrap(), "0");
    assert!(env::var_os(PRODUCER).is_none());
    assert!(root.join("supervision/slots/slot-1.lock/owner").is_file());
    assert!(env::temp_dir().starts_with(root.join("supervision/runs")));
    root
}

fn lake_worker(args: &[String]) {
    let root = pinned_worker_root();
    assert_eq!(env::var_os("LAKE_BIN"), env::var_os("EXPECTED_LAKE"));
    assert_eq!(
        env::var_os("STRATALINT_REPORT_FACT_SELECTION"),
        env::var_os("EXPECTED_FACTS")
    );
    assert_eq!(env::var("STRATALINT_SCOPED_REPORT_DRIVER").unwrap(), "lake");
    assert_eq!(
        env::var("STRATALINT_LEAN_REPORT_LOG_DIR").unwrap(),
        "retained logs"
    );
    let batch = fs::read_to_string("calls")
        .unwrap()
        .lines()
        .filter(|s| *s == "report")
        .count();
    let wanted = env::var("SOURCES")
        .unwrap()
        .lines()
        .skip(batch * 32)
        .take(32)
        .map(|s| s.strip_suffix(".lean").unwrap().replace('/', "."))
        .collect::<Vec<_>>()
        .join(" ");
    assert_eq!(args.len(), 4);
    assert_eq!(args[1], "produce-scoped-report");
    assert_eq!(args[2], wanted);
    let directory = Path::new(&args[3]);
    assert_eq!(directory.canonicalize().unwrap(), directory);
    assert_eq!(directory.parent().unwrap(), root.join("temp files"));
    let report = directory.join("report.json");
    if batch > 0 {
        assert_eq!(
            fs::read_to_string("last report").unwrap(),
            report.to_str().unwrap()
        );
    }
    println!("explicit worker {batch}");
    eprintln!("explicit diagnostic {batch}");
    trace("report");
    fs::write("last report", report.to_str().unwrap()).unwrap();
    fs::write(report, wanted).unwrap();
    if env::var("FAIL").unwrap() == format!("{batch}:report") {
        process::exit(19);
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let tool = Path::new(&args[0]).file_name().unwrap().to_str().unwrap();
    if tool == "ps" {
        if args[1] == "-ww" {
            assert_eq!(env::var("FAULT").as_deref(), Ok("slot"));
            let pid = env::var("HOLDER_PID").unwrap();
            assert_eq!(&args[1..], ["-ww", "-o", "command=", "-p", &pid]);
            println!("test holder");
            return;
        }
        let parent = rustix::process::getppid()
            .unwrap()
            .as_raw_nonzero()
            .to_string();
        assert_eq!(&args[1..4], ["-o", "lstart=", "-p"]);
        assert_eq!(args.len(), 5);
        assert!(args[4] == parent || env::var("HOLDER_PID").ok().as_ref() == Some(&args[4]));
        println!("Thu Jan 1 00:00:00 2026");
        return;
    }
    if tool == PREPARE && env::var("CASE").as_deref() == Ok("invalid") {
        return invalid_worker(&args);
    }
    if tool == PREPARE && env::var("CASE").as_deref() == Ok("lake") {
        return lake_worker(&args);
    }
    if tool == PREPARE && env::var_os("SUPERVISE").is_some() {
        trace("native worker");
        assert_eq!(args.len(), 4);
        assert_eq!(args[1], "produce-scoped-report");
        assert_eq!(args[2], "D5.Selected");
        let pool = PathBuf::from(env::var_os("STRATALINT_SUPERVISOR_ROOT").unwrap());
        assert_eq!(
            pool.join("slots/slot-1.lock/owner").is_file(),
            env::var("SUPERVISE").unwrap() == "delegated"
        );
        assert!(env::temp_dir().starts_with(pool.join("runs")));
        assert_eq!(env::var("LC_ALL").unwrap(), "C");
        assert!(env::var_os(PRODUCER).is_none());
        fs::write(Path::new(&args[3]).join("report.json"), &args[2]).unwrap();
        process::exit(env::var("WORKER_EXIT").unwrap().parse().unwrap());
    }
    if matches!(
        tool,
        PREPARE | REPORTER | "trureturing-scoped-report" | "B54 runtime"
    ) {
        trace(tool);
        process::exit(71);
    }
    if matches!(tool, "mise" | "python3" | "bash" | "dotnet") {
        return shim(tool, &args[1..]);
    }
    let temp = tempfile::Builder::new()
        .prefix("refresh consumer ")
        .tempdir()
        .unwrap();
    let root = &temp.path().canonicalize().unwrap();
    for dir in ["bin", "temp files"] {
        fs::create_dir(root.join(dir)).unwrap();
    }
    for name in ["lakefile.toml", "lean-toolchain"] {
        write(&root.join(name), "");
    }
    for name in ["python3", "bash", "mise", "dotnet", "ps"] {
        symlink(env::current_exe().unwrap(), root.join("bin").join(name)).unwrap();
    }
    validation(root);
    invoke(root, command(root).env(RUNTIME, ""), &[], 0);
    write(
        &root.join(PROFILE).join("mise.toml"),
        &format!("[tools]\n\"http:trureturing-lean-deposit\" = {{ version = \"{VERSION}\" }}\n"),
    );
    let mut empty = command(root);
    configured(&mut empty, root);
    let result = invoke(
        root,
        empty.env("STRATALINT_SCOPED_REPORT_DRIVER", ""),
        &[],
        0,
    );
    assert_eq!(result.stdout, b"FROZEN_REFRESH_OK selectors=0\n");
    assert!(result.stderr.is_empty());
    let one = [select(root, "D5/Selected")];
    selected_cases(root, &one);
    symlink(root.join("temp files"), root.join("temp alias")).unwrap();
    write(&state(root, &one[0]), "original");
    // A preparer that rejects the new worker command must stop alignment,
    // even when the supervisor has left a report in the batch.
    route_batches(root, &one, true, Some((0, "report", 2)), "plain");
    route_batches(root, &one, true, Some((0, "report", 64)), "plain");
    route_batches(root, &one, true, None, "plain");
    for code in [19, 0] {
        supervised(root, &one[0], true, code);
    }
    write(&state(root, &one[0]), "original");
    explicit_lake(root, &one, None, None, Some(0));
    explicit_lake(root, &one, None, None, None);
    let slot = root.join("Meta/lean-report-slot/mise.toml");
    write(&slot, "configured");
    for code in [19, 0] {
        supervised(root, &one[0], false, code);
    }
    for route in ["slot", "empty facts", "facts", "driver"] {
        route_batches(root, &one, false, None, route);
    }
    invalid_overrides(root, &one[0]);
    explicit_lake(root, &one, Some(""), Some(""), None);
    explicit_lake(
        root,
        &one,
        Some("missing manifest.json"),
        Some("Lake Tool/bin/lake"),
        None,
    );
    fs::remove_file(slot).unwrap();
    write(&state(root, &one[0]), "original");
    for failure in ["empty", "blank", "bad pin"] {
        let result = invoke(root, command(root).env("FAIL", failure), &["pin"], 1);
        assert!(result.stdout.is_empty());
        assert_eq!(result.stderr, b"missing frozen annotation writer version\n");
    }
    let bad = invoke(root, command(root).env("FAIL", "non-UTF8"), &["pin"], 1);
    assert!(bad.stdout.is_empty() && !bad.stderr.is_empty());
    for step in STEPS {
        for code in [19, -15] {
            batches(root, &one, false, Some((0, step, code)));
        }
        batches(root, &one, true, Some((0, step, 19)));
    }
    batches(root, &one, false, None);
    batches(root, &one, true, None);
    fs::remove_file(state(root, &one[0])).unwrap();
    let names: Vec<_> = VALID_SEGMENTS
        .split_whitespace()
        .map(|s| select(root, &format!("D5/{s}")))
        .collect();
    batches(root, &names, false, None);
    for source in names {
        fs::remove_file(state(root, &source)).unwrap();
    }

    let mut paths: Vec<_> = (0..32)
        .rev()
        .map(|i| select(root, &format!("D5/A{i:02}")))
        .collect();
    run_batches(root, &paths, false, None, true);
    batches(root, &paths, false, None);
    for source in &paths {
        write(&state(root, source), "original");
    }
    paths.push(select(root, "D5/A32"));
    // A late invalid selector must stop the entire request before the pin.
    let late = select(root, "D5/ZMissing");
    fs::remove_file(root.join(&late)).unwrap();
    invalid(root, &format!("missing source {late}"));
    invoke(
        root,
        command(root).env(RUNTIME, root.join("B54 runtime")),
        &[],
        1,
    );
    fs::remove_file(state(root, &late)).unwrap();
    run_batches(root, &paths, true, Some((1, "prepare", 19)), true);
    run_batches(root, &paths, true, None, true);
    write(&root.join("Meta/lean-report-slot/mise.toml"), "configured");
    for source in &paths {
        write(&state(root, source), "original");
    }
    explicit_lake(root, &paths, Some("missing manifest.json"), None, Some(1));
    explicit_lake(root, &paths, Some("missing manifest.json"), None, None);
    for source in &paths {
        write(&state(root, source), "original");
    }
    for code in [19, -15, 2] {
        route_batches(root, &paths, true, Some((1, "report", code)), "slot");
    }
    route_batches(root, &paths, true, None, "slot");
    for source in &paths {
        write(&state(root, source), "original");
    }
    batches(root, &paths, true, Some((0, "align", -15)));
    batches(root, &paths, true, Some((1, "align", 19)));
    // The same checkout now contains 32 applied records and one untouched record.
    batches(root, &paths, true, None);
    println!(
        "refresh: {} subprocess cases passed",
        INVOCATIONS.load(Ordering::Relaxed)
    );
}
