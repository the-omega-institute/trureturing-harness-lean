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
const PUBLICATION: &str = "TRURETURING_COMPILER_PUBLICATION";
// The synthetic 0.1.0-test.921 package supports both entry points.
// Earlier releases such as #901 can prepare but cannot produce.
const PREPARE: &str = "trureturing-report-prepare";
const REPORTER: &str = "trureturing-lean-report";
const READER: &str = "tools/lean-inspector/bin/trureturing-scoped-report";
const LEDGER: &str = "trureturing-lean-deposit";
const SLOT: &str = "trureturing-lean-slot";
const SLOT_VERSION: &str = "0.1.0-alpha.1.pr.94";
const SLOT_BINDINGS: [&str; 2] = ["slot pin", "slot root"];
const BINDINGS: [&str; 5] = [
    "prepare pin",
    "prepare root",
    "report pin",
    "report root",
    "writer root",
];

fn writer(root: &Path) -> PathBuf {
    root.join("pinned packages")
        .join(LEDGER)
        .join(VERSION)
        .join(LEDGER)
}

fn binding(root: &Path, step: usize, args: &[String], failure: &str) {
    let call = BINDINGS.into_iter().chain(SLOT_BINDINGS).nth(step).unwrap();
    let (profile, tool, version) = match call {
        "prepare pin" | "prepare root" => ("Meta/report-prepare", PREPARE, "0.1.0-test.921"),
        "report pin" | "report root" => {
            ("Meta/frozen-membership", REPORTER, "0.1.0-alpha.19.pr.517")
        }
        "writer root" => (PROFILE, LEDGER, VERSION),
        "slot pin" | "slot root" => ("Meta/lean-report-slot", SLOT, SLOT_VERSION),
        _ => unreachable!(),
    };
    let profile = root.join(profile);
    trace(call);
    if call.ends_with(" pin") {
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
        if failure == "moving version" || (failure == "moving slot" && tool == SLOT) {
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
        let package = root.join("pinned packages").join(tool);
        match (failure, tool) {
            ("wrong release", _) | ("wrong writer", LEDGER) | ("wrong slot", SLOT) => {
                println!("{}", package.join("other").display())
            }
            ("relative install", _) => println!("install"),
            ("two roots", _) => println!("{}\n{}", root.display(), root.display()),
            ("bad encoding", _) => io::stdout().write_all(&[0xff]).unwrap(),
            _ => println!("{}", package.join(version).display()),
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
        .env(
            PUBLICATION,
            root.join("bin/trureturing-compiler-publication"),
        )
        .env("GIT_COMMON_DIR", "shared directory");
}

fn check_inspector(installs: &Path) {
    let selector = installs
        .join(REPORTER)
        .join("0.1.0-alpha.19.pr.517")
        .join(READER);
    assert_eq!(env::var_os(SELECTOR).unwrap(), selector);
    assert_eq!(
        env::var_os(PUBLICATION).unwrap(),
        selector.with_file_name("trureturing-compiler-publication")
    );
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
    check_inspector(&installs);
    assert_eq!(env::var_os(RUNTIME).unwrap(), root.join("B54 runtime"));
    assert_eq!(env::var("GIT_COMMON_DIR").unwrap(), "shared directory");
    assert!(env::var_os(PRODUCER).is_none());
}

fn holder(root: &Path) -> PathBuf {
    root.join("pinned packages")
        .join(SLOT)
        .join(SLOT_VERSION)
        .join(SLOT)
}

fn worker_args(root: &Path, args: &[String], targets: &str) {
    let installs = root.join("pinned packages");
    let prepare = installs.join(PREPARE).join("0.1.0-test.921").join(PREPARE);
    let profile = root.join("Meta/frozen-membership");
    let cwd = root.to_str().unwrap();
    let slot = holder(root);
    let slot_spec = format!("http:{SLOT}@{SLOT_VERSION}");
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
            &slot_spec,
            "--",
            "/usr/bin/env",
            "-C",
            cwd,
            slot.to_str().unwrap(),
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
    check_inspector(&installs);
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
    if env::var("FAIL").unwrap() == "redirect writer" {
        let ledger = writer(root);
        fs::rename(&ledger, ledger.with_extension("saved")).unwrap();
        symlink(root.join("bin").join(LEDGER), ledger).unwrap();
    }
}

fn selected_cases(root: &Path) {
    let packages = root.join("pinned packages");
    let preparer = packages.join(PREPARE).join("0.1.0-test.921").join(PREPARE);
    let inspector = packages.join(REPORTER).join("0.1.0-alpha.19.pr.517");
    let selector = inspector.join(READER);
    let publication = selector.with_file_name("trureturing-compiler-publication");
    let runtime = root.join("B54 runtime");
    let ledger = writer(root);
    // Only the two native Inspector commands are installed. Same-name
    // programs on PATH must never satisfy a missing package member.
    for path in [
        root.join("bin").join(LEDGER),
        packages.join(LEDGER).join("other").join(LEDGER),
        ledger.clone(),
        root.join("bin").join(REPORTER),
        root.join("bin").join(PREPARE),
        root.join("bin/trureturing-scoped-report"),
        root.join("bin/trureturing-compiler-publication"),
        runtime.clone(),
        packages.join(PREPARE).join("other").join(PREPARE),
        preparer.clone(),
        publication.clone(),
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
        diagnostic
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
        ("moving writer", 4),
        ("wrong writer", 5),
    ] {
        reject("FAIL", case, n);
    }
    for (path, n, member) in [
        (&ledger, 5, LEDGER),
        (&preparer, 2, PREPARE),
        (&selector, 4, "bin/trureturing-scoped-report"),
        (&publication, 4, "bin/trureturing-compiler-publication"),
    ] {
        let check = || {
            assert_eq!(
                reject("FAIL", "", n).trim(),
                format!("missing or redirected frozen executable {member}")
            );
        };
        let kept = path.with_extension("saved");
        fs::rename(path, &kept).unwrap();
        check();
        if path == &selector {
            let saved = publication.with_extension("saved");
            fs::rename(&publication, &saved).unwrap();
            check();
            fs::rename(saved, &publication).unwrap();
        }
        symlink(root.join("bin").join(path.file_name().unwrap()), path).unwrap();
        check();
        fs::remove_file(path).unwrap();
        fs::write(path, b"not executable").unwrap();
        check();
        fs::rename(kept, path).unwrap();
    }
}

fn shim(tool: &str, args: &[String]) {
    let root = env::current_dir().unwrap();
    assert_eq!(root, Path::new(&env::var_os("HOST").unwrap()));
    assert_eq!(io::stdin().read(&mut [0]).unwrap(), 0);
    let profile = root.join(PROFILE);
    let failure = env::var("FAIL").unwrap();
    let calls = fs::read_to_string("calls").unwrap();
    if tool == "git" {
        assert!(calls.is_empty());
        assert_eq!(
            args,
            [
                "--no-optional-locks",
                "ls-files",
                "-t",
                "-z",
                "--full-name",
                "--",
                STATE
            ]
        );
        assert_eq!(env::var("GIT_NO_LAZY_FETCH").unwrap(), "1");
        for name in ["LITERAL", "GLOB", "NOGLOB", "ICASE"] {
            assert!(env::var_os(format!("GIT_{name}_PATHSPECS")).is_none());
        }
        let index = env::var_os("GIT_INDEX_FILE").unwrap_or_else(|| "index".into());
        let data = fs::read(index).unwrap();
        trace("index");
        io::stdout().write_all(&data).unwrap();
        if failure == "index" {
            process::exit(17);
        }
        return;
    }
    let calls = calls.strip_prefix("index\n").unwrap_or(&calls);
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
            "moving writer" => println!("latest"),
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

    let step = match tool {
        "mise" if args.iter().any(|s| s == "--targets") => "prepare",
        "mise" if args.iter().any(|s| s == "produce-scoped-report") => "report",
        "mise" => "align",
        _ => {
            trace(tool);
            panic!("unexpected tool {tool}");
        }
    };
    trace(step);
    let index = calls.lines().filter(|line| STEPS.contains(line)).count();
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
    match step {
        "prepare" => {
            prepare_args(&root, args, &targets);
            if failure == "redirect slot" {
                let slot = holder(&root);
                fs::rename(&slot, slot.with_extension("saved")).unwrap();
                symlink(root.join("bin").join(SLOT), slot).unwrap();
            }
        }
        "report" => worker_args(&root, args, &targets),
        "align" => {
            // Only a caller's explicit setting may reach the ledger.
            assert_eq!(env::var_os(PRODUCER), env::var_os("EXPECTED_DLL"));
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
            let ledger = writer(&root);
            let mut expected = vec![
                "-C",
                profile.to_str().unwrap(),
                "exec",
                &spec,
                "--",
                "/usr/bin/env",
                "-C",
                root.to_str().unwrap(),
                ledger.to_str().unwrap(),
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
    if batch == 0 && env::var("REDIRECT_AFTER").as_deref() == Ok(step) {
        let path = PathBuf::from(env::var_os("MEMBER").unwrap());
        fs::rename(&path, path.with_extension("saved")).unwrap();
        symlink(root.join("bin").join(path.file_name().unwrap()), path).unwrap();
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

fn check_index(root: &Path, cmd: &mut Command, valid_empty: bool) {
    let result = invoke(root, cmd, &["index"], i32::from(!valid_empty));
    if valid_empty {
        assert_eq!(result.stdout, b"FROZEN_REFRESH_OK selectors=0\n");
        assert!(result.stderr.is_empty());
    } else {
        assert!(result.stdout.is_empty());
        assert!(result.stderr.starts_with(b"FROZEN_REFRESH_INVALID "));
    }
}

fn index_cases(root: &Path) {
    let index = root.join("index");
    let marker = root.join(".git");
    let record = format!("{STATE}/D5/A32.lean.json");
    let skipped = format!("S {record}\0");
    write(&index, &skipped);
    fs::create_dir(&marker).unwrap();
    check_index(root, &mut command(root), false);
    fs::remove_dir(&marker).unwrap();
    check_index(root, command(root).env("GIT_DIR", "private git"), false);
    check_index(root, command(root).env("GIT_INDEX_FILE", &index), false);
    write(&marker, "gitdir: private git\n");
    let alternate = root.join("alternate index");
    write(&alternate, "");
    check_index(root, command(root).env("GIT_INDEX_FILE", alternate), true);
    for data in [
        format!("H {record}"),
        format!("H {record}\0\0"),
        format!("X {record}\0"),
        "S other/path\0".into(),
        "S Golden/Frozen/state/D5/\0".into(),
    ] {
        write(&index, &data);
        check_index(root, &mut command(root), false);
    }
    write(&index, &format!("H {record}\0"));
    check_index(root, command(root).env("FAIL", "index"), false);
    check_index(root, &mut command(root), true);
    fs::remove_file(marker).unwrap();
}

// Omission beyond the first 32 must block even the first lookup. On
// recovery the other 32 records remain selected despite being untracked.
fn sparse_batch(root: &Path, paths: &[String]) {
    let marker = root.join(".git");
    write(&marker, "gitdir: private git\n");
    write(
        &root.join("index"),
        &format!("H {STATE}/D5/Gone.lean.json\0S {STATE}/D5/A32.lean.json\0"),
    );
    let mut cmd = command(root);
    for name in ["LITERAL", "GLOB", "NOGLOB", "ICASE"] {
        cmd.env(format!("GIT_{name}_PATHSPECS"), "1");
    }
    check_index(root, &mut cmd, false);
    for source in paths {
        assert_eq!(fs::read(state(root, source)).unwrap(), b"original");
    }
    let mut all = paths.to_vec();
    let last = select(root, "D5/A32");
    all.push(last.clone());
    batches(root, &all, false, None);
    fs::remove_file(state(root, &last)).unwrap();
    fs::remove_file(marker).unwrap();
    for source in paths {
        write(&state(root, source), "original");
    }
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

// A successful step can outlive the installation checked at request entry.
fn changed_members(root: &Path, paths: &[String]) {
    let packages = root.join("pinned packages");
    let selector = packages
        .join(REPORTER)
        .join("0.1.0-alpha.19.pr.517")
        .join(READER);
    let mut sources = paths.to_vec();
    sources.sort();
    for member in [
        packages.join(PREPARE).join("0.1.0-test.921").join(PREPARE),
        selector.with_file_name("trureturing-compiler-publication"),
        selector,
    ] {
        for step in ["prepare", "align"] {
            for source in &sources {
                write(&state(root, source), "original");
            }
            let mut cmd = command(root);
            configured(&mut cmd, root);
            cmd.env("CASE", "plain")
                .env("STRATALINT_LEAN_REPORT_LOG_DIR", "retained logs")
                .env("SOURCES", sources.join("\n"))
                .env("REDIRECT_AFTER", step)
                .env("MEMBER", &member);
            let mut calls = vec!["pin"];
            calls.extend(BINDINGS);
            calls.push("prepare");
            if step == "align" {
                calls.extend(["report", "align"]);
            }
            let result = invoke(root, &mut cmd, &calls, 1);
            assert_eq!(result.stdout, b"FROZEN_REFRESH_BATCH selectors=1-32/33\n");
            assert!(String::from_utf8_lossy(&result.stderr)
                .contains(member.file_name().unwrap().to_str().unwrap()));
            for (index, source) in sources.iter().enumerate() {
                let aligned = step == "align" && index < 32;
                assert_eq!(
                    fs::read_to_string(state(root, source)).unwrap(),
                    if aligned { "aligned" } else { "original" }
                );
            }
            fs::remove_file(&member).unwrap();
            fs::rename(member.with_extension("saved"), &member).unwrap();
        }
    }
}

fn batches(root: &Path, paths: &[String], custom: bool, fail: Option<(usize, &str, i32)>) {
    let route = if root.join("Meta/lean-report-slot/mise.toml").is_file() {
        "slot"
    } else {
        "plain"
    };
    route_batches(root, paths, custom, fail, route);
}
fn route_batches(
    root: &Path,
    paths: &[String],
    custom: bool,
    fail: Option<(usize, &str, i32)>,
    route: &str,
) {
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
    }
    // Check both silent and noisy downstream commands, including signal exits.
    let noisy = custom || fail.is_some_and(|(_, _, exit)| exit < 0);
    if noisy {
        cmd.env("NOISY", "1");
    }
    let mut calls = vec!["pin"];
    if root.join(".git").exists() {
        calls.insert(0, "index");
    }
    configured(&mut cmd, root);
    calls.extend(BINDINGS);
    if route != "plain" {
        calls.extend(SLOT_BINDINGS);
    }
    cmd.env("CASE", route)
        .env("STRATALINT_LEAN_REPORT_LOG_DIR", "retained logs")
        .env("TMPDIR", root.join("temp alias"));
    match route {
        "empty facts" => {
            cmd.env("STRATALINT_REPORT_FACT_SELECTION", "")
                .env("LAKE_BIN", "");
        }
        "plain" => {
            cmd.env_remove("LAKE_BIN");
        }
        "slot" => {
            cmd.env("LAKE_BIN", root.join("lake path"));
        }
        _ => panic!("unknown test case"),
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
        "selectors={} failure={fail:?} route={route} elapsed={:?}",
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
    cmd.env("CASE", if delegated { "plain" } else { "slot" })
        .env("SUPERVISE", if delegated { "delegated" } else { "held" })
        .env("STRATALINT_SUPERVISOR_ROOT", &pool)
        .env("STRATALINT_LEAN_REPORT_LOG_DIR", "retained logs")
        .env("SOURCES", source)
        .env("WORKER_EXIT", code.to_string());
    if delegated {
        cmd.env_remove("LAKE_BIN");
    } else {
        cmd.env("LAKE_BIN", root.join("lake path"));
    }
    let mut calls = vec!["pin"];
    calls.extend(BINDINGS);
    if !delegated {
        calls.extend(SLOT_BINDINGS);
    }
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

// A configured slot is a separate installation. Neither a working command
// on PATH nor the supervisor's no-profile route can stand in for its holder.
fn slot_cases(root: &Path, source: &str) {
    let slot = holder(root);
    let saved = slot.with_extension("saved");
    let alternate = root.join("bin").join(SLOT);
    fs::create_dir_all(slot.parent().unwrap()).unwrap();
    fs::copy(env::current_exe().unwrap(), &alternate).unwrap();
    let other = root.join("pinned packages").join(SLOT).join("other");
    fs::create_dir(&other).unwrap();
    fs::copy(&alternate, other.join(SLOT)).unwrap();
    let reject = |failure: &str, lookups: usize, prepared: bool| {
        let mut cmd = command(root);
        configured(&mut cmd, root);
        cmd.env("CASE", "slot")
            .env("FAIL", failure)
            .env("SOURCES", source)
            .env("LAKE_BIN", root.join("lake path"));
        let mut calls = vec!["pin"];
        calls.extend(BINDINGS);
        calls.extend(&SLOT_BINDINGS[..lookups]);
        if prepared {
            calls.push("prepare");
        }
        let result = invoke(root, &mut cmd, &calls, 1);
        let err = String::from_utf8(result.stderr).unwrap();
        assert!(err.contains(SLOT) && !err.contains("panicked"), "{err}");
        assert_eq!(result.stdout.is_empty(), !prepared);
        assert_eq!(fs::read(state(root, source)).unwrap(), b"original");
    };
    reject("", 2, false);
    symlink(&alternate, &slot).unwrap();
    reject("", 2, false);
    fs::remove_file(&slot).unwrap();
    fs::write(&slot, "not executable").unwrap();
    reject("", 2, false);
    fs::copy(&alternate, &slot).unwrap();
    reject("slot pin", 1, false);
    reject("slot root", 2, false);
    reject("moving slot", 1, false);
    reject("wrong slot", 2, false);
    reject("redirect slot", 2, true);
    fs::remove_file(&slot).unwrap();
    fs::rename(saved, slot).unwrap();
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let tool = Path::new(&args[0]).file_name().unwrap().to_str().unwrap();
    if tool == "ps" {
        let parent = rustix::process::getppid()
            .unwrap()
            .as_raw_nonzero()
            .to_string();
        assert_eq!(&args[1..4], ["-o", "lstart=", "-p"]);
        assert_eq!(args.len(), 5);
        assert_eq!(args[4], parent);
        println!("Thu Jan 1 00:00:00 2026");
        return;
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
        PREPARE
            | LEDGER
            | SLOT
            | REPORTER
            | "trureturing-scoped-report"
            | "trureturing-compiler-publication"
            | "B54 runtime"
    ) {
        trace(tool);
        process::exit(71);
    }
    if matches!(tool, "git" | "mise" | "python3" | "bash" | "dotnet") {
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
    for name in ["python3", "bash", "mise", "dotnet", "ps", "git"] {
        symlink(env::current_exe().unwrap(), root.join("bin").join(name)).unwrap();
    }
    validation(root);
    index_cases(root);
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
    let before = fs::read(state(root, &one[0])).unwrap();
    selected_cases(root);
    assert_eq!(fs::read(state(root, &one[0])).unwrap(), before);
    symlink(root.join("temp files"), root.join("temp alias")).unwrap();
    // A missing parent and unsupported requests fail before preparation.
    let result = invoke(root, &mut command(root), &["pin"], 1);
    assert!(result.stdout.is_empty());
    assert!(String::from_utf8_lossy(&result.stderr).contains(RUNTIME));
    for (name, value) in [
        ("STRATALINT_SCOPED_REPORT_DRIVER", "direct"),
        ("STRATALINT_SCOPED_REPORT_DRIVER", "lake"),
        ("STRATALINT_SCOPED_REPORT_DRIVER", ""),
        ("STRATALINT_SCOPED_REPORT_DRIVER", "Lake"),
        ("STRATALINT_REPORT_FACT_SELECTION", "report.json"),
    ] {
        let mut cmd = command(root);
        configured(&mut cmd, root);
        let result = invoke(root, cmd.env(name, value), &["pin"], 1);
        assert!(result.stdout.is_empty());
        assert!(String::from_utf8_lossy(&result.stderr).contains("no report overrides"));
        assert_eq!(fs::read(state(root, &one[0])).unwrap(), before);
    }
    write(&state(root, &one[0]), "original");
    // Report generation succeeded, but the installed writer changed during it.
    let mut cmd = command(root);
    configured(&mut cmd, root);
    cmd.env("CASE", "plain")
        .env("SOURCES", &one[0])
        .env("STRATALINT_LEAN_REPORT_LOG_DIR", "retained logs")
        .env("FAIL", "redirect writer");
    let mut calls = vec!["pin"];
    calls.extend(BINDINGS);
    calls.extend(["prepare", "report"]);
    let rejected = invoke(root, &mut cmd, &calls, 1);
    assert_eq!(
        rejected.stderr,
        format!("missing or redirected frozen executable {LEDGER}\n").as_bytes()
    );
    assert_eq!(fs::read(state(root, &one[0])).unwrap(), before);
    let ledger = writer(root);
    fs::remove_file(&ledger).unwrap();
    fs::rename(ledger.with_extension("saved"), ledger).unwrap();

    // A preparer that rejects the new worker command must stop alignment,
    // even when the supervisor has left a report in the batch.
    route_batches(root, &one, true, Some((0, "report", 2)), "plain");
    route_batches(root, &one, true, Some((0, "report", 64)), "plain");
    route_batches(root, &one, true, None, "plain");
    for code in [19, 0] {
        supervised(root, &one[0], true, code);
    }
    write(&state(root, &one[0]), "original");
    let slot = root.join("Meta/lean-report-slot/mise.toml");
    write(&slot, "configured");
    slot_cases(root, &one[0]);
    for code in [19, 0] {
        supervised(root, &one[0], false, code);
    }
    for route in ["slot", "empty facts"] {
        route_batches(root, &one, false, None, route);
    }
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
    batches(root, &paths, false, None);
    for source in &paths {
        write(&state(root, source), "original");
    }
    sparse_batch(root, &paths);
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
    changed_members(root, &paths);
    batches(root, &paths, true, Some((1, "prepare", 19)));
    batches(root, &paths, true, None);
    write(&root.join("Meta/lean-report-slot/mise.toml"), "configured");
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
