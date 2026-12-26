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

fn shim(tool: &str, args: &[String]) {
    let root = env::current_dir().unwrap();
    assert_eq!(root, Path::new(&env::var_os("HOST").unwrap()));
    assert_eq!(io::stdin().read(&mut [0]).unwrap(), 0);
    let profile = root.join(PROFILE);
    let failure = env::var("FAIL").unwrap();
    let calls = fs::read_to_string("calls").unwrap();
    if tool == "mise" && args.first().is_some_and(|arg| arg == "--quiet") {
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

    let step = match tool {
        "python3" => "prepare",
        "bash" => "report",
        "mise" => "align",
        _ => {
            trace(tool);
            panic!("unexpected tool {tool}");
        }
    };
    trace(step);
    let index = calls.lines().count().checked_sub(1).expect("missing pin");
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
    if step != "align" {
        assert_eq!(
            env::var_os(PRODUCER).unwrap(),
            env::var_os("EXPECTED_DLL").unwrap()
        );
    }
    match step {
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
        "report" => {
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
        process::exit(19);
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
        assert!(!Path::new(&path).parent().unwrap().exists(), "{path}");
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
    let mut sources = paths.to_vec();
    sources.sort();
    let mut cmd = command(root);
    cmd.env("SOURCES", sources.join("\n"));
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
                    cmd.env("FAIL", format!("{at}:{stage}"));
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
        "selectors={} failure={fail:?} elapsed={:?}",
        sources.len(),
        start.elapsed()
    );
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let tool = Path::new(&args[0]).file_name().unwrap().to_str().unwrap();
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
    for name in ["python3", "bash", "mise", "dotnet"] {
        symlink(env::current_exe().unwrap(), root.join("bin").join(name)).unwrap();
    }
    validation(root);
    write(
        &root.join(PROFILE).join("mise.toml"),
        &format!("[tools]\n\"http:trureturing-lean-deposit\" = {{ version = \"{VERSION}\" }}\n"),
    );
    let one = [select(root, "D5/Selected")];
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
    paths.push(select(root, "D5/A32"));
    // A late invalid selector must stop the entire request before the pin.
    let late = select(root, "D5/ZMissing");
    fs::remove_file(root.join(&late)).unwrap();
    invalid(root, &format!("missing source {late}"));
    fs::remove_file(state(root, &late)).unwrap();
    batches(root, &paths, true, Some((0, "align", -15)));
    batches(root, &paths, true, Some((1, "align", 19)));
    // The same checkout now contains 32 applied records and one untouched record.
    batches(root, &paths, true, None);
    println!(
        "refresh: {} subprocess cases passed",
        INVOCATIONS.load(Ordering::Relaxed)
    );
}
