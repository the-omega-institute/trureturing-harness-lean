#![cfg(not(verus_keep_ghost))]

//! Run the installed launcher and its own fetch adapter with private command doubles.
#[path = "checkout.rs"]
mod checkout;
#[allow(dead_code)]
#[path = "../../src/operation_budget.rs"]
mod operation_budget;

use rustix::process::{Pid, Signal, getpgrp, getpid, getppid, kill_process, test_kill_process};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env,
    fs::{self, File},
    io::{self, Write},
    os::unix::{ffi::OsStrExt, fs::symlink, process::CommandExt},
    path::{Path, PathBuf},
    process::{self, Command},
    thread,
    time::{Duration, Instant},
};

const FETCH: &str = "trureturing-lean-cache-fetch";
const PUBLISH: &str = "trureturing-compiler-publication";
const ADMIT: &str = "trureturing-compiler-cache";
const REPORT: &str = "trureturing-report-admission";
const TIMEOUT: &str = "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS";
const SEED: &str = "STRATALINT_ACTIONS_CACHE_SEEDED";
const READER: &str = "--compatibility-reader";
const HEAD: &str = "0123456789abcdef0123456789abcdef01234567";
const TAG: &str = "lean-modules-0123456789abcdef0123456789abcdef01234567";
const OTHER: &str = "lean-modules-aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const INVALID: &str = "lean-modules-zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz";
const MODULE: &str = "D5.Test";
const ONE: &[&str] = &["--indexed", "--tag", TAG, "--target", MODULE];
const PROFILE: &str = "Meta/checkpoint-workspace/mise.toml";
const SHARD: &str = "adapter checkout tag ref release index plan compiler shard";
const MISSING: &str = "companion report release is missing";
const NO_INSPECTOR: &str = "the independent Inspector is required for paired reports";

fn root() -> PathBuf {
    env::current_dir().unwrap()
}

fn lock_file() -> PathBuf {
    let root = root();
    let digest = Sha256::digest(root.join(".lake").as_os_str().as_bytes());
    root.join(".cache/stratalint-lean-cache-guards")
        .join(format!("{digest:x}.lock"))
}

fn event(name: &str) {
    let mut log = File::options().append(true).open("events").unwrap();
    writeln!(log, "{} {name}", process::id()).unwrap();
}

fn git(args: &[&str]) {
    let ["-C", repo, "rev-parse", query @ ..] = args else {
        panic!("{args:?}")
    };
    assert_eq!(Path::new(repo), root());
    match query {
        ["--show-toplevel"] if env::var_os("NESTED").is_some() => println!("{repo}/.."),
        ["--show-toplevel"] => println!("{repo}"),
        ["--path-format=absolute", "--git-common-dir"] => println!("{repo}/.git"),
        ["--absolute-git-dir"] if env::var_os("LINKED").is_some() => {
            println!("{repo}/.git/worktrees/other")
        }
        ["--absolute-git-dir"] => println!("{repo}/.git"),
        ["--verify", "HEAD"] => {
            println!("{HEAD}");
            if env::var_os("GIT_FAIL").is_some() {
                eprint!("cannot verify HEAD");
                process::exit(23);
            }
        }
        _ => panic!("{query:?}"),
    }
}

// Only the candidate's installed adapter may enter the interpreter. Keep its PID
// across exec so a cancellation during a download reaches the lock owner.
fn adapter(args: &[&str]) {
    // The driver starts the installed fetch as the leader of a fresh process group.
    assert_eq!(getpid(), getpgrp(), "launcher did not exec the adapter");
    assert!(
        env::var_os("LOCK_OWNER").is_none(),
        "recursive adapter entry"
    );
    let repo = root();
    let bin = repo.join("bin");
    assert_eq!(Path::new(args[0]), bin.join("fetch.py"));
    assert_eq!(Path::new(args[1]), repo);
    assert_eq!(args[2..4], [TAG, MODULE]);
    let raw = env::var(TIMEOUT).unwrap_or_default();
    let seconds = if raw.is_empty() {
        1800
    } else {
        raw.parse::<u32>().unwrap()
    };
    assert_eq!(args[4..6], [seconds.to_string(), raw.len().to_string()]);
    assert_eq!(Path::new(args[6]), bin.join(FETCH));
    assert_eq!(json!(&args[7..]).to_string(), env::var("ORIGINAL").unwrap());
    event("adapter");
    panic!(
        "{}",
        Command::new(env::var_os("INTERPRETER").unwrap())
            .env("LOCK_OWNER", process::id().to_string())
            .args(["-B", "-s", "-S"])
            .args(args)
            .exec()
    );
}

fn payload() -> String {
    json!({"version": TAG}).to_string()
}

fn asset(id: u8) -> Value {
    let data = payload();
    let digest = format!("sha256:{:x}", Sha256::digest(data.as_bytes()));
    json!({"id":id, "state":"uploaded", "size":data.len(), "digest":digest})
}

fn publication(args: &[&str]) {
    assert_eq!(
        Path::new(&env::args_os().next().unwrap()),
        root().join("bin").join(PUBLISH)
    );
    if let ["fetch-local-compiler", selection @ ..] = args {
        assert!(Path::new(PROFILE).is_file() && !Path::new("Meta/tools-release.json").exists());
        if lock_file().exists() {
            File::open(lock_file()).unwrap().try_lock().unwrap();
        }
        event("local");
        let miss = env::var_os("LOCAL_MISS").is_some();
        let status = if miss {
            "miss"
        } else if selection == ["", "keep"] {
            "skipped"
        } else {
            "scoped"
        };
        println!(
            "LEAN_CACHE_FETCH {}",
            json!({"status":status, "selection":selection})
        );
        process::exit(i32::from(miss));
    }
    let input: Value = serde_json::from_reader(io::stdin()).unwrap();
    let response = match args {
        ["checkout", repo, TAG, MODULE, admission] => {
            assert_eq!(Path::new(repo), root());
            assert_eq!(Path::new(admission), root().join("bin").join(ADMIT));
            assert!(matches!(input["system"].as_str(), Some("Linux" | "Darwin")));
            assert!(!input["machine"].as_str().unwrap().is_empty());
            json!({"environment":[], "source":HEAD, "input":{"source":"D5/Test.lean", "compiler_input":"key"}})
        }
        ["release"] => {
            assert_eq!(
                input,
                json!({"version":TAG,"source":HEAD,"kind":"compiler","release":{},"reference":{}})
            );
            json!({"index.json":asset(1), "compiler-plan-v2.json":asset(2)})
        }
        ["compiler", index, plan] => {
            assert_eq!(input["module"], MODULE);
            assert_eq!(input["version"], TAG);
            assert_eq!(input["checkout"]["source"], HEAD);
            for path in [index, plan] {
                assert_eq!(fs::read_to_string(path).unwrap(), payload());
            }
            let shard = asset(3);
            json!({"asset":shard,"bytes":shard["size"],"sha256":&shard["digest"].as_str().unwrap()[7..],"plan":{}})
        }
        _ => panic!("{args:?}"),
    };
    event(args[0]);
    println!("{response}");
}

fn gh(args: &[&str]) {
    let (route, opts) = args.split_last().unwrap();
    let route = route
        .strip_prefix("repos/the-omega-institute/trureturing/")
        .unwrap();
    let step = match route {
        s if s == format!("releases/tags/{TAG}") => "tag",
        s if s == format!("git/ref/tags/{TAG}") => "ref",
        s if s == format!("releases/tags/{TAG}-report") => "report",
        s if s == format!("git/ref/tags/{TAG}-report") => "report-ref",
        "releases/assets/1" => "index",
        "releases/assets/2" => "plan",
        "releases/assets/3" => "shard",
        "releases/assets/4" => "report-index",
        "releases/assets/5" => "report-shard",
        _ => panic!("{args:?}"),
    };
    let asset = route.starts_with("releases/assets/");
    match step {
        "report" => assert_eq!(opts, ["api", "--include"]),
        _ if asset => assert_eq!(opts, ["api", "-H", "Accept: application/octet-stream"]),
        _ => assert_eq!(opts, ["api"]),
    }
    let delay = env::var("DELAY").unwrap_or_default();
    let split = delay == "split" && matches!(step, "tag" | "report");
    if split || delay == step {
        assert!(matches!(
            File::open(lock_file()).unwrap().try_lock(),
            Err(fs::TryLockError::WouldBlock)
        ));
        if asset {
            print!("{{");
            io::stdout().flush().unwrap();
        }
        event(step);
        if env::var_os("CANCEL").is_some() {
            let owner = Pid::from_raw(env::var("LOCK_OWNER").unwrap().parse().unwrap()).unwrap();
            // The parent must still be the candidate adapter that launched us.
            assert_eq!(getppid(), Some(owner));
            kill_process(owner, Signal::TERM).unwrap();
        }
        thread::sleep(Duration::from_millis(if split { 1250 } else { 8000 }));
        if step != "tag" || !split {
            event("download-finished-after-deadline");
        }
    } else {
        event(step);
    }
    if step == "report" {
        if env::var_os("PAIRED").is_none() {
            println!(
                "HTTP/2 404 Not Found\n\n{}",
                json!({"message":"Not Found","status":"404"})
            );
            process::exit(1);
        }
        println!("HTTP/2 200 OK\n\n{{}}");
    } else if asset {
        print!("{}", payload());
    } else {
        println!("{{}}");
    }
}

fn unpack_request() -> Value {
    json!({"sha256": &asset(5)["digest"].as_str().unwrap()[7..], "bytes":payload().len(),
           "manifest_path":"shard-members.json","manifest_max_bytes":128 * 1024 * 1024})
}

fn report() {
    fn frame() -> Value {
        let mut line = String::new();
        io::stdin().read_line(&mut line).unwrap();
        serde_json::from_str(&line).unwrap()
    }
    fn send(value: Value) {
        println!("{value}");
        io::stdout().flush().unwrap();
    }
    let input = frame();
    assert_eq!(input["module"], MODULE);
    assert_eq!(input["compiler"]["version"], TAG);
    event("admit");
    let lookup = &input["release_lookup"];
    let reason = if env::var_os("PAIRED").is_some() {
        assert_eq!(lookup["http_status"], 200);
        assert_eq!(lookup["exit_code"], 0);
        send(json!({"tag":format!("{TAG}-report")}));
        assert_eq!(frame(), json!({}));
        send(json!({"index_asset":4}));
        assert_eq!(frame(), Value::Null);
        send(json!({"archive_asset":5,"unpack":unpack_request()}));
        assert_eq!(frame(), json!({"members":4,"inspector_available":false}));
        NO_INSPECTOR
    } else {
        assert_eq!(lookup["http_status"], 404);
        assert_eq!(lookup["exit_code"], 1);
        let body: Value = serde_json::from_str(lookup["body"].as_str().unwrap()).unwrap();
        assert_eq!(body, json!({"message":"Not Found","status":"404"}));
        MISSING
    };
    if env::var_os("UNREGISTER").is_some() {
        fs::remove_file(PROFILE).unwrap();
    }
    send(json!({"error":reason,"unsupported":true}));
    process::exit(2);
}

fn chrono(args: &[&str]) {
    let ["unpack-files", "--archive", archive, "--output", stage] = args else {
        panic!("{args:?}")
    };
    assert_eq!(
        Path::new(archive),
        Path::new(stage).with_file_name("report.tar.gz")
    );
    assert_eq!(fs::read_to_string(archive).unwrap(), payload());
    assert_eq!(
        serde_json::from_reader::<_, Value>(io::stdin()).unwrap(),
        unpack_request()
    );
    event("unpack");
    println!("{}", json!({"members":4}));
}

fn interpreter() -> PathBuf {
    env::split_paths(&env::var_os("PATH").unwrap())
        .map(|dir| dir.join("python3"))
        .find(|path| path.is_absolute() && path.is_file())
        .expect("python3 for the installed fetch adapter")
}

fn run(args: &[&str], settings: &[(&str, &str)], code: i32, events: &str) -> (Value, Duration) {
    let mut command = Command::new(root().join("bin").join(FETCH));
    let rest = if let Some(rest) = args.strip_prefix(&[READER]) {
        command.arg(READER);
        rest
    } else {
        args
    };
    command.arg("--repository").arg(root()).args(rest);
    let original: Vec<_> = command.get_args().map(|a| a.to_str().unwrap()).collect();
    let original = json!(original).to_string();
    fs::write("events", "").unwrap();
    command
        .env_clear()
        .env("HOME", root())
        .env("TMPDIR", root())
        .env("PATH", root().join("bin"))
        .env("ORIGINAL", original)
        .env("INTERPRETER", interpreter())
        .envs(settings.iter().copied());
    let now = Instant::now();
    let result =
        operation_budget::output_until(&mut command, now + Duration::from_secs(12)).unwrap();
    let elapsed = now.elapsed();
    let log = fs::read_to_string("events").unwrap();
    let mut steps = Vec::new();
    for line in log.lines() {
        let (pid, name) = line.split_once(' ').unwrap();
        let pid = Pid::from_raw(pid.parse().unwrap()).unwrap();
        assert_eq!(
            test_kill_process(pid),
            Err(rustix::io::Errno::SRCH),
            "unreaped {line}"
        );
        steps.push(name);
    }
    let trace = steps.join(" ");
    assert_eq!(
        result.status.code(),
        Some(code),
        "{args:?} {settings:?} {trace} {result:?}"
    );
    assert_eq!(trace, events, "{args:?} {settings:?} {result:?}");
    let receipt = result
        .stdout
        .strip_prefix(b"LEAN_CACHE_FETCH ")
        .expect("missing fetch receipt");
    let record: Value = serde_json::from_slice(receipt).unwrap();
    let reason = if events.ends_with("unpack local") {
        NO_INSPECTOR
    } else if events.ends_with("admit") || events.ends_with("admit local") {
        MISSING
    } else {
        ""
    };
    assert_eq!(
        String::from_utf8_lossy(&result.stderr).trim_end(),
        reason,
        "{result:?}"
    );
    if events.starts_with("adapter checkout") {
        File::open(lock_file()).unwrap().try_lock().unwrap();
    }
    assert_eq!(fs::read(".lake/build/current.olean").unwrap(), b"current");
    assert_eq!(
        fs::read_dir(".lake/build").unwrap().count(),
        1,
        "leaked staged product"
    );
    (record, elapsed)
}

fn check(
    args: &[&str],
    settings: &[(&str, &str)],
    code: i32,
    expected: Value,
    events: &str,
) -> Duration {
    let (receipt, elapsed) = run(args, settings, code, events);
    assert_eq!(receipt, expected, "{args:?} {settings:?}");
    elapsed
}

fn local(selection: &[&str]) -> Value {
    json!({"status":"scoped","selection":selection})
}

fn miss(reason: &str) -> Value {
    json!({"status":"miss","reason":reason})
}

fn routes() {
    let indexed = &["--indexed", "--mode", "production", "--tag", ""][..];
    let reentry = &[&[READER][..], ONE].concat();
    let unregistered = miss("expected a registered local checkout");
    check(indexed, &[], 1, unregistered.clone(), "");
    fs::create_dir_all("Meta/checkpoint-workspace").unwrap();
    fs::write(PROFILE, "").unwrap();
    fs::write("Meta/tools-release.json", "{}").unwrap();
    check(reentry, &[], 1, unregistered, "");
    fs::remove_file("Meta/tools-release.json").unwrap();

    let reject = miss("expected an indexed production fetch");
    for args in [
        &["--indexed", "--target", MODULE, "--tag", INVALID][..],
        &["--mode", "production", "--tag", TAG],
        &["--indexed", "--source-ref", "dev"],
        &["--indexed", "--source-commit", HEAD],
        &["--indexed", "--approved-tag", "seed"],
        &["--indexed", "--approved-producer", HEAD],
        &["--indexed", "--local-assets", "assets"],
        &["--indexed", "--mode", "candidate", "--tag", TAG],
        &[READER, "--indexed", "--approved-tag", "seed"],
    ] {
        check(args, &[("LEAN_CACHE_INDEXED", "0")], 1, reject.clone(), "");
    }
    for (setting, expected) in [
        (("STRATALINT_CACHE_REPO", "other/repo"), reject),
        (("GIT_FAIL", "1"), miss("cannot verify HEAD")),
        (("NESTED", "1"), miss("expected repository root")),
    ] {
        check(ONE, &[setting], 1, expected, "");
    }
    let ci = json!({"status":"skipped","reason":"CI does not consume Release seeds"});
    let linked = json!({"status":"refused","reason":"linked worktree: release archive disabled"});
    let seeded = json!({"status":"skipped","reason":"Actions supplied an applicable seed"});
    let actions = ("GITHUB_ACTIONS", "true");
    let worktree = ("LINKED", "1");
    check(ONE, &[actions, worktree], 0, ci.clone(), "");
    check(ONE, &[worktree, (SEED, "1")], 1, linked.clone(), "");
    let invalid_budget = miss(&format!("{TIMEOUT} must be 1..21600"));
    for args in [indexed, ONE] {
        check(args, &[actions], 0, ci.clone(), "");
        check(args, &[worktree], 1, linked.clone(), "");
        for flag in ["1", "TrUe"] {
            check(args, &[(SEED, flag)], 0, seeded.clone(), "");
        }
        for raw in ["", "0", "21601", "+1", "１"] {
            check(args, &[(TIMEOUT, raw)], 1, invalid_budget.clone(), "");
        }
    }
    let existing = json!({"status":"skipped","selection":["", "keep"]});
    check(indexed, &[], 0, existing, "local");
    let latest = &["--indexed", "--target", MODULE];
    let bundle = &[
        ("LEAN_COMPILER_CACHE", "bundle"),
        ("LEAN_CACHE_INDEXED", "0"),
    ];
    check(latest, bundle, 0, local(&["", "keep", MODULE]), "local");
    let other = &["--indexed", "--target", MODULE, "--tag", OTHER];
    check(other, &[], 0, local(&[OTHER, "keep", MODULE]), "local");
    check(reentry, &[], 0, local(&[TAG, "keep", MODULE]), "local");
    let many = [ONE, &["--target", "D5.Another", "--refresh-stale"]].concat();
    let selection = [TAG, "refresh", MODULE, "D5.Another"];
    check(
        &many,
        &[("LOCAL_MISS", "1")],
        1,
        json!({"status":"miss","selection":selection}),
        "local",
    );
    check(&many, &[(TIMEOUT, "00001")], 0, local(&selection), "local");
    assert!(!lock_file().exists());
}

fn addressed() {
    let normal = &format!("{SHARD} report admit local");
    let selected = local(&[TAG, "keep", MODULE]);
    for (digits, limit, valid) in [
        (4301, None, false),
        (641, Some("640"), false),
        (4300, None, true),
        (640, Some("640"), true),
        (4301, Some("0"), true),
    ] {
        let raw = format!("{:0>digits$}", "21600");
        let mut settings = vec![(TIMEOUT, raw.as_str())];
        if let Some(limit) = limit {
            settings.push(("PYTHONINTMAXSTRDIGITS", limit));
        }
        if valid {
            check(ONE, &settings, 0, selected.clone(), normal);
        } else {
            check(
                ONE,
                &settings,
                1,
                miss(&format!("{TIMEOUT} must be 1..21600")),
                "adapter",
            );
            assert!(!lock_file().exists());
        }
    }
    let lock = File::open(lock_file()).unwrap();
    lock.try_lock().unwrap();
    let (busy, _) = run(ONE, &[], 1, "adapter");
    assert_eq!(busy["status"], "miss");
    assert!(
        busy["reason"]
            .as_str()
            .unwrap()
            .starts_with(&format!("[Errno {}]", libc::EWOULDBLOCK))
    );
    drop(lock);

    // The failed addressed lookup releases the lock before re-entering the
    // current local reader. Removing the registration must suppress that read.
    let refused = miss("expected a registered local checkout");
    let attempt = normal.strip_suffix(" local").unwrap();
    check(ONE, &[("UNREGISTER", "1")], 1, refused.clone(), attempt);
    check(ONE, &[], 1, refused, attempt);
    fs::write(PROFILE, "").unwrap();

    let deadline = miss("Release operation deadline exhausted");
    let report = format!("{SHARD} report");
    let paired = format!("{report} admit report-ref report-index report-shard");
    // Each split wait fits separately, but the second must exhaust the same deadline.
    for (delay, seconds, events) in [
        ("tag", "00001", "adapter checkout tag"),
        ("index", "1", "adapter checkout tag ref release index"),
        ("shard", "00001", SHARD),
        ("split", "2", report.as_str()),
        (
            "report-index",
            "2",
            paired.strip_suffix(" report-shard").unwrap(),
        ),
        ("report-shard", "2", paired.as_str()),
    ] {
        let elapsed = check(
            ONE,
            &[(TIMEOUT, seconds), ("DELAY", delay), ("PAIRED", "1")],
            1,
            deadline.clone(),
            events,
        );
        let limit = Duration::from_secs(seconds.parse().unwrap());
        assert!(
            elapsed >= limit && elapsed < limit + Duration::from_secs(3),
            "{delay} {elapsed:?}"
        );
        eprintln!("fetch timeout at {delay} after {elapsed:?}");
    }
    let elapsed = check(
        ONE,
        &[(TIMEOUT, "21600"), ("DELAY", "shard"), ("CANCEL", "1")],
        143,
        json!({"status":"interrupted","exit_code":143,"reason":"SIGTERM"}),
        SHARD,
    );
    assert!(elapsed < Duration::from_secs(5));
    eprintln!("fetch cancelled after {elapsed:?}");
    let refresh = [ONE, &["--mode", "production", "--refresh-stale"]].concat();
    check(
        &refresh,
        &[("PAIRED", "1")],
        0,
        local(&[TAG, "refresh", MODULE]),
        &format!("{paired} unpack local"),
    );
    check(ONE, &[], 0, selected, normal);
}

fn exercise(package: &Path) {
    assert!(package.is_absolute());
    let source = package.join("bin");
    let temp = checkout::Fixture::new("fetch");
    let old = root();
    fs::create_dir_all(temp.0.join(".lake/build")).unwrap();
    temp.file(".lake/build/current.olean", "current");
    env::set_current_dir(&temp.0).unwrap();
    fs::create_dir(".git").unwrap();
    fs::create_dir("bin").unwrap();
    let bin = root().join("bin");
    fs::copy(source.join(FETCH), bin.join(FETCH)).unwrap();
    let mut package = Command::new(bin.join(FETCH));
    package
        .env_clear()
        .env("PATH", &bin)
        .arg("--package-scripts")
        .arg(&bin);
    let result =
        operation_budget::output_until(&mut package, Instant::now() + Duration::from_secs(12))
            .unwrap();
    assert!(result.status.success(), "{result:?}");
    for name in [
        "fetch.py",
        "exact.py",
        "restore.py",
        "report.py",
        "ModuleArtifactHashes.lean",
    ] {
        assert_eq!(
            fs::read(source.join(name)).unwrap(),
            fs::read(bin.join(name)).unwrap(),
            "{name}"
        );
    }
    for name in [
        "approved_seed.py",
        "approved_seed_inputs.py",
        "lean-cache-publish.sh",
    ] {
        assert!(!source.join(name).exists() && !bin.join(name).exists());
    }
    // exact.py resolves this path before looking for the publication sibling.
    fs::copy(env::current_exe().unwrap(), bin.join(ADMIT)).unwrap();
    for name in ["git", "gh", "python3", "chrono-cache", PUBLISH, REPORT] {
        symlink(ADMIT, bin.join(name)).unwrap();
    }
    routes();
    addressed();
    env::set_current_dir(old).unwrap();
}

fn main() {
    let argv: Vec<_> = env::args().collect();
    let args: Vec<_> = argv[1..].iter().map(String::as_str).collect();
    let name = Path::new(&argv[0]).file_name().unwrap().to_str().unwrap();
    match name {
        "git" => git(&args),
        "gh" => gh(&args),
        "python3" => adapter(&args),
        PUBLISH => publication(&args),
        REPORT if args.is_empty() => report(),
        "chrono-cache" => chrono(&args),
        _ if name.starts_with("fetch_commands-") => match args.as_slice() {
            [] => (),
            ["--package", package] => exercise(Path::new(package)),
            _ => panic!("expected --package ABS_PACKAGE_ROOT"),
        },
        _ => panic!("unexpected command {name}"),
    }
}
