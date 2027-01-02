//! Exercise the driver and its private reader, replacing each external command in turn.
#![cfg(not(verus_keep_ghost))]

use rustix::process::{getpid, kill_process, Signal};
use std::env;
use std::fs;
use std::io::{Read, Write};
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::Path;
use std::process::{self, Command};
use std::time::Instant;

const LEDGER: &str = "trureturing-lean-deposit";
const MODULE: &str = "D5/Example.lean";

fn ledger(args: &[String]) {
    assert_eq!(args, ["membership", MODULE]);
    assert!(env::var_os("GIT_LITERAL_PATHSPECS").is_none());
    assert_eq!(env::var("GIT_INDEX_FILE").unwrap(), "selected index");
    assert_eq!(
        env::current_dir().unwrap(),
        Path::new(&env::var_os("ROOT").unwrap())
    );
    assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
    fs::File::create_new("called").unwrap();
    match env::var("MODE").unwrap().as_str() {
        "present" | "via link" => (),
        "absent" | "redirected reader" | "redirected libexec" => process::exit(1),
        "noisy present" => print!("progress"),
        "noisy absent" => {
            eprint!("invalid state");
            process::exit(1);
        }
        "both" => {
            std::io::stdout().write_all(b"out\xff").unwrap();
            eprint!("err");
            process::exit(2);
        }
        "unexpected" => process::exit(17),
        "signal" => kill_process(getpid(), Signal::TERM).unwrap(),
        mode => panic!("unexpected ledger call for {mode}"),
    }
}

const STATE: &str = "Golden/Frozen/state/D5/Example.lean.json";

fn git(args: &[String]) {
    assert_eq!(env::var("GIT_INDEX_FILE").unwrap(), "selected index");
    assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
    let mode = env::var("MODE").unwrap();
    if args == ["rev-parse", "--show-prefix"] {
        if mode == "outside repository" {
            process::exit(1);
        }
        println!();
        return;
    }
    assert!(env::var_os("GIT_LITERAL_PATHSPECS").is_none());
    if args
        == [
            "--no-optional-locks",
            "check-ignore",
            "--quiet",
            "--",
            STATE,
        ]
    {
        for key in [
            "GIT_GLOB_PATHSPECS",
            "GIT_NOGLOB_PATHSPECS",
            "GIT_ICASE_PATHSPECS",
        ] {
            assert!(env::var_os(key).is_none());
        }
        fs::File::create_new("ignore checked").unwrap();
        process::exit(match mode.as_str() {
            "ignore warning" => {
                eprintln!("unreadable nested ignore rule");
                0
            }
            "ignore noise" => {
                println!("unexpected match");
                0
            }
            "ignored" => 0,
            "incomplete" | "unlisted" => 1,
            "ignore failed" => 128,
            _ => panic!("unexpected ignore check for {mode}"),
        });
    }
    let literal = format!(":(literal){STATE}");
    assert_eq!(
        &args[..4],
        ["--no-optional-locks", "ls-files", "-z", "--full-name"]
    );
    assert_eq!(&args[args.len() - 2..], ["--", &literal]);
    match &args[4..args.len() - 2] {
        flags if flags == ["--stage"] => match mode.as_str() {
            "tracked" | "failed others" | "failed with row" | "skip" | "index check failed"
            | "wrong entry" | "tracked warning" => print!("100644 object 0\t{STATE}\0"),
            "unmerged" => print!("100644 object 2\t{STATE}\0"),
            "failed index" => process::exit(1),
            _ => (),
        },
        flags if flags == ["-t"] => {
            fs::File::create_new("index checked").unwrap();
            match mode.as_str() {
                "tracked" => print!("H {STATE}\0"),
                "skip" => print!("S {STATE}\0"),
                "failed with row" => {
                    print!("H {STATE}\0");
                    process::exit(1);
                }
                "wrong entry" => print!("H {STATE}.other\0"),
                "index check failed" => process::exit(1),
                _ => panic!("unexpected deletion check for {mode}"),
            }
        }
        flags if flags == ["--others", "--exclude-standard"] => match mode.as_str() {
            "incomplete" | "tracked warning" => eprintln!("cannot enumerate the state directory"),
            "untracked" => print!("{STATE}\0"),
            "failed others" => process::exit(1),
            _ => (),
        },
        _ => panic!("unexpected Git call {args:?}"),
    }
}

fn installed_pair(root: &Path, bin: &Path, driver: &Path, reader: &Path) {
    symlink(env::current_exe().unwrap(), bin.join("git")).unwrap();
    let state = root.join(STATE);
    fs::create_dir_all(state.parent().unwrap()).unwrap();
    let record = format!(
        "{{\"statement_id\":\"sha256:{}\",\"declarations\":[]}}\n",
        "a".repeat(64)
    );
    fs::write(&state, &record).unwrap();
    let check = |entry: &Path, args: &[&str], mode: &str, code: i32| {
        let result = Command::new(entry)
            .args(args)
            .current_dir(root)
            .env_clear()
            .env("PATH", bin)
            .env("GIT_INDEX_FILE", "selected index")
            .env("GIT_LITERAL_PATHSPECS", "1")
            .env("GIT_GLOB_PATHSPECS", "1")
            .env("GIT_NOGLOB_PATHSPECS", "0")
            .env("GIT_ICASE_PATHSPECS", "1")
            .env("MODE", mode)
            .output()
            .unwrap();
        assert_eq!(
            result.status.code(),
            Some(code),
            "{args:?} {mode}: {result:?}"
        );
        for (name, expected) in [
            (
                "ignore checked",
                matches!(
                    mode,
                    "ignored"
                        | "incomplete"
                        | "unlisted"
                        | "ignore failed"
                        | "ignore warning"
                        | "ignore noise"
                ),
            ),
            (
                "index checked",
                !state.try_exists().unwrap()
                    && matches!(
                        mode,
                        "tracked"
                            | "skip"
                            | "index check failed"
                            | "failed with row"
                            | "wrong entry"
                    ),
            ),
        ] {
            let marker = root.join(name);
            assert_eq!(marker.try_exists().unwrap(), expected, "{mode}: {name}");
            if expected {
                fs::remove_file(marker).unwrap();
            }
        }
        assert!(result.stdout.is_empty(), "{args:?} {mode}: {result:?}");
        assert_eq!(
            result.stderr.is_empty(),
            code != 2,
            "{args:?} {mode}: {result:?}"
        );
    };
    for args in [
        &["project-frozen"][..],
        &["check-materials"],
        &["ledger-align"],
        &["membership"],
        &["membership", MODULE, "extra"],
        &["membership", "../D5/Example.lean"],
    ] {
        check(reader, args, "tracked", 2);
    }
    let args = ["membership", MODULE];
    check(reader, &args, "tracked", 0);
    for (mode, code) in [
        ("outside repository", 2),
        ("ignored", 1),
        ("incomplete", 2),
        ("unlisted", 2),
        ("ignore failed", 2),
        ("ignore warning", 2),
        ("ignore noise", 2),
        ("tracked warning", 0),
        ("skip", 0),
        ("tracked", 0),
        ("untracked", 0),
        ("unmerged", 2),
        ("failed index", 2),
        ("failed others", 2),
    ] {
        check(driver, &args, mode, code);
    }
    assert_eq!(fs::read_to_string(&state).unwrap(), record);
    for invalid in ["D5/notcanonical.lean", "D5/../Example.lean"] {
        check(driver, &["membership", invalid], "tracked", 2);
    }
    for invalid in [record.trim_end(), "{}\n"] {
        fs::write(&state, invalid).unwrap();
        check(driver, &args, "tracked", 2);
    }
    fs::remove_file(&state).unwrap();
    check(driver, &args, "absent", 1);
    check(driver, &args, "tracked", 1);
    for mode in [
        "skip",
        "index check failed",
        "failed with row",
        "wrong entry",
    ] {
        check(driver, &args, mode, 2);
    }
    fs::write(&state, &record).unwrap();
    check(driver, &args, "tracked", 0);
    fs::remove_file(&state).unwrap();
    let target = root.join("target");
    symlink(&target, &state).unwrap();
    check(driver, &args, "untracked", 2);
    fs::write(&target, &record).unwrap();
    check(driver, &args, "tracked", 2);
    assert_eq!(fs::read_to_string(&target).unwrap(), record);
    fs::remove_file(&state).unwrap();
    fs::write(&state, &record).unwrap();
    check(driver, &args, "tracked", 0);
    let withdrawn = root.join("withdrawn");
    fs::rename(reader, &withdrawn).unwrap();
    check(driver, &args, "tracked", 2);
    fs::rename(withdrawn, reader).unwrap();
    check(driver, &args, "tracked", 0);
    assert_eq!(fs::read_to_string(&state).unwrap(), record);
}

fn main() {
    let args: Vec<_> = env::args().collect();
    if Path::new(&args[0]).ends_with("git") {
        return git(&args[1..]);
    }
    if Path::new(&args[0]).ends_with(LEDGER) {
        return ledger(&args[1..]);
    }
    let temp = tempfile::Builder::new()
        .prefix("membership host ")
        .tempdir()
        .unwrap();
    let root = temp.path().canonicalize().unwrap();
    let install = root.join("install");
    let bin = root.join("bin");
    let libexec = install.join("libexec");
    fs::create_dir_all(&libexec).unwrap();
    fs::create_dir(&bin).unwrap();
    let reader = libexec.join(LEDGER);
    let driver = install.join("trureturing-frozen-refresh");
    let binary = env::var_os("FROZEN_REFRESH_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-frozen-refresh").into());
    fs::copy(binary, &driver).unwrap();
    symlink(&driver, bin.join("frozen")).unwrap();
    // This decoy must never satisfy a missing sibling.
    symlink(env::current_exe().unwrap(), bin.join(LEDGER)).unwrap();
    let check = |mode: &str, code: i32, diagnostics: &[u8], called: bool| {
        let entry = if mode == "via link" {
            bin.join("frozen")
        } else {
            driver.clone()
        };
        let result = Command::new(entry)
            .args(["membership", MODULE])
            .current_dir(&root)
            .env_clear()
            .env("GIT_LITERAL_PATHSPECS", "1")
            .env("GIT_INDEX_FILE", "selected index")
            .env("ROOT", &root)
            .env("PATH", &bin)
            .env("MODE", mode)
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(code), "{mode}: {result:?}");
        assert!(result.stdout.is_empty(), "{mode}: {result:?}");
        if diagnostics.is_empty() && code == 2 {
            assert!(
                result.stderr.starts_with(b"LEDGER_FROZEN_INVALID "),
                "{mode}: {result:?}"
            );
        } else {
            assert_eq!(result.stderr, diagnostics, "{mode}");
        }
        let marker = root.join("called");
        assert_eq!(marker.try_exists().unwrap(), called, "{mode}");
        if called {
            fs::remove_file(marker).unwrap();
        }
    };
    fs::copy(env::current_exe().unwrap(), &reader).unwrap();
    let start = Instant::now();
    check("present", 0, b"", true);
    check("absent", 1, b"", true);
    println!(
        "membership present and absent elapsed={:?}",
        start.elapsed()
    );
    check("via link", 0, b"", true);
    check("noisy present", 2, b"progress", true);
    check("noisy absent", 2, b"invalid state", true);
    check("both", 2, b"out\xfferr", true);
    check("unexpected", 2, b"", true);
    check("signal", 2, b"", true);
    fs::remove_file(&reader).unwrap();
    check("missing", 2, b"", false);
    fs::write(&reader, b"invalid").unwrap();
    fs::set_permissions(&reader, fs::Permissions::from_mode(0o644)).unwrap();
    check("not executable", 2, b"", false);
    fs::remove_file(&reader).unwrap();
    // A silent 1 from another installation would allow edits to a frozen module.
    symlink(env::current_exe().unwrap(), &reader).unwrap();
    check("redirected reader", 2, b"", false);
    fs::remove_file(&reader).unwrap();
    fs::copy(env::current_exe().unwrap(), &reader).unwrap();
    let other = root.join("other libexec");
    fs::rename(&libexec, &other).unwrap();
    symlink(&other, &libexec).unwrap();
    check("redirected libexec", 2, b"", false);
    fs::remove_file(&libexec).unwrap();
    fs::rename(&other, &libexec).unwrap();
    check("present", 0, b"", true);
    check("absent", 1, b"", true);
    let installed = env::var_os("FROZEN_MEMBERSHIP_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-frozen-membership").into());
    fs::copy(installed, &reader).unwrap();
    installed_pair(&root, &bin, &driver, &reader);
    println!("membership command cases passed");
}
