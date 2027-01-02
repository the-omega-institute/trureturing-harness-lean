//! Exercise the installed launcher with only a Rust double available as the ledger.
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

fn main() {
    let args: Vec<_> = env::args().collect();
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
    println!("membership command cases passed");
}
