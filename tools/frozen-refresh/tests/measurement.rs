//! Exercise the real driver with a single Rust double for the mise calls.
#![cfg(not(verus_keep_ghost))]

use rustix::process::{getpid, kill_process, Signal};
use std::env;
use std::fs;
use std::io::{Read, Write};
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::{self, Command};
use std::time::Instant;

const REQUEST: &str = "module names.json";
const RESPONSE: &str = "results/measured response.json";
const READER: &str = "trureturing-compiled-judge-runtime";
const VERSION: &str = "0.1.0-alpha.66.pr.839.from.526";

fn record(call: &[u8]) {
    fs::OpenOptions::new()
        .append(true)
        .open("calls")
        .unwrap()
        .write_all(call)
        .unwrap();
}

fn mise(args: &[String]) {
    let root = env::current_dir().unwrap();
    assert_eq!(root, Path::new(&env::var_os("ROOT").unwrap()));
    assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
    let profile = root.join("Meta/frozen-membership");
    let mode = env::var("CASE").unwrap();
    if args[0] == "--quiet" && args[1] == "config" {
        assert_eq!(
            args,
            [
                "--quiet",
                "config",
                "get",
                "--file",
                profile.join("mise.toml").to_str().unwrap(),
                r#"tools."http:trureturing-compiled-judge-runtime".version"#,
            ]
        );
        record(b"pin");
        eprintln!("private config diagnostic");
        if mode == "empty" {
            println!("   ");
        } else if mode == "moving" {
            println!("latest");
        } else {
            println!(" {VERSION} ");
        }
        if mode == "unavailable" {
            process::exit(9);
        }
        return;
    }
    let spec = format!("http:{READER}@{VERSION}");
    let package = root.join("installed reader").join(VERSION);
    assert_eq!(env::var("MISE_ACTIVATE_AGGRESSIVE").unwrap(), "1");
    if args[0] == "--quiet" {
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
                &spec,
            ]
        );
        record(b",where");
        let found = match mode.as_str() {
            "wrong version" => package.with_file_name("other"),
            "redirected" => root.join("alternate").join(VERSION),
            _ => package,
        };
        println!("{}", found.display());
        return;
    }
    assert_eq!(args.len(), 11);
    assert_eq!(
        &args[..10],
        [
            "-C",
            profile.to_str().unwrap(),
            "exec",
            &spec,
            "--",
            package.join(READER).to_str().unwrap(),
            "--host-root",
            root.to_str().unwrap(),
            "read-frozen-dependencies",
            root.join(REQUEST).to_str().unwrap(),
        ]
    );
    let stage = Path::new(&args[10]);
    assert_eq!(
        stage.parent().unwrap().parent().unwrap(),
        root.join("results")
    );
    assert!(!stage.try_exists().unwrap());
    assert_eq!(
        fs::read_to_string(REQUEST).unwrap(),
        env::var("INPUT").unwrap()
    );
    record(b",reader");
    if mode != "absent" {
        fs::write(stage, env::var("RAW").unwrap()).unwrap();
    }
    writeln!(std::io::stdout(), "reader progress").unwrap();
    eprintln!("reader diagnostic");
    match mode.as_str() {
        "failed" => process::exit(37),
        "signalled" => kill_process(getpid(), Signal::TERM).unwrap(),
        _ => (),
    }
}

fn check(root: &Path, input: &str, raw: &str, mode: &str, code: i32, expected: &str) {
    let request = root.join(REQUEST);
    if mode == "no request" {
        fs::remove_file(&request).unwrap();
    } else {
        fs::write(&request, input).unwrap();
    }
    let destination = root.join(RESPONSE);
    let prior = if mode == "rename" {
        fs::remove_file(&destination).unwrap();
        fs::create_dir(&destination).unwrap();
        destination.join("prior")
    } else {
        destination.clone()
    };
    fs::write(&prior, "prior").unwrap();
    fs::write(root.join("calls"), "").unwrap();
    let driver = env::var_os("FROZEN_REFRESH_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-frozen-refresh").into());
    let result = Command::new(driver)
        .args(["measure-dependencies", "input link", RESPONSE])
        .current_dir(root)
        .env_clear()
        .env("PATH", root.join("bin"))
        .env("ROOT", root)
        .env("CASE", mode)
        .env("INPUT", input)
        .env("RAW", raw)
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(code), "{mode} {result:?}");
    let calls = fs::read_to_string(root.join("calls")).unwrap();
    let err = String::from_utf8(result.stderr).unwrap();
    if mode == "no request" {
        assert!(calls.is_empty() && result.stdout.is_empty() && !err.is_empty());
    } else if matches!(mode, "empty" | "unavailable") {
        assert_eq!(calls, "pin");
        assert!(result.stdout.is_empty());
        assert_eq!(err, "missing frozen measurement reader version\n");
    } else if matches!(mode, "moving" | "wrong version" | "redirected") {
        assert_eq!(calls, if mode == "moving" { "pin" } else { "pin,where" });
        assert!(result.stdout.is_empty());
        let reason = match mode {
            "moving" => "expected a compatible fixed frozen",
            "wrong version" => "unexpected frozen",
            _ => "missing or redirected frozen executable",
        };
        assert!(err.starts_with(reason) && err.contains(READER), "{err}");
    } else {
        assert_eq!(calls, "pin,where,reader");
        assert_eq!(result.stdout, b"reader progress\n");
        if mode == "unpaired" {
            assert_eq!(err, "reader diagnostic\ncurrent portable source requires a paired measurement response\n");
        } else if mode == "non-object" {
            assert!(
                err.starts_with("reader diagnostic\ninvalid type: boolean `true`, expected a map"),
                "{err}"
            );
        } else if mode == "duplicate" {
            assert!(
                err.starts_with("reader diagnostic\n") && err.contains("duplicate JSON field"),
                "{err}"
            );
        } else if code == 1 {
            assert!(
                err.starts_with("reader diagnostic\n") && err.lines().count() > 1,
                "{err}"
            );
        } else {
            assert_eq!(err, "reader diagnostic\n");
        }
    }
    assert_eq!(fs::read_dir(root.join("results")).unwrap().count(), 1);
    assert_eq!(fs::read_to_string(&prior).unwrap(), expected, "{mode}");
    if mode == "rename" {
        fs::remove_file(prior).unwrap();
        fs::remove_dir(destination).unwrap();
    }
    if mode == "no request" {
        assert!(!request.try_exists().unwrap());
    } else {
        assert_eq!(fs::read_to_string(request).unwrap(), input);
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    if Path::new(&args[0]).ends_with("mise") {
        return mise(&args[1..]);
    }
    let temp = tempfile::Builder::new()
        .prefix("measurement host ")
        .tempdir()
        .unwrap();
    let root = temp.path().canonicalize().unwrap();
    for dir in ["bin", "results", "Meta/frozen-membership"] {
        fs::create_dir_all(root.join(dir)).unwrap();
    }
    symlink(env::current_exe().unwrap(), root.join("bin/mise")).unwrap();
    symlink(REQUEST, root.join("input link")).unwrap();
    let package = root.join("installed reader").join(VERSION);
    let other = root.join("alternate").join(VERSION);
    fs::create_dir_all(&package).unwrap();
    fs::create_dir_all(&other).unwrap();
    fs::create_dir(package.with_file_name("other")).unwrap();
    fs::copy(env::current_exe().unwrap(), package.join(READER)).unwrap();
    symlink(package.join(READER), other.join(READER)).unwrap();
    let input = r#"["D5.A"]"#;
    // The official Inspector alone has no eligibility result. Losing the
    // paired producer must not silently turn all of its rows into false.
    let official = r#"[{"module":"D5.A","declarations":[]}]"#;
    check(&root, input, official, "unpaired", 1, "prior");
    check(
        &root,
        input,
        r#"[{"module":"D5.A","declarations":["Δ🙂"],"strictEligible":false}]"#,
        "paired",
        0,
        "[{\"module\":\"D5.A\",\"declarations\":[\"\\u0394\\ud83d\\ude42\"],\"strictEligible\":false}]\n",
    );
    for (mode, raw, code) in [
        ("no request", "", 1),
        ("empty", "[]", 1),
        ("unavailable", "[]", 1),
        ("failed", "[]", 37),
        ("signalled", "[]", 143),
        ("absent", "", 1),
        ("truncated", "[{", 1),
        ("invalid shape", "[{},1]", 1),
        ("rename", "[]", 1),
    ] {
        check(&root, input, raw, mode, code, "prior");
    }
    // Module identity and completeness are checked by the ledger after this call.
    check(&root, input, "[]", "empty batch", 0, "[]\n");
    for mode in ["moving", "wrong version", "redirected"] {
        check(
            &root,
            input,
            r#"[{"module":"D5.A","strictEligible":false}]"#,
            mode,
            1,
            "prior",
        );
    }
    let restored = "[{\"module\":\"D5.A\",\"strictEligible\":true,\"declarations\":[]}]\n";
    check(&root, input, restored, "restored", 0, restored);
    let batch = r#"["D5.A","D5.B","D5.C"]"#;
    let valid = [
        r#"{"module":"D5.A","strictEligible":false,"declarations":[]}"#,
        r#"{"module":"D5.B","strictEligible":true,"declarations":[]}"#,
        r#"{"module":"D5.C","strictEligible":false,"declarations":[]}"#,
    ];
    for value in [
        None,
        Some("null"),
        Some(r#""true""#),
        Some("0"),
        Some("[]"),
        Some("{}"),
    ] {
        for i in 0..valid.len() {
            let mut rows = valid;
            let mut row: serde_json::Value = serde_json::from_str(valid[i]).unwrap();
            if let Some(raw) = value {
                row["strictEligible"] = serde_json::from_str(raw).unwrap();
            } else {
                row.as_object_mut().unwrap().remove("strictEligible");
            }
            let invalid = row.to_string();
            rows[i] = &invalid;
            let reply = format!("[{}]", rows.join(","));
            check(&root, batch, &reply, "unpaired", 1, "prior");
        }
    }
    // The ledger must see the original meaning of each object. A normal
    // JSON map would discard the first value before the ledger reads it.
    for fields in [
        r#""strictEligible":true,"strictEligible":false"#,
        r#""strictEligible":false,"strictEligible":true"#,
        r#""strictEligible":null,"strict\u0045ligible":false"#,
        r#""strictEligible":true,"strictEligible":true"#,
        r#""strictEligible":true,"module":"D5.C""#,
        r#""strictEligible":true,"mod\u0075le":"D5.B""#,
        r#""strictEligible":true,"declarations":[{"kind":"def","k\u0069nd":"theorem"}]"#,
    ] {
        let reply = format!(
            r#"[{},{},{{"module":"D5.C",{fields}}}]"#,
            valid[0], valid[1]
        );
        check(&root, batch, &reply, "duplicate", 1, "prior");
    }
    check(&root, input, "[true]", "non-object", 1, "prior");
    for malformed in ["\u{feff}[]", "[] []", "{}"] {
        check(&root, input, malformed, "malformed", 1, "prior");
    }
    let distinct = concat!(
        r#"[{"module":"D5.A","strictEligible":true,"declarations":["#,
        r#"{"nameKey":"A","value":-1},{"nameKey":"B","value":2.5}]}]"#,
        "\n"
    );
    check(&root, input, distinct, "retry", 0, distinct);
    let reply = format!("[{}]\n", valid.join(","));
    check(&root, batch, &reply, "paired", 0, &reply);
    for count in [1, 16] {
        let names: Vec<_> = (0..count).map(|n| format!("D5.Mod{n}")).collect();
        let rows: Vec<_> = names
            .iter()
            .map(|name| {
                serde_json::json!({
                    "module": name, "strictEligible": false, "declarations": [], "mathlibOnly": [name]
                })
            })
            .collect();
        let input = serde_json::to_string(&names).unwrap();
        let reply = serde_json::to_string(&rows).unwrap() + "\n";
        let start = Instant::now();
        check(&root, &input, &reply, "batch", 0, &reply);
        println!("measurement modules={count} elapsed={:?}", start.elapsed());
    }
    println!("measurement command cases passed");
}
