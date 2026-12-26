#![cfg(not(verus_keep_ghost))]
//! This binary stands in for publication, the prebuilt supervisor and wrong PATH entries.
use rustix::io::{fcntl_setfd, FdFlags};
use rustix::process::{getpid, kill_process, Signal};
use serde_json::{json, Value};
use std::env;
use std::fs::{self, File};
use std::io::{self, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::symlink;
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::time::Instant;

const RUNTIME: &str = "TRURETURING_FROZEN_RUNTIME";
const SELECTOR: &str = "STRATALINT_LEAN_SCOPE_SELECTOR";
const READER: &str = "trureturing-compiler-publication";
const ROOTS: &str = "D5.B\u{1c}D5.A\t D5.B";
const UTILITY: &str = r#"{"claimGid": "文\uD83D\uDE00", "claimModule": "D5.A", "claimSelector": "x", "claimSourcePath": "D5/A.lean", "claimSourceSha256": "a", "modulePath": "D5/A.lean", "resultGid": "B", "resultModule": "D5.B", "resultSelector": "y"}"#;
const INPUTS: &str = r#"[{"inputModules": ["D5.A"], "modulePath": "D5/A.lean"}, {"inputModules": [], "modulePath": "D5/B.lean"}]"#;

fn workspace(case: &str) -> String {
    let utility: Value = serde_json::from_str(UTILITY).unwrap();
    let mut data = json!({"modules":["D5.A","D5.B"],"utilities":{"D5/A.lean":utility},"scope_inputs":{"D5/B.lean":[],"D5/A.lean":["D5.A"]}});
    match case {
        "empty" => {
            data["utilities"] = json!({});
            data["scope_inputs"] = json!({});
        }
        "missing root" => data["modules"] = json!(["D5.A"]),
        "order" => data["modules"] = json!(["D5.B", "D5.A"]),
        "duplicate" => return format!("{{\"modules\":[],{}", &data.to_string()[1..]),
        "unknown" => data["extra"] = json!(true),
        "array" => data["utilities"] = json!([]),
        "path" => data["utilities"]["D5/A.lean"]["modulePath"] = json!("wrong"),
        "fields" => data["utilities"]["D5/A.lean"]["claimGid"] = json!(""),
        "inputs" => data["scope_inputs"]["D5/A.lean"] = json!(["Bad Name"]),
        "repeated" => data["scope_inputs"]["D5/A.lean"] = json!(["D5.A", "D5.A"]),
        _ => (),
    }
    data.to_string()
}
fn response(case: &str) -> String {
    let rows = ["A", "B"].map(
        |m| json!({"module":format!("D5.{m}"),"source_path":format!("D5/{m}.lean"),"imports":[]}),
    );
    let mut value = json!({"roots":["D5.A","D5.B"],"modules":rows,"dependencies":rows});
    match case {
        "wrong roots" => value["roots"] = json!(["D5.A"]),
        "wrong module" => value["modules"][0]["module"] = json!("D5.C"),
        "missing row" => value["dependencies"].as_array_mut().unwrap().truncate(1),
        "unknown source" => value["dependencies"][0]["source_path"] = json!("D5/Z.lean"),
        "duplicate field" => return format!("{{\"roots\":[],{}", &value.to_string()[1..]),
        "bad output" => return "[".into(),
        _ => (),
    }
    serde_json::to_string_pretty(&value).unwrap() + "\n"
}
fn request(case: &str) -> String {
    let (inputs, utilities) = if case == "empty" {
        ("[]".into(), "[]".into())
    } else {
        (INPUTS.to_string(), format!("[{UTILITY}]"))
    };
    format!("{{\"modules\": [\"D5.A\", \"D5.B\", \"D5.Unused\"], \"roots\": [\"D5.A\", \"D5.B\"], \"utilities\": {utilities}, \"utility_inputs\": {inputs}}}\n")
}
fn child(stage: &str, case: &str, args: &[String]) {
    let root = PathBuf::from(env::var_os("ROOT").unwrap());
    writeln!(
        File::options().append(true).open("calls").unwrap(),
        "{stage}"
    )
    .unwrap();
    assert_eq!(env::current_dir().unwrap(), root);
    assert_eq!(env::var("FULL_BUILD").unwrap(), "0");
    assert_eq!(env::var("GIT_COMMON_DIR").unwrap(), "inherited git");
    for name in [
        "STRATALINT_INSPECTOR_SCOPE_FILE",
        "STRATALINT_INSPECTOR_UTILITY_INPUT",
        "STRATALINT_LEAN_PRODUCER_DLL",
    ] {
        assert!(env::var_os(name).is_none(), "{name}");
    }
    let guard = File::open(format!("/dev/fd/{}", env::var("GUARD").unwrap())).unwrap();
    let mut bytes = [0; 9];
    guard.read_exact_at(&mut bytes, 0).unwrap();
    assert_eq!(&bytes, b"inherited");
    let args = if stage == "reader" {
        assert_eq!(
            Path::new(&args[0]),
            root.join("fixed Inspector/bin").join(READER)
        );
        assert_eq!(
            &args[1..],
            ["report-utility-workspace", "--targets", "D5.A D5.B"]
        );
        &args[1..]
    } else {
        assert_eq!(Path::new(&args[0]), root.join("B54 runtime"));
        assert_eq!(args.len(), 13);
        assert_eq!(
            &args[1..11],
            [
                "--host-root",
                root.to_str().unwrap(),
                "prebuilt",
                "--",
                root.join("real lake").to_str().unwrap(),
                "-d",
                root.join("tools/lean-inspector-reg").to_str().unwrap(),
                "script",
                "run",
                "leanInspector/reportScope"
            ]
        );
        let req = Path::new(&args[11]);
        assert!(req.is_absolute() && req.ends_with("scope-request.json"));
        assert_eq!(fs::read_to_string(req).unwrap(), request(case));
        assert_eq!(
            Path::new(&args[12]),
            req.with_file_name("selected-modules.json")
        );
        &args[1..]
    };
    if case.starts_with(stage) {
        if case.ends_with("large") {
            io::stderr().write_all(&vec![b'e'; 262144]).unwrap();
            io::stdout().write_all(&vec![b'o'; 262144]).unwrap();
            process::exit(37);
        }
        io::stderr().write_all(b"err\xff\r").unwrap();
        io::stdout().write_all(b"out\r\n").unwrap();
        if case.ends_with("term") {
            kill_process(getpid(), Signal::TERM).unwrap();
        }
        process::exit(if case.ends_with("126") { 126 } else { 19 });
    }
    eprintln!("{stage} log");
    if stage == "reader" {
        println!("{}", workspace(case));
        return;
    }
    let output = Path::new(&args[11]);
    match case {
        "absent" => (),
        "directory" => fs::create_dir(output).unwrap(),
        "race" => {
            fs::create_dir(root.join("private inputs")).unwrap();
            fs::write(output, response(case)).unwrap();
        }
        "conflict" => {
            fs::write(output, response(case)).unwrap();
            fs::write(output.with_file_name("utility-input.json"), "wrong").unwrap();
        }
        "link" => {
            let target = root.join("valid-scope.json");
            fs::write(&target, response(case)).unwrap();
            symlink(target, output).unwrap();
        }
        "fifo" => {
            let fifo = std::ffi::CString::new(args[11].as_bytes()).unwrap();
            // SAFETY: fifo owns the NUL-terminated path for this call.
            assert_eq!(unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) }, 0);
        }
        "clobber" => {
            fs::write(&args[10], b"{}").unwrap();
            fs::write(output, response(case)).unwrap();
        }
        _ => fs::write(output, response(case)).unwrap(),
    }
    println!("scope out");
}

fn main() {
    let args: Vec<_> = env::args().collect();
    if let Ok(case) = env::var("DISCOVERY_CASE") {
        let stage = match Path::new(&args[0]).file_name().unwrap().to_str().unwrap() {
            READER => "reader",
            "B54 runtime" => "scope",
            other => panic!("unexpected command {other}"),
        };
        return child(stage, &case, &args);
    }
    let exe = env::var_os("REPORT_PREPARE_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-report-prepare").into());
    let binary = fs::canonicalize(exe).unwrap();
    let tmp = tempfile::Builder::new()
        .prefix("report discovery ")
        .tempdir()
        .unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let dir = root.join("private inputs");
    let bin = root.join("fixed Inspector/bin");
    let selector = bin.join("trureturing-scoped-report");
    let loader = "tools/scripts/report/lean-report-selection.py";
    let manifest = "lean-report-inputs.json";
    for path in [
        "D5",
        "tools/scripts/report",
        "tools/lean-inspector-reg",
        "fixed Inspector/bin",
        "bad",
    ] {
        fs::create_dir_all(root.join(path)).unwrap();
    }
    for path in [
        "D5/A.lean",
        "D5/B.lean",
        "D5/Unused.lean",
        "lean-toolchain",
        loader,
    ] {
        File::create(root.join(path)).unwrap();
    }
    let paths = |items: &[&str]| json!({"include":items.iter().map(|p|json!({"pattern":p,"optional":false})).collect::<Vec<_>>(),"exclude":[]});
    let files = paths(&[manifest, loader]);
    let registration = json!({"schema_version":1,"report_modules":paths(&["D5/**/*.lean"]),"inspector_sources":paths(&[]),"config_inputs":paths(&[]),"producer_scopes":{"lean-report":files,"scribe-content":paths(&[])}});
    fs::write(root.join(manifest), registration.to_string()).unwrap();
    for tool in [
        root.join("real lake"),
        root.join("B54 runtime"),
        bin.join(READER),
        selector.clone(),
        root.join("bad").join(READER),
    ] {
        fs::copy(env::current_exe().unwrap(), tool).unwrap();
    }
    fs::write(root.join("guard"), "inherited").unwrap();
    let guard = File::open(root.join("guard")).unwrap();
    fcntl_setfd(&guard, FdFlags::empty()).unwrap();
    let mut count = 0;
    let mut run = |case: &str, calls: &str, code: i32| {
        let roots = match case {
            "unregistered" => "D5.Z",
            "invalid" => "D5..A",
            _ => ROOTS,
        };
        let mut cmd = Command::new(&binary);
        cmd.current_dir(&root)
            .env_clear()
            .env("PATH", root.join("bad"))
            .env("ROOT", &root)
            .env("GUARD", guard.as_raw_fd().to_string())
            .env("DISCOVERY_CASE", case)
            .env("GIT_COMMON_DIR", "inherited git")
            .env("STRATALINT_INSPECTOR_SCOPE_FILE", "stale")
            .env("STRATALINT_INSPECTOR_UTILITY_INPUT", "stale")
            .env("STRATALINT_LEAN_PRODUCER_DLL", "stale")
            .env("TRURETURING_COMPILER_PUBLICATION", "wrong reader")
            .env(SELECTOR, &selector)
            .env(RUNTIME, root.join("B54 runtime"))
            .env("LAKE_BIN", root.join("real lake"))
            .args(["discover-report-scope", roots])
            .arg(if case == "relative destination" {
                Path::new("private inputs")
            } else {
                &dir
            });
        if case == "occupied" {
            fs::write(&dir, b"keep").unwrap();
        }
        if case == "dangling" {
            symlink(root.join("absent"), &dir).unwrap();
        }
        if case == "relative" {
            cmd.env(RUNTIME, "B54 runtime");
        }
        if case == "missing selector" {
            cmd.env_remove(SELECTOR);
        }
        if case == "missing Lake" {
            cmd.env_remove("LAKE_BIN");
        }
        fs::write(root.join("calls"), "").unwrap();
        let start = Instant::now();
        let out = cmd.output().unwrap();
        count += 1;
        assert_eq!(
            out.status.code(),
            Some(code),
            "{case} {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(out.stdout.is_empty());
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls,
            "{case}"
        );
        let err = String::from_utf8(out.stderr).unwrap();
        if code == 0 {
            println!("{case} {} us", start.elapsed().as_micros());
            assert_eq!(
                fs::read_to_string(dir.join("selected-modules.json")).unwrap(),
                response(case)
            );
            assert_eq!(
                fs::read_to_string(dir.join("utility-input.json")).unwrap(),
                if case == "empty" {
                    "[]\n".into()
                } else {
                    format!("[{UTILITY}]\n")
                }
            );
            for phase in ["utility-workspace", "scope"] {
                assert!(err.contains(&format!("phase={phase} status=completed exit=0")));
                assert_eq!(
                    fs::read_to_string(dir.join(format!("logs/{phase}.exit.log"))).unwrap(),
                    "0\n"
                );
            }
            assert!(!err.contains("reader log"));
            assert_eq!(
                fs::read(dir.join("logs/utility-workspace.stderr.log")).unwrap(),
                b"reader log\n"
            );
            assert_eq!(
                fs::read(dir.join("logs/scope.stderr.log")).unwrap(),
                b"scope log\n"
            );
            assert_eq!(
                fs::read_to_string(dir.join("logs/utility-workspace.stdout.log")).unwrap(),
                workspace(case) + "\n"
            );
            assert_eq!(
                fs::read(dir.join("logs/scope.stdout.log")).unwrap(),
                b"scope out\n"
            );
            fs::remove_dir_all(&dir).unwrap();
        } else {
            match case {
                "occupied" => {
                    assert_eq!(fs::read(&dir).unwrap(), b"keep");
                    fs::remove_file(&dir).unwrap();
                }
                "dangling" => {
                    assert_eq!(dir.read_link().unwrap(), root.join("absent"));
                    fs::remove_file(&dir).unwrap();
                }
                "race" => fs::remove_dir(&dir).unwrap(),
                _ => assert!(!dir.exists(), "{case}"),
            }
            if code == 2 {
                assert!(err.contains("lean-report-scoped:"), "{case} {err}");
            }
            if code == 19 || code == 1 {
                assert!(err.contains("out\nerr\u{fffd}\n"), "{err}");
            }
            if case.ends_with("term") {
                assert!(err.contains("command failed with exit -15"), "{err}");
            }
            if case.ends_with("126") {
                assert!(err.contains("command failed with exit 126"), "{err}");
            }
            if code == 37 {
                assert!(err.contains(&format!("{}{}", "o".repeat(262144), "e".repeat(262144))));
            }
        }
        assert!(!fs::read_dir(&root)
            .unwrap()
            .flatten()
            .any(|p| p.file_name().to_string_lossy().starts_with(".discovery-")));
    };
    let first = "reader\n";
    let both = "reader\nscope\n";
    run("cold", both, 0);
    run("empty", both, 0);
    for case in [
        "unregistered",
        "relative destination",
        "occupied",
        "dangling",
        "invalid",
        "relative",
        "missing selector",
        "missing Lake",
    ] {
        run(case, "", 2);
    }
    for case in [
        "missing root",
        "order",
        "duplicate",
        "unknown",
        "array",
        "path",
        "fields",
        "inputs",
        "repeated",
    ] {
        run(case, first, 2);
    }
    for case in [
        "wrong roots",
        "wrong module",
        "missing row",
        "unknown source",
        "bad output",
        "duplicate field",
        "directory",
        "race",
        "conflict",
        "absent",
        "link",
        "fifo",
        "clobber",
    ] {
        run(case, both, 2);
    }
    for (stage, calls) in [("reader", first), ("scope", both)] {
        for (suffix, code) in [("19", 19), ("126", 1), ("term", 1), ("large", 37)] {
            run(&format!("{stage} {suffix}"), calls, code);
        }
    }
    let reader = bin.join(READER);
    let saved = bin.join("withdrawn");
    fs::rename(&reader, &saved).unwrap();
    run("missing publication", "", 2);
    symlink(root.join("bad").join(READER), &reader).unwrap();
    run("redirected publication", "", 2);
    fs::remove_file(&reader).unwrap();
    fs::rename(&saved, &reader).unwrap();
    run("restored", both, 0);
    println!("discovery: {count} cases passed");
}
