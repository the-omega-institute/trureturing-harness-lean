//! Run the production preparer with an isolated, strict Inspector double.
#![cfg(not(verus_keep_ghost))]

use rustix::process::{getpid, kill_process, Signal};
use serde_json::{json, Value};
use std::env;
use std::fs;
use std::io::{self, Read, Write};
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::time::Instant;

const MANIFEST: &str = "lean-report-inputs.json";
const LOADER: &str = "tools/scripts/report/lean-report-selection.py";
const SELECTOR: &str = "scope selector";
const ROOT: &str = "D5.A'";
const REQUEST: &str = " D5.A'\u{1f}D5.A' ";
const CONTRACT: &str = "LeanInformationAuditInterface.Contract.Catalog";
const ENROLL: &str = "+LeanInformationAudit.TemplateEnrollment";

fn selector() {
    assert_eq!(
        env::args().skip(1).collect::<Vec<_>>(),
        ["--preparation-targets"]
    );
    assert_eq!(
        env::current_dir().unwrap(),
        PathBuf::from(env::var_os("HOST").unwrap())
    );
    fs::File::create_new("../called").unwrap();
    let mut bytes = Vec::new();
    io::stdin().read_to_end(&mut bytes).unwrap();
    assert_eq!(bytes, fs::read("../request").unwrap());
    match env::var("CASE").unwrap().as_str() {
        "exit" => {
            print!("partial");
            io::stderr().write_all(b"failure\xff").unwrap();
            process::exit(37);
        }
        "signal" => kill_process(getpid(), Signal::TERM).unwrap(),
        _ => io::stdout()
            .write_all(&fs::read("../targets").unwrap())
            .unwrap(),
    }
}

fn paths(names: &[&str]) -> Value {
    json!({"include": names.iter().map(|p| json!({"pattern":p,"optional":false})).collect::<Vec<_>>(), "exclude":[]})
}

fn row(module: &str, path: &str, imports: &[&str]) -> Value {
    json!({"module":module, "source_path":path, "imports":imports})
}

fn main() {
    if Path::new(&env::args_os().next().unwrap()).ends_with(SELECTOR) {
        return selector();
    }
    let temp = tempfile::Builder::new()
        .prefix("scope handoff ")
        .tempdir()
        .unwrap();
    let dir = temp.path().canonicalize().unwrap();
    let host = dir.join("host");
    let inspector = dir.join(SELECTOR);
    let binary = env::var_os("REPORT_PREPARE_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-report-prepare").into());
    symlink(env::current_exe().unwrap(), &inspector).unwrap();
    for p in [
        LOADER,
        "D5/A'.lean",
        "D5/B.lean",
        "lib/Dep.lean",
        "lib/Contract.lean",
        "lib/.lake/Skip.lean",
        "unlisted.lean",
    ] {
        let file = host.join(p);
        fs::create_dir_all(file.parent().unwrap()).unwrap();
        fs::write(file, b"opaque").unwrap();
    }
    let mut manifest = json!({
        "schema_version":1,
        "report_modules":paths(&["D5/**/*.lean"]),
        "dependency_sources":paths(&["lib/**/*.lean"]),
        "inspector_sources":paths(&[]),
        "config_inputs":paths(&[]),
        "producer_scopes":{"lean-report":paths(&[MANIFEST, LOADER]),"scribe-content":paths(&[])}
    });
    manifest["dependency_sources"]["exclude"] = json!(["**/.lake/**"]);
    let declaration = host.join(MANIFEST);
    let registered = manifest.to_string();
    fs::write(&declaration, &registered).unwrap();
    let a = row(ROOT, "D5/A'.lean", &["D5.B", "external name"]);
    let b = row("D5.B", "D5/B.lean", &[]);
    let dep = row("_Utility.M2", "lib/Dep.lean", &[ROOT]);
    let contract = row(CONTRACT, "lib/Contract.lean", &[]);
    let scope = json!({"roots":[ROOT], "modules":[a,b],"dependencies":[a,b,contract,dep]});
    let good = serde_json::to_string_pretty(&scope).unwrap();
    let expected = json!(["+D5.A'", ENROLL, format!("+{CONTRACT}"), "+_Utility.M2"]).to_string();
    let marker = dir.join("called");
    let mut calls = 0;
    let mut check =
        |case: &str, request: &str, input: &str, answer: &str, code: i32, called: bool| {
            calls += 1;
            fs::write(dir.join("request"), input).unwrap();
            fs::write(dir.join("targets"), answer).unwrap();
            let start = Instant::now();
            let mut cmd = Command::new(&binary);
            cmd.current_dir(&host)
                .env_clear()
                .env("PATH", &dir)
                .env("HOST", &host)
                .env("CASE", case)
                .args(["--scope-targets", request])
                .stdin(fs::File::open(dir.join("request")).unwrap());
            if case != "unset" {
                cmd.env(
                    "STRATALINT_LEAN_SCOPE_SELECTOR",
                    if case == "relative" {
                        Path::new(SELECTOR)
                    } else {
                        &inspector
                    },
                );
            }
            if case == "unwritable stdout" {
                cmd.stdout(fs::File::open(dir.join("request")).unwrap());
            }
            let result = cmd.output().unwrap();
            let elapsed = start.elapsed();
            assert_eq!(result.status.code(), Some(code), "{case} {result:?}");
            assert_eq!(marker.exists(), called, "{case} {result:?}");
            if called {
                fs::remove_file(&marker).unwrap();
            }
            if code == 0 {
                assert_eq!(result.stdout, answer.as_bytes(), "{case}");
                assert!(result.stderr.is_empty(), "{case} {result:?}");
                println!("{case} bytes={} elapsed={elapsed:?}", input.len());
            } else {
                assert!(result.stdout.is_empty(), "{case} {result:?}");
                match case {
                    "exit" => assert_eq!(result.stderr, b"failure\xff"),
                    "signal" => assert!(result.stderr.is_empty()),
                    _ => assert!(!result.stderr.is_empty(), "{case}"),
                }
            }
        };

    check("valid", REQUEST, &good, &expected, 0, true);
    check(
        "registration",
        REQUEST,
        &good.replace("Contract.Catalog", "Contract.Registration"),
        &expected.replace("Contract.Catalog", "Contract.Registration"),
        0,
        true,
    );
    let plain = json!({"roots":[ROOT], "modules":[a,b],"dependencies":[a,b]}).to_string();
    check(
        "unexpected enrollment",
        REQUEST,
        &plain,
        &json!(["+D5.A'", ENROLL]).to_string(),
        2,
        true,
    );
    check(
        "unwritable stdout",
        REQUEST,
        &plain,
        &json!(["+D5.A'"]).to_string(),
        2,
        true,
    );
    for case in ["relative", "unset"] {
        check(case, REQUEST, &good, &expected, 2, false);
    }
    for request in ["  ", "D5..A", "D5.B", "_Utility.M2", "D5.9"] {
        check("bad request", request, &good, &expected, 2, false);
    }
    for input in [
        good.replace("\"roots\":", "\"roots\":[],\"roots\":"),
        good.replace("\"imports\":", "\"imports\":[],\"imports\":"),
        good.replace("\"source_path\":", "\"extra\":0,\"source_path\":"),
        format!("{good} []"),
        json!([[ROOT], [a, b], [a, b]]).to_string(),
        json!({"roots":[ROOT],"modules":[[ROOT,"D5/A'.lean",[]]],"dependencies":[a]}).to_string(),
    ] {
        check("malformed", REQUEST, &input, &expected, 2, false);
    }
    for (pointer, bad) in [
        ("/roots", json!([ROOT, ROOT])),
        ("/modules", json!([])),
        ("/dependencies", json!([])),
        ("/modules", json!([b, a])),
        ("/modules", json!([a])),
        ("/modules", json!([b])),
        ("/dependencies", json!([a, dep])),
        ("/dependencies", json!([a, b, b])),
        ("/dependencies/0/imports", json!(["D5.B"])),
        ("/dependencies/3/imports", json!(["B", "A"])),
        ("/dependencies/3/imports", json!(["A", "A"])),
        ("/dependencies/3/module", json!("_Utility..M2")),
        ("/dependencies/3/source_path", json!("D5/B.lean")),
        ("/dependencies/3/source_path", json!("unlisted.lean")),
        ("/dependencies/3/source_path", json!("lib/.lake/Skip.lean")),
    ] {
        let mut changed = scope.clone();
        *changed.pointer_mut(pointer).unwrap() = bad;
        check(pointer, REQUEST, &changed.to_string(), &expected, 2, false);
    }
    let wrong = good
        .replace("D5/B.lean", "TEMP")
        .replace("D5/A'.lean", "D5/B.lean")
        .replace("TEMP", "D5/A'.lean");
    check(
        "swapped registered paths",
        REQUEST,
        &wrong,
        &expected,
        2,
        false,
    );
    for bad in [
        registered.replace(
            "\"schema_version\":",
            "\"schema_version\":1,\"schema_version\":",
        ),
        registered.replace("lib/**/*.lean", "../lib/**/*.lean"),
        registered.replace("lib/**/*.lean", "lib/**/*.cs"),
        registered.replace("lib/**/*.lean", LOADER),
        registered.replace(LOADER, "absent"),
    ] {
        fs::write(&declaration, bad).unwrap();
        check("bad registration", REQUEST, &good, &expected, 2, false);
    }
    fs::write(&declaration, &registered).unwrap();
    let file = host.join("lib/Dep.lean");
    fs::remove_file(&file).unwrap();
    check("missing source", REQUEST, &good, &expected, 2, false);
    symlink(host.join("unlisted.lean"), &file).unwrap();
    check("symlink", REQUEST, &good, &expected, 2, false);
    fs::remove_file(&file).unwrap();
    fs::write(&file, b"opaque").unwrap();
    fs::rename(host.join("lib"), dir.join("external")).unwrap();
    symlink(dir.join("external"), host.join("lib")).unwrap();
    check("symlink parent", REQUEST, &good, &expected, 2, false);
    fs::remove_file(host.join("lib")).unwrap();
    fs::rename(dir.join("external"), host.join("lib")).unwrap();

    for bad in [
        "garbage",
        "[]",
        "[\"+D5.B\"]",
        "[\"D5.A'\"]",
        "[\"+D5.A'\",\"+D5.A'\"]",
        "[\"+D5.A'\",\"+Other\"]",
        "[\"+D5.B\",\"+D5.A'\"]",
        "[\"+D5.A'\"]{}",
    ] {
        check("invalid targets", REQUEST, &good, bad, 2, true);
    }
    check("exit", REQUEST, &good, &expected, 37, true);
    check("signal", REQUEST, &good, &expected, 143, true);
    fs::remove_file(&inspector).unwrap();
    check("missing selector", REQUEST, &good, &expected, 2, false);
    symlink(env::current_exe().unwrap(), &inspector).unwrap();
    check("restored", REQUEST, &good, &expected, 0, true);

    for count in [1, 32, 1024] {
        let names: Vec<_> = (0..count).map(|i| format!("D5.R{i:04}")).collect();
        let rows: Vec<_> = names
            .iter()
            .map(|name| {
                let path = format!("{}.lean", name.replace('.', "/"));
                fs::write(host.join(&path), b"opaque").unwrap();
                row(name, &path, &[])
            })
            .collect();
        let payload = json!({"roots":names,"modules":rows,"dependencies":rows}).to_string();
        let targets: Vec<_> = names.iter().map(|s| format!("+{s}")).collect();
        check(
            &format!("roots={count}"),
            &names.join(" "),
            &payload,
            &json!(targets).to_string(),
            0,
            true,
        );
    }
    assert_eq!(fs::read_to_string(&declaration).unwrap(), registered);
    assert_eq!(fs::read(file).unwrap(), b"opaque");
    assert!(!host.join(".lake").exists());
    assert!(!host.join("build").exists());
    println!("{calls} scope target calls passed");
}
