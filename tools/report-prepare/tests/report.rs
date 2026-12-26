#![cfg(not(verus_keep_ghost))]
//! Only the preparer is real. This binary supplies both external observations.
use rustix::io::{fcntl_setfd, FdFlags};
use rustix::process::{getpid, kill_process, Signal};
use serde_json::{json, Value};
use std::env;
use std::fs::{self, File};
use std::io::{self, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{symlink, FileExt};
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::time::Instant;
const SELECTOR: &str = "trureturing-scoped-report";
const SCOPE: &str = "selected-modules.json";
const UTILITY: &str = "utility-input.json";
const RESULT: &str = "captured-inputs.json";
const LOGS: [(&str, &str); 3] = [
    ("STRATALINT_INSPECTOR_MODULE_WORK", "module-work.jsonl"),
    ("STRATALINT_INSPECTOR_ACTIVITY", "native-work.jsonl"),
    ("STRATALINT_INSPECTOR_PHASES", "native-phases.jsonl"),
];

fn scope() -> Value {
    let row = json!({"module":"D5.A","source_path":"D5/A.lean","imports":[]});
    let other = json!({"module":"Helper","source_path":"Helper.lean","imports":[]});
    json!({"roots":["D5.A"],"modules":[row],"dependencies":[row,other]})
}
fn utilities() -> Value {
    json!([{"modulePath":"D5/A.lean","claimGid":"a","claimModule":"D5.A","claimSelector":"c","claimSourcePath":"D5/A.lean","claimSourceSha256":format!("sha256:{}","1".repeat(64)),"resultGid":"b","resultModule":"D5.A","resultSelector":"r"}])
}
fn requested_utilities() -> Value {
    let mut rows = utilities();
    let mut outside = rows[0].clone();
    outside["modulePath"] = json!("D5/Z.lean");
    rows.as_array_mut().unwrap().push(outside);
    rows
}
fn execution() -> Value {
    json!({"toolchain":"lean-toolchain","tools":["lake","lean"],"platform":["system","machine"],"environment":["LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","ELAN_TOOLCHAIN","LEAN_OPTS"]})
}
fn registration() -> Value {
    let paths = |names: &[&str]| json!({"include":names.iter().map(|p|json!({"pattern":p,"optional":false})).collect::<Vec<_>>(),"exclude":[]});
    json!({"schema_version":1,"report_execution":execution(),"report_modules":paths(&["D5/**/*.lean"]),"inspector_sources":paths(&[]),"dependency_sources":paths(&["Helper.lean"]),
    "config_inputs":paths(&["lean-toolchain","inputs/*.txt"]),"producer_scopes":{"lean-report":paths(&["lean-report-inputs.json","tools/scripts/report/lean-report-selection.py"]),"scribe-content":paths(&[])}})
}
fn fixture(root: &Path, case: &str) {
    for dir in [
        "D5",
        "tools/scripts/report",
        "tools/lean-inspector-reg",
        "inputs",
        "discovery",
        "fixed",
        "bad",
    ] {
        fs::create_dir_all(root.join(dir)).unwrap();
    }
    for file in [
        "lean-toolchain",
        "inputs/config.txt",
        "D5/A.lean",
        "Helper.lean",
        "tools/scripts/report/lean-report-selection.py",
        "guard",
    ] {
        fs::write(root.join(file), "original").unwrap();
    }
    let mut manifest = registration();
    if case == "no execution" {
        manifest.as_object_mut().unwrap().remove("report_execution");
    }
    fs::write(root.join("lean-report-inputs.json"), manifest.to_string()).unwrap();
    let input = root.join("discovery");
    fs::write(input.join(SCOPE), scope().to_string() + "\n").unwrap();
    fs::write(
        input.join(UTILITY),
        requested_utilities().to_string() + "\n",
    )
    .unwrap();
    if case == "occupied" {
        fs::create_dir(root.join("work")).unwrap();
        fs::write(root.join("work/old"), "keep").unwrap();
    }
    if case == "bad utility" {
        fs::write(input.join(UTILITY), r#"[{"modulePath":"x"}]"#).unwrap();
    }
    if case == "duplicate utility" {
        let row = utilities()[0].clone();
        fs::write(input.join(UTILITY), json!([row, row]).to_string()).unwrap();
    }
    if case == "linked scope" {
        fs::rename(input.join(SCOPE), input.join("original")).unwrap();
        symlink(input.join("original"), input.join(SCOPE)).unwrap();
    }
    fs::write(root.join("calls"), "").unwrap();
}

fn native_platform() -> Value {
    #[cfg(target_os = "macos")]
    return json!({"system":"Darwin","machine":if cfg!(target_arch="aarch64"){"arm64"}else{env::consts::ARCH}});
    #[cfg(target_os = "linux")]
    return json!({"system":"Linux","machine":env::consts::ARCH});
}
fn multi(case: &str) -> bool {
    case.starts_with("two ")
}
fn selected(case: &str) -> Value {
    if case.starts_with("facts ") {
        return facts::graph();
    }
    let mut result = scope();
    if multi(case) {
        let next = json!({"module":"D5.B","source_path":"D5/B.lean","imports":["D5.A"]});
        for key in ["modules", "dependencies"] {
            result[key].as_array_mut().unwrap().insert(1, next.clone());
        }
    }
    result
}

fn capture(root: &Path, case: &str, second: bool) {
    assert_eq!(
        env::args().skip(1).collect::<Vec<_>>(),
        ["--capture-inputs", "--", root.to_str().unwrap()]
    );
    let data: Value = serde_json::from_reader(io::stdin()).unwrap();
    let config = if case == "facts inputs" && env::var_os("REGISTER_ALIAS").is_some() {
        json!([
            ".lake/build/lean-inspector/inputs/D5.A.JSON",
            "inputs/config.txt",
            "lean-toolchain"
        ])
    } else if case == "facts inputs" && env::var_os("REGISTER_FORMAT").is_some() {
        json!([
            ".lake/build/lean-inspector/report-format",
            "inputs/config.txt",
            "lean-toolchain"
        ])
    } else if case == "registered summary" {
        json!([
            "inputs/config.txt",
            "inputs/logs/work.json",
            "lean-toolchain"
        ])
    } else if case == "upper leaf" {
        json!([
            "inputs/config.txt",
            "lean-toolchain",
            "private batch/nested/REPORT.JSON"
        ])
    } else if second && case == "new config" {
        json!(["inputs/config.txt", "inputs/new.txt", "lean-toolchain"])
    } else {
        json!(["inputs/config.txt", "lean-toolchain"])
    };
    let expected_utilities = if case == "facts inputs" {
        serde_json::from_slice(&fs::read(root.join("discovery").join(UTILITY)).unwrap()).unwrap()
    } else {
        requested_utilities()
    };
    assert_eq!(
        data,
        json!({
           "scope": selected(case), "utilities": expected_utilities, "execution": execution(),
           "platform": native_platform(), "config_inputs": config
        })
    );
    if case
        == if second {
            "late failure"
        } else {
            "early failure"
        }
    {
        eprintln!("capture diagnostic");
        process::exit(23);
    }
    if case == "duplicate" {
        print!(r#"{{"schema":"a","schema":"b"}}"#);
        return;
    }
    if case == "malformed" {
        println!("bad");
        return;
    }
    let mut files = json!({});
    for name in config
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .chain(["D5/A.lean", "Helper.lean"])
    {
        let fill = if fs::read_to_string(name).unwrap() == "original" {
            "0"
        } else {
            "1"
        };
        files[name] = json!(fill.repeat(64));
    }
    if multi(case) {
        files["D5/B.lean"] = json!("2".repeat(64));
    }
    if case.starts_with("facts ") {
        for name in ["D5/B.lean", "D5/C.lean", "D5/D.lean"] {
            files[name] = json!("0".repeat(64));
        }
        if case == "facts failed" {
            eprintln!("capture refused");
            process::exit(12);
        }
        if case == "facts changed" {
            fs::write(root.join("discovery/logs/utility-scope.stdout.log"), "[]").unwrap();
        }
    }
    let mut value = json!({"schema":"stratalint-scoped-lean-report-v2","report_format":"stratalint-raw-lean-report-v4","scope":selected(case),"utilities":utilities(),"files":files,
        "execution":{"platform":native_platform(),"tools":["lake","lean"],"toolchain":"lean-toolchain","environment":{"LEAN_PATH":"chosen","LEAN_SRC_PATH":"","LEAN_SYSROOT":"","ELAN_TOOLCHAIN":"","LEAN_OPTS":""}}});
    if case == "facts inputs" {
        value["utilities"] = json!([data["utilities"][0]]);
    }
    match case {
        "wrong scope" => value["scope"]["roots"] = json!(["X"]),
        "wrong platform" => value["execution"]["platform"] = json!({}),
        "empty files" => value["files"] = json!({}),
        "missing utilities" => value["utilities"] = json!([]),
        "upper digest" => value["files"]["D5/A.lean"] = json!("A".repeat(64)),
        "alien utility" => value["utilities"] = requested_utilities(),
        "bad digest" => value["files"]["D5/A.lean"] = json!("a"),
        "missing key" => value["execution"]["environment"] = json!({}),
        "missing config" | "swapped path" => {
            let files = value["files"].as_object_mut().unwrap();
            let digest = files.remove("inputs/config.txt").unwrap();
            if case == "swapped path" {
                files.insert("inputs/other.txt".into(), digest);
            }
        }
        "wrong type" => value["files"] = json!(false),
        "missing data" => value = json!({}),
        "changed execution" if second => {
            value["execution"]["environment"]["LEAN_PATH"] = json!("changed")
        }
        _ => (),
    }
    if second {
        println!("{value:#}");
    } else {
        println!("{value}");
    }
}
fn supervisor(root: &Path, case: &str) {
    assert_eq!(
        env::args().skip(1).collect::<Vec<_>>(),
        [
            "--host-root",
            root.to_str().unwrap(),
            "prebuilt",
            "--",
            root.join("lake").to_str().unwrap(),
            "-d",
            root.join("tools/lean-inspector-reg").to_str().unwrap(),
            "build",
            ":moduleReports"
        ]
    );
    let input = root.join("discovery");
    let work = root.join("work");
    assert_eq!(env::var("FULL_BUILD").unwrap(), "0");
    for (key, file) in [
        ("STRATALINT_INSPECTOR_SCOPE_FILE", SCOPE),
        ("STRATALINT_INSPECTOR_UTILITY_INPUT", UTILITY),
    ] {
        assert_eq!(Path::new(&env::var_os(key).unwrap()), input.join(file));
    }
    assert_eq!(
        fs::read(work.join(SCOPE)).unwrap(),
        fs::read(input.join(SCOPE)).unwrap()
    );
    for (key, file) in LOGS {
        let path = work.join(file);
        assert_eq!(Path::new(&env::var_os(key).unwrap()), path);
        assert!(fs::read(&path).unwrap().is_empty());
        fs::write(path, format!(r#"{{"activity":"{file}"}}"#)).unwrap();
    }
    if case == "restored" {
        assert_eq!(fs::read("module.zip").unwrap(), b"cached");
    } else {
        fs::write("module.zip", "cached").unwrap();
    }
    println!("native stdout");
    eprintln!("native stderr");
    match case {
        "changed dependency" => fs::write("Helper.lean", "changed").unwrap(),
        "changed source" => fs::write("D5/A.lean", "changed").unwrap(),
        "new config" => fs::write("inputs/new.txt", "new").unwrap(),
        "changed config" => fs::write("inputs/config.txt", "changed").unwrap(),
        "changed scope" => fs::write(input.join(SCOPE), "{}").unwrap(),
        "changed utility" => fs::write(input.join(UTILITY), "[]").unwrap(),
        "invalid execution" => fs::write("lean-report-inputs.json", "{}").unwrap(),
        "conflict" => fs::write(work.join(RESULT), "occupied").unwrap(),
        "failure" => process::exit(19),
        "term" => kill_process(getpid(), Signal::TERM).unwrap(),
        "large" => {
            io::stdout().write_all(&[b'o'; 262144]).unwrap();
            io::stderr().write_all(&[b'e'; 262144]).unwrap();
            process::exit(37);
        }
        _ => (),
    }
}
fn child(case: &str) {
    let root = PathBuf::from(env::var_os("ROOT").unwrap());
    assert_eq!(env::current_dir().unwrap(), root);
    assert_eq!(env::var("GIT_COMMON_DIR").unwrap(), "inherited git");
    assert_eq!(env::var("LEAN_PATH").unwrap(), "chosen");
    assert!(env::var_os("STRATALINT_LEAN_PRODUCER_DLL").is_none());
    let guard = File::open(format!("/dev/fd/{}", env::var("GUARD").unwrap())).unwrap();
    let mut bytes = [0; 8];
    guard.read_exact_at(&mut bytes, 0).unwrap();
    assert_eq!(&bytes, b"original");
    let path = PathBuf::from(env::args_os().next().unwrap());
    let mut calls = File::options().append(true).open("calls").unwrap();
    if env::var_os("PRODUCE_TEST").is_some() {
        return produce_child(&root, case, &mut calls, &path);
    }
    if path == root.join("fixed").join(SELECTOR) {
        match env::args().nth(1).as_deref() {
            Some("--read-canonical-report") => return read_canonical(case),
            Some("--verify-captured-rows") => return check_rows(case),
            _ => (),
        }
        if env::args().nth(1).as_deref() == Some("--verify-captured-inputs") {
            calls.write_all(b"V").unwrap();
            return verify_inputs(case, &root);
        }
        let second =
            root.join("work/scoped-report.zip").exists() || fs::read("calls").unwrap() == b"CB";
        calls.write_all(b"C").unwrap();
        capture(&root, case, second);
    } else {
        assert_eq!(path, root.join("runtime"));
        calls.write_all(b"B").unwrap();
        supervisor(&root, case);
    }
}

#[path = "report/facts.rs"]
mod facts;
#[path = "report/module_inputs.rs"]
mod module_inputs;

fn main() {
    if let Ok(case) = env::var("REPORT_CASE") {
        return child(&case);
    }
    let exe = env::var_os("REPORT_PREPARE_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-report-prepare").into());
    let binary = fs::canonicalize(exe).unwrap();
    facts::exercise(&binary);
    module_inputs::exercise(&binary);
    let tmp = tempfile::Builder::new()
        .prefix("scoped build ")
        .tempdir()
        .unwrap();
    let root = tmp.path().canonicalize().unwrap();
    fixture(&root, "");
    for path in [
        root.join("fixed").join(SELECTOR),
        root.join("bad").join(SELECTOR),
        root.join("lake"),
        root.join("runtime"),
    ] {
        fs::copy(env::current_exe().unwrap(), path).unwrap();
    }
    let guard = File::open(root.join("guard")).unwrap();
    fcntl_setfd(&guard, FdFlags::empty()).unwrap();
    let work = root.join("work");
    let mut count = 0;
    let mut run = |case: &str, calls: &str, code: i32| {
        fixture(&root, case);
        let start = Instant::now();
        let mut command = Command::new(&binary);
        command
            .current_dir(&root)
            .env_clear()
            .env("PATH", root.join("bad"))
            .env("ROOT", &root)
            .env("REPORT_CASE", case)
            .env("GIT_COMMON_DIR", "inherited git")
            .env("LEAN_PATH", "chosen")
            .env("GUARD", guard.as_raw_fd().to_string())
            .env("STRATALINT_LEAN_PRODUCER_DLL", "must not run")
            .env(
                "STRATALINT_LEAN_SCOPE_SELECTOR",
                root.join("fixed").join(SELECTOR),
            )
            .env("TRURETURING_FROZEN_RUNTIME", root.join("runtime"))
            .env("LAKE_BIN", root.join("lake"))
            .args([
                "build-scoped-reports",
                if case == "wrong root" { "D5.B" } else { "D5.A" },
            ])
            .arg(root.join("discovery"))
            .arg(&work);
        if case == "missing runtime" {
            command.env_remove("TRURETURING_FROZEN_RUNTIME");
        }
        if case == "missing selector" {
            command.env_remove("STRATALINT_LEAN_SCOPE_SELECTOR");
        }
        if case == "extra" {
            command.arg("extra");
        }
        let out = command.output().unwrap();
        count += 1;
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(code), "{case} {err}");
        assert!(!err.contains("panicked"), "{case} {err}");
        if matches!(
            case,
            "changed source"
                | "changed config"
                | "changed dependency"
                | "new config"
                | "changed execution"
        ) {
            assert!(
                err.contains("scoped inputs changed during report production"),
                "{case} {err}"
            );
        }
        assert!(out.stdout.is_empty());
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls,
            "{case} {err}"
        );
        if calls.contains('B') {
            assert_eq!(fs::read(root.join("module.zip")).unwrap(), b"cached");
            for (_, file) in LOGS {
                assert!(!fs::read(work.join(file)).unwrap().is_empty());
            }
            let raw = match case {
                "failure" => 19,
                "term" => -15,
                "large" => 37,
                _ => 0,
            };
            assert_eq!(
                fs::read_to_string(work.join("report.exit.log")).unwrap(),
                format!("{raw}\n")
            );
            for (file, prefix) in [("stdout", "native stdout\n"), ("stderr", "native stderr\n")] {
                let bytes = fs::read(work.join(format!("report.{file}.log"))).unwrap();
                assert!(bytes.starts_with(prefix.as_bytes()));
                assert_eq!(
                    bytes.len(),
                    prefix.len() + if code == 37 { 262144 } else { 0 }
                );
            }
            if raw != 0 {
                assert!(err.find("native stdout").unwrap() < err.find("native stderr").unwrap());
                assert!(err.contains(&format!("command failed with exit {raw}")));
            }
        } else if case == "occupied" {
            assert_eq!(fs::read(work.join("old")).unwrap(), b"keep");
        } else {
            assert!(!work.exists());
        }
        if case.ends_with(" failure") {
            assert!(err.contains("capture diagnostic"));
        }
        if code == 0 {
            println!("{case} {} us", start.elapsed().as_micros());
            let value: Value =
                serde_json::from_slice(&fs::read(work.join(RESULT)).unwrap()).unwrap();
            assert_eq!(value["scope"], scope());
            assert_eq!(value["utilities"], utilities());
            assert_eq!(value["files"]["D5/A.lean"], "0".repeat(64));
            assert!(!err.contains("native stdout"));
        } else if case == "conflict" {
            assert_eq!(fs::read(work.join(RESULT)).unwrap(), b"occupied");
        } else {
            assert!(!work.join(RESULT).exists());
        }
        if work.exists() {
            fs::rename(&work, root.join(format!("past-{count}"))).unwrap();
        }
        if case == "new config" {
            fs::remove_file(root.join("inputs/new.txt")).unwrap();
        }
        if case == "linked scope" {
            fs::remove_file(root.join("discovery").join(SCOPE)).unwrap();
        }
    };
    run("cold", "CBC", 0);
    run("extra", "", 64);
    for case in [
        "occupied",
        "missing runtime",
        "missing selector",
        "bad utility",
        "duplicate utility",
        "linked scope",
        "no execution",
        "wrong root",
    ] {
        run(case, "", 2);
    }
    for case in [
        "early failure",
        "duplicate",
        "malformed",
        "wrong scope",
        "empty files",
        "missing utilities",
        "upper digest",
        "alien utility",
        "bad digest",
        "missing key",
        "missing config",
        "swapped path",
        "wrong type",
        "wrong platform",
        "missing data",
    ] {
        run(case, "C", 2);
    }
    for case in ["invalid execution", "changed scope", "changed utility"] {
        run(case, "CB", 2);
    }
    for (case, code) in [("failure", 19), ("term", 1), ("large", 37)] {
        run(case, "CB", code);
    }
    for case in [
        "late failure",
        "changed dependency",
        "changed source",
        "changed config",
        "new config",
        "changed execution",
        "conflict",
    ] {
        run(case, "CBC", 2);
    }
    run("restored", "CBC", 0);
    println!("report: {count} cases passed");
    let first = root.join(format!("past-{count}"));
    stage_cases(&root, &binary, &guard, &first);
    publish_cases(&root, &binary, &guard, &first);
    produce_cases(&root, &binary, &guard);
}

const RAW: &str = "raw-lean-report.json";
const ARCHIVE: &str = "scoped-report.zip";
const SUFFIXES: [&str; 5] = [
    "",
    ".sha256",
    ".input.attestation",
    ".provenance.json",
    ".materials.zip",
];

fn bundle(inputs: &Value, case: &str) -> Vec<u8> {
    use zip::{write::SimpleFileOptions, CompressionMethod, ZipWriter};
    let origin = json!({"module":"D5.A","report_sha256":origin_digest(case),"producer_sources_sha256":"b".repeat(64),"inspector_executable_sha256":"c".repeat(64),"input_projection":{"module":"D5.A","schema":"stratalint-judge-input-projection-v1","inputs":[]}});
    let mut record = json!({"schema":"stratalint-scoped-lean-report-provenance-v1","report_sha256":"f".repeat(64),"inputs":inputs,"module_origins":{"D5.A":origin}});
    if multi(case) {
        let mut second = origin.clone();
        second["module"] = json!("D5.B");
        second["input_projection"]["module"] = json!("D5.B");
        second["report_sha256"] = json!(if case == "two wrong origin" {
            "0".repeat(64)
        } else {
            digest_row(&second_wire(case))
        });
        record["module_origins"]["D5.B"] = second;
    }
    match case {
        "wrong origin" => record["module_origins"]["D5.A"]["report_sha256"] = json!("0".repeat(64)),
        "schema" => record["schema"] = json!("bad"),
        "missing schema" => {
            record.as_object_mut().unwrap().remove("schema");
            record["other"] = json!(true);
        }
        "protected" => record["protected_facts"] = json!(true),
        "alien" => record["module_origins"] = json!({"Other":origin}),
        "missing origin" => record["module_origins"] = json!({}),
        "extra origin" => record["module_origins"]["Other"] = origin,
        "different origin" => record["module_origins"]["D5.A"]["module"] = json!("Other"),
        "malformed hash" => record["report_sha256"] = json!("invalid"),
        "different recorded" => record["inputs"]["files"]["D5/A.lean"] = json!("e".repeat(64)),
        _ => (),
    }
    let mut zip = ZipWriter::new(io::Cursor::new(vec![]));
    let options = SimpleFileOptions::default().compression_method(CompressionMethod::Stored);
    for suffix in SUFFIXES {
        if case == "missing" && suffix == ".sha256" {
            continue;
        }
        let name = if case == "substituted" && suffix == ".sha256" {
            "../escape".into()
        } else {
            format!("{RAW}{suffix}")
        };
        zip.start_file(name, options).unwrap();
        match suffix {
            ".provenance.json" if case == "broken" => zip.write_all(b"bad").unwrap(),
            ".provenance.json" => serde_json::to_writer(&mut zip, &record).unwrap(),
            ".materials.zip" if case == "empty" => (),
            ".materials.zip" => zip.write_all(&material_zip(case)).unwrap(),
            "" => zip.write_all(scoped_report(case).as_bytes()).unwrap(),
            ".input.attestation" if case == "rejected attestation" => {
                zip.write_all(b"bad").unwrap()
            }
            _ => zip
                .write_all(format!("private{suffix}").as_bytes())
                .unwrap(),
        }
    }
    if case == "extra" {
        zip.start_file("extra", options).unwrap();
    }
    let mut bytes = zip.finish().unwrap().into_inner();
    // A nested archive precedes the outer directory. Read the outer footer.
    let footer = bytes.len() - 22;
    assert_eq!(&bytes[footer..footer + 4], b"PK\x05\x06");
    let pos = u32::from_le_bytes(bytes[footer + 16..footer + 20].try_into().unwrap()) as usize;
    assert_eq!(&bytes[pos..pos + 4], b"PK\x01\x02");
    assert_eq!(&bytes[pos + 46..pos + 46 + RAW.len()], RAW.as_bytes());
    match case {
        "crc" => {
            bytes[14] ^= 1;
            bytes[pos + 16] ^= 1;
        }
        "local name" => bytes[30] ^= 1,
        "symlink" => bytes[pos + 38..pos + 42].copy_from_slice(&(0o120777u32 << 16).to_le_bytes()),
        "truncated" => bytes.truncate(bytes.len() - 12),
        _ => (),
    }
    bytes
}

fn verify_inputs(case: &str, root: &Path) {
    let args = env::args_os().skip(1).collect::<Vec<_>>();
    assert_eq!(args.len(), 3);
    assert_eq!(args[1], "--");
    let report = Path::new(&args[2]);
    assert_eq!(report.file_name().unwrap(), RAW);
    let dir = report.parent().unwrap();
    let work = root.join("work");
    let parent = env::var_os("PUBLISH_BATCH")
        .map(PathBuf::from)
        .unwrap_or_else(|| work.clone());
    assert_eq!(dir.parent().unwrap(), parent);
    let observed: Value = serde_json::from_slice(&fs::read(work.join(RESULT)).unwrap()).unwrap();
    let data: Value = serde_json::from_reader(io::stdin()).unwrap();
    assert_eq!(
        data,
        json!({"inputs":observed,"expected":observed,"current":observed,
        "report_sha256":"f".repeat(64),"schema":"stratalint-scoped-lean-report-provenance-v1"})
    );
    assert_eq!(fs::read_to_string(report).unwrap(), scoped_report(case));
    if fs::read(dir.join(format!("{RAW}.input.attestation"))).unwrap() == b"bad" {
        eprintln!("rejected attestation");
        process::exit(2);
    }
    match case {
        "concurrent" => fs::write(parent.join("report.json.sha256"), "other").unwrap(),
        "staged mutation" => {
            fs::write(dir.join(format!("{RAW}.materials.zip")), b"changed").unwrap()
        }
        "linked stage" => {
            let moved = work.join("relocated");
            fs::rename(dir, &moved).unwrap();
            symlink(&moved, dir).unwrap();
        }
        "changed file set" => fs::write(dir.join("extra"), b"unexpected").unwrap(),
        "changed capture" => fs::write(work.join(RESULT), "{}").unwrap(),
        "changed ZIP" => fs::write(work.join(ARCHIVE), "changed").unwrap(),
        "changed discovery" => fs::write(root.join("discovery").join(UTILITY), "[]").unwrap(),
        "race" => fs::write(work.join("staged"), "keep").unwrap(),
        "signal" => {
            println!("accepted");
            io::stdout().flush().unwrap();
            kill_process(getpid(), Signal::TERM).unwrap();
            process::exit(0);
        }
        "extra output" => println!("extra"),
        "no newline" => {
            print!("accepted");
            return;
        }
        "no reply" => return,
        _ => (),
    }
    println!("accepted");
    if case == "failed acknowledgement" {
        io::stdout().flush().unwrap();
        eprintln!("verification failed");
        process::exit(19);
    }
}

fn stage_cases(root: &Path, binary: &Path, guard: &File, initial: &Path) {
    let first: Value = serde_json::from_slice(&fs::read(initial.join(RESULT)).unwrap()).unwrap();
    let work = root.join("work");
    let mut count = 0;
    let mut run = |case: &str, calls: &str, code: i32| {
        fixture(root, "");
        for name in ["reader-started", "row-received"] {
            let marker = root.join(name);
            if marker.exists() {
                fs::remove_file(marker).unwrap();
            }
        }
        fs::create_dir(&work).unwrap();
        let output = work.join("staged");
        let mut observed = first.clone();
        if multi(case) {
            fs::write(root.join("D5/B.lean"), "second").unwrap();
            observed["scope"] = selected(case);
            observed["files"]["D5/B.lean"] = json!("2".repeat(64));
            fs::write(
                root.join("discovery").join(SCOPE),
                selected(case).to_string(),
            )
            .unwrap();
        }
        if case == "both stale" {
            observed["files"]["D5/A.lean"] = json!("e".repeat(64));
        }
        let zip = bundle(&observed, case);
        if case == "different expected" {
            observed["files"]["D5/A.lean"] = json!("f".repeat(64));
        }
        let data = observed.to_string();
        fs::write(work.join(RESULT), &data).unwrap();
        fs::write(work.join(ARCHIVE), &zip).unwrap();
        match case {
            "occupied" => fs::write(&output, "keep").unwrap(),
            "source drift" => fs::write(root.join("D5/A.lean"), "changed").unwrap(),
            "new config" => fs::write(root.join("inputs/new.txt"), "new").unwrap(),
            "linked ZIP" => {
                fs::rename(work.join(ARCHIVE), work.join("original")).unwrap();
                symlink(work.join("original"), work.join(ARCHIVE)).unwrap();
            }
            _ => (),
        }
        let start = Instant::now();
        let result = Command::new(binary)
            .current_dir(root)
            .env_clear()
            .env("ROOT", root)
            .env("REPORT_CASE", case)
            .env("GIT_COMMON_DIR", "inherited git")
            .env("LEAN_PATH", "chosen")
            .env("GUARD", guard.as_raw_fd().to_string())
            .env("STRATALINT_LEAN_PRODUCER_DLL", "must not run")
            .env(
                "STRATALINT_LEAN_SCOPE_SELECTOR",
                root.join("fixed").join(SELECTOR),
            )
            .env("PATH", root.join("bad"))
            .args(["stage-scoped-report", "D5.A"])
            .arg(root.join("discovery"))
            .arg(&work)
            .output()
            .unwrap();
        let elapsed = start.elapsed().as_micros();
        let err = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(code), "{case} {err}");
        assert!(
            result.stdout.is_empty() && !err.contains("panicked"),
            "{case} {err}"
        );
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls,
            "{case} {err}"
        );
        if code == 0
            || matches!(
                case,
                "reader failure"
                    | "extra row"
                    | "extra reply"
                    | "bad row reply"
                    | "short reply"
                    | "row signal"
                    | "row failure"
                    | "wrong utility"
                    | "extra material"
            )
        {
            assert!(root.join("row-received").exists(), "{case} {err}");
        }
        if matches!(
            case,
            "wrong statement"
                | "bad type"
                | "unsorted"
                | "wrong source"
                | "wrong origin"
                | "inner crc"
                | "missing material"
        ) {
            assert!(root.join("reader-started").exists(), "{case} {err}");
            assert!(!root.join("row-received").exists(), "{case} {err}");
        }
        assert!(
            !root.join("timed-out").exists(),
            "verifier waited for a new row"
        );
        if case == "symlink" {
            assert!(err.contains("invalid native artifact members"), "{err}");
        }
        if case == "crc" {
            assert!(
                err.to_lowercase().contains("checksum") || err.to_lowercase().contains("crc"),
                "{err}"
            );
        }
        if case == "two wrong statement" {
            assert!(root.join("row-received").exists(), "{case} {err}");
            assert!(!root.join("second-received").exists(), "{case} {err}");
        }
        if matches!(case, "two valid" | "two missing reply" | "two rejected") {
            assert!(root.join("second-received").exists(), "{case} {err}");
            fs::remove_file(root.join("second-received")).unwrap();
        }
        if case != "changed ZIP" {
            assert_eq!(fs::read(work.join(ARCHIVE)).unwrap(), zip);
        }
        if case != "changed capture" {
            assert_eq!(fs::read(work.join(RESULT)).unwrap(), data.as_bytes());
        }
        if code == 0 {
            println!("stage-{case} {elapsed} us");
            assert!(err.is_empty());
            assert!(output.symlink_metadata().unwrap().is_dir());
            assert_eq!(fs::read_dir(&output).unwrap().count(), 5);
            let mut source = zip::ZipArchive::new(io::Cursor::new(zip)).unwrap();
            for suffix in SUFFIXES {
                let name = format!("{RAW}{suffix}");
                let mut bytes = Vec::new();
                io::copy(&mut source.by_name(&name).unwrap(), &mut bytes).unwrap();
                assert_eq!(fs::read(output.join(name)).unwrap(), bytes);
            }
        } else {
            assert!(err.contains("lean-report-scoped:"), "{case} {err}");
            if matches!(case, "occupied" | "race") {
                assert_eq!(fs::read(&output).unwrap(), b"keep");
            } else {
                assert!(!output.exists(), "{case}");
            }
            if case == "rejected attestation" {
                assert!(err.contains(case));
            }
            if case == "failed acknowledgement" {
                assert!(err.contains("verification failed"));
            }
        }
        assert!(!work.join("escape").exists());
        assert!(!fs::read_dir(&work)
            .unwrap()
            .flatten()
            .any(|e| e.file_name().to_string_lossy().starts_with(".stage-")));
        count += 1;
        fs::rename(&work, root.join(format!("staging-{count}"))).unwrap();
        if case == "new config" {
            fs::remove_file(root.join("inputs/new.txt")).unwrap();
        }
    };
    run("wrong statement", "CV", 2);
    run("cold", "CV", 0);
    for case in [
        "occupied",
        "empty",
        "truncated",
        "symlink",
        "missing",
        "extra",
        "substituted",
        "crc",
        "local name",
        "linked ZIP",
    ] {
        run(case, "", 2);
    }
    for case in [
        "source drift",
        "new config",
        "changed execution",
        "late failure",
        "broken",
        "schema",
        "missing schema",
        "protected",
        "alien",
        "missing origin",
        "extra origin",
        "different origin",
        "malformed hash",
        "different recorded",
        "different expected",
        "both stale",
    ] {
        run(case, "C", 2);
    }
    for case in [
        "no reply",
        "no newline",
        "extra output",
        "failed acknowledgement",
        "rejected attestation",
        "signal",
        "staged mutation",
        "linked stage",
        "changed file set",
        "changed capture",
        "changed ZIP",
        "changed discovery",
        "race",
    ] {
        run(case, "CV", 2);
    }
    for case in [
        "no row",
        "partial",
        "wrong name",
        "wrong source",
        "wrong import",
        "wrong origin",
        "wrong utility",
        "unsorted",
        "bad kind",
        "bad template",
        "missing material",
        "bad type",
        "inner crc",
        "inner name",
        "inner link",
        "bad utf8",
        "extra material",
        "duplicate material",
        "undeclared",
        "reader failure",
        "extra row",
        "extra reply",
        "bad row reply",
        "short reply",
        "row signal",
        "row failure",
        "changed after row",
    ] {
        run(case, "CV", 2);
    }
    run("two valid", "CV", 0);
    for case in [
        "two wrong origin",
        "two wrong statement",
        "two missing",
        "two rejected",
        "two missing reply",
        "two reversed",
        "two duplicate",
    ] {
        run(case, "CV", 2);
    }
    run("waiting rejection", "CV", 2);
    run("large row", "CV", 0);
    run("restored", "CV", 0);
    println!("staging: {count} cases passed");
}

use sha2::{Digest, Sha256};
use std::io::BufRead;

fn material_hash() -> String {
    format!("{:x}", Sha256::digest(b"trureturing:statement:v1\0Nat"))
}

fn declaration(name: &str, path: &str) -> Value {
    let text=format!("trureturing:statement:v1\0{{\"declaration_name_key\": \"{name}\", \"kind\": \"def\", \"module_path\": \"{path}\", \"schema\": \"declaration-statement-v1\", \"statement_material\": \"Nat\"}}\n");
    let statement = format!("{:x}", Sha256::digest(text.as_bytes()));
    json!({"axioms":[],"include_in_statement":true,"kind":"def","name":name,
            "name_key": name,"statement_id":format!("sha256:{statement}"), "type_sha256":format!("sha256:{}",material_hash())})
}

fn wire(case: &str) -> String {
    let declarations = ["a", "b"].map(|key| declaration(key, "D5/A.lean"));
    let mut data = json!({"declarations":declarations,"imports":[],"module":"D5.A","source_path":"D5/A.lean",
        "source_sha256":format!("sha256:{}","0".repeat(64)),
        "information_templates":{"inventory":[],"records":[1,false],"registered":[],"schema_version":1},
        "utility_refutation":{"claim_gid":"a","claim_source_path":"D5/A.lean","claim_source_sha256":format!("sha256:{}","1".repeat(64)),"result_gid":"b","is_closed_negation":true}});
    match case {
        "wrong statement" => {
            data["declarations"][1]["statement_id"] =
                data["declarations"][0]["statement_id"].clone()
        }
        "wrong name" => data["module"] = json!("D5.B"),
        "wrong import" => data["imports"] = json!(["D5.B"]),
        "wrong source" => data["source_sha256"] = json!(format!("sha256:{}", "1".repeat(64))),
        "wrong utility" => data["utility_refutation"]["claim_gid"] = json!("other"),
        "bad template" => data["information_templates"]["inventory"] = json!({}),
        "undeclared" => data["declarations"] = json!([]),
        "unsorted" => data["declarations"].as_array_mut().unwrap().reverse(),
        "bad kind" => data["declarations"][0]["kind"] = json!("unknown"),
        "large row" => data["declarations"][0]["name"] = json!("a".repeat(262144)),
        _ => (),
    }
    // Fixture keys are sorted, with ASCII values and no embedded separators.
    data.to_string().replace("\":", "\": ").replace(',', ", ")
}
fn second_wire(case: &str) -> String {
    let path = if case == "two wrong statement" {
        "D5/A.lean"
    } else {
        "D5/B.lean"
    };
    let row = json!({"declarations":[declaration("a",path)],"imports":["D5.A"],
        "module":"D5.B","source_path":"D5/B.lean","source_sha256":format!("sha256:{}","2".repeat(64))});
    row.to_string().replace("\":", "\": ").replace(',', ", ")
}
fn origin_digest(case: &str) -> String {
    digest_row(&wire(case))
}
fn digest_row(row: &str) -> String {
    let raw = format!(
        "{{\"modules\": [{}], \"schema\": \"stratalint-raw-lean-report-v4\"}}\n",
        row
    );
    format!("{:x}", Sha256::digest(raw.as_bytes()))
}
fn scoped_report(case: &str) -> String {
    format!(
        "{{\"modules\": [{}], \"schema\": \"stratalint-scoped-lean-report-v2\"}}\n",
        if multi(case) {
            format!("{}, {}", wire(case), second_wire(case))
        } else {
            wire(case)
        }
    )
}
fn material_zip(case: &str) -> Vec<u8> {
    use zip::{write::SimpleFileOptions, CompressionMethod, ZipWriter};
    let mut zip = ZipWriter::new(io::Cursor::new(vec![]));
    let options = SimpleFileOptions::default().compression_method(CompressionMethod::Deflated);
    if case != "missing material" {
        zip.start_file(format!("sha256/{}", material_hash()), options)
            .unwrap();
        zip.write_all(match case {
            "bad utf8" => b"\xffat",
            "bad type" => b"Not",
            _ => b"Nat",
        })
        .unwrap();
    }
    if matches!(case, "extra material" | "duplicate material") {
        zip.start_file(format!("sha256/{}", "0".repeat(64)), options)
            .unwrap();
        zip.write_all(b"Nat").unwrap();
    }
    let mut bytes = zip.finish().unwrap().into_inner();
    if case == "duplicate material" {
        while let Some(pos) = bytes.windows(64).position(|w| w == [b'0'; 64]) {
            bytes[pos..pos + 64].copy_from_slice(material_hash().as_bytes());
        }
    }
    let pos = bytes.windows(4).position(|s| s == b"PK\x01\x02");
    match case {
        "inner crc" => {
            bytes[14] ^= 1;
            bytes[pos.unwrap() + 16] ^= 1;
        }
        "inner name" => bytes[30] ^= 1,
        "inner link" => {
            let p = pos.unwrap();
            bytes[p + 38..p + 42].copy_from_slice(&(0o120777u32 << 16).to_le_bytes());
        }
        _ => (),
    }
    bytes
}

fn read_canonical(case: &str) {
    let args: Vec<_> = env::args_os().skip(1).collect();
    assert_eq!(args.len(), 4);
    assert_eq!(args[1], "--");
    let report = Path::new(&args[2]);
    assert_eq!(args[3], "stratalint-scoped-lean-report-v2");
    assert_eq!(report.file_name().unwrap(), RAW);
    assert_eq!(fs::read_to_string(report).unwrap(), scoped_report(case));
    fs::write("reader-started", b"yes").unwrap();
    if case == "no row" {
        return;
    }
    if case == "partial" {
        print!("{}", wire(case));
        return;
    }
    if case == "two reversed" {
        println!("{}", second_wire(case));
    }
    println!("{}", wire(case));
    if multi(case) && !matches!(case, "two missing" | "two reversed") {
        println!(
            "{}",
            if case == "two duplicate" {
                wire(case)
            } else {
                second_wire(case)
            }
        );
    }
    if case == "extra row" {
        println!("{}", wire(case));
    }
    if case == "reader failure" {
        io::stdout().flush().unwrap();
        process::exit(21);
    }
    if case == "changed after row" {
        fs::write(report, "changed").unwrap();
    }
}

fn check_rows(case: &str) {
    assert_eq!(env::args().count(), 2);
    let mut lines = io::stdin().lock().lines();
    let mut read = || -> Value { serde_json::from_str(&lines.next().unwrap().unwrap()).unwrap() };
    assert_eq!(read(), json!({"utilities":utilities()}));
    let mut expected = json!([{"module":"D5.A","source_path":"D5/A.lean","source_sha256":format!("sha256:{}","0".repeat(64)),"imports":[]}]);
    if multi(case) {
        expected.as_array_mut().unwrap().push(json!({"module":"D5.B","source_path":"D5/B.lean","source_sha256":format!("sha256:{}","2".repeat(64)),"imports":["D5.A"]}));
    }
    assert_eq!(read(), expected);
    let Some(Ok(line)) = lines.next() else {
        process::exit(2)
    };
    let payload: Value = serde_json::from_str(&line).unwrap();
    assert!(payload.as_object().unwrap().len() == 3);
    assert_eq!(payload["missing_material"], false);
    assert_eq!(
        payload["row"],
        serde_json::from_str::<Value>(&wire(case)).unwrap()
    );
    assert_eq!(payload["origin"]["module"], "D5.A");
    assert_eq!(payload["origin"]["report_sha256"], origin_digest(case));
    fs::write("row-received", b"yes").unwrap();
    if payload["row"]["utility_refutation"]["claim_gid"] != "a" {
        process::exit(2);
    }
    if case == "waiting rejection" {
        println!("bad");
        io::stdout().flush().unwrap();
        let mut fds = [libc::pollfd {
            fd: 0,
            events: libc::POLLIN,
            revents: 0,
        }];
        // Limit the regression fixture even if both directions are waiting.
        // SAFETY: the single initialized descriptor stays live during poll.
        if unsafe { libc::poll(fds.as_mut_ptr(), 1, 3000) } <= 0 {
            fs::write("timed-out", "stalled").unwrap();
        }
        return;
    }
    if case == "bad row reply" {
        println!("rejected");
        return;
    }
    if case == "short reply" {
        print!("accepted");
        return;
    }
    println!("accepted");
    io::stdout().flush().unwrap();
    if multi(case) {
        let Some(Ok(line)) = lines.next() else {
            process::exit(2)
        };
        let payload: Value = serde_json::from_str(&line).unwrap();
        assert_eq!(
            payload["row"],
            serde_json::from_str::<Value>(&second_wire(case)).unwrap()
        );
        assert_eq!(payload["origin"]["module"], "D5.B");
        assert_eq!(
            payload["origin"]["report_sha256"],
            digest_row(&second_wire(case))
        );
        fs::write("second-received", b"yes").unwrap();
        if case == "two missing reply" {
            return;
        }
        if case == "two rejected" {
            println!("rejected");
            return;
        }
        println!("accepted");
        io::stdout().flush().unwrap();
    }
    assert!(lines.next().is_none());
    match case {
        "row failure" => process::exit(18),
        "row signal" => kill_process(getpid(), Signal::TERM).unwrap(),
        "extra reply" => println!("accepted"),
        _ => (),
    }
}

fn publish_cases(root: &Path, binary: &Path, guard: &File, initial: &Path) {
    let first: Value = serde_json::from_slice(&fs::read(initial.join(RESULT)).unwrap()).unwrap();
    let work = root.join("work");
    let batch = root.join("private batch/nested");
    fs::create_dir_all(&batch).unwrap();
    fs::create_dir_all(work.join("staged")).unwrap();
    let old_stage = work.join("staged").join(RAW);
    fs::write(&old_stage, b"never consume").unwrap();
    let canonical = root.join(".lake/build/stratalint").join(RAW);
    fs::create_dir_all(canonical.parent().unwrap()).unwrap();
    fs::write(&canonical, b"canonical").unwrap();
    let external = tempfile::Builder::new()
        .prefix("frozen-refresh-")
        .tempdir()
        .unwrap();
    let outside = external.path().canonicalize().unwrap();
    assert!(!outside.starts_with(root));
    let mut count = 0;
    let mut run = |label: &str, calls: &str, code: i32| {
        let (case, batch) = match label.strip_prefix("outside-") {
            Some(case) => (case, &outside),
            None => (label, &batch),
        };
        let target = |suffix: &str| batch.join(format!("report.json{suffix}"));
        fixture(root, "");
        let mut first = first.clone();
        let upper = batch.join("REPORT.JSON");
        if matches!(
            case,
            "upper leaf"
                | "registered output"
                | "optional output"
                | "excluded output"
                | "prefix existing"
                | "prefix absent"
                | "pruned directory"
        ) {
            let mut manifest = registration();
            let present = case == "registered output";
            let name = match case {
                "upper leaf" => "private batch/nested/*.JSON",
                "registered output" => "private batch/nested/report.json",
                "prefix existing" | "prefix absent" => "PRIVATE BATCH/nested/*.sha256",
                "pruned directory" => "**/report.json.sha256",
                _ => "private batch/nested/*.sha256",
            };
            manifest["config_inputs"]["include"]
                .as_array_mut()
                .unwrap()
                .push(json!({"pattern":name,"optional":!present}));
            if case == "upper leaf" {
                fs::remove_file(target("")).unwrap();
                fs::write(&upper, "original").unwrap();
                first["files"]["private batch/nested/REPORT.JSON"] = json!("0".repeat(64));
            } else if present {
                fs::write(target(""), "original").unwrap();
            } else if case == "prefix existing" {
                fs::write(target(".sha256"), "existing").unwrap();
            } else {
                if case == "pruned directory" {
                    manifest["config_inputs"]["exclude"] = json!(["private batch/*"]);
                }
                if target(".sha256").exists() {
                    fs::remove_file(target(".sha256")).unwrap();
                }
                if case == "excluded output" {
                    manifest["config_inputs"]["exclude"] =
                        json!(["private batch/nested/report.json.sha256"]);
                }
            }
            fs::write(root.join("lean-report-inputs.json"), manifest.to_string()).unwrap();
        }
        let zip = bundle(&first, case);
        fs::write(work.join(RESULT), first.to_string()).unwrap();
        fs::write(work.join(ARCHIVE), &zip).unwrap();
        let proof = target(".sha256");
        if matches!(case, "hard alias" | "link" | "absent" | "to directory") {
            if proof.exists() {
                fs::remove_file(&proof).unwrap();
            }
            match case {
                "hard alias" => fs::hard_link(&canonical, &proof).unwrap(),
                "link" => symlink(&canonical, &proof).unwrap(),
                "to directory" => fs::create_dir(&proof).unwrap(),
                _ => (),
            }
        }
        let seed = root.join(".lake/lean-report-seed-base.json");
        if case == "dangling seed" {
            assert!(!target("").exists());
            symlink("../private batch/nested/report.json", &seed).unwrap();
        }
        let before = SUFFIXES.map(|s| fs::read(target(s)).ok());
        let start = Instant::now();
        let result = Command::new(binary)
            .current_dir(root)
            .env_clear()
            .env("ROOT", root)
            .env("REPORT_CASE", case)
            .env("PUBLISH_BATCH", batch)
            .env("GIT_COMMON_DIR", "inherited git")
            .env("LEAN_PATH", "chosen")
            .env("GUARD", guard.as_raw_fd().to_string())
            .env("STRATALINT_LEAN_PRODUCER_DLL", "must not run")
            .env(
                "STRATALINT_LEAN_SCOPE_SELECTOR",
                root.join("fixed").join(SELECTOR),
            )
            .env("PATH", root.join("bad"))
            .args(["publish-scoped-report", "D5.A"])
            .arg(root.join("discovery"))
            .arg(&work)
            .arg(batch)
            .output()
            .unwrap();
        let elapsed = start.elapsed().as_micros();
        let err = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(code), "{case} {err}");
        assert!(
            result.stdout.is_empty() && !err.contains("panicked"),
            "{case} {err}"
        );
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls,
            "{case} {err}"
        );
        if matches!(case, "registered output" | "optional output") {
            assert!(err.contains("registered input"), "{err}");
        }
        assert_eq!(fs::read(&old_stage).unwrap(), b"never consume");
        if case == "dangling seed" {
            assert!(seed.is_symlink() && !seed.exists());
            fs::remove_file(&seed).unwrap();
        }
        assert_eq!(fs::read(&canonical).unwrap(), b"canonical");
        assert_eq!(fs::read(work.join(ARCHIVE)).unwrap(), zip);
        if code == 0 {
            println!("publish-{label} {elapsed} us");
            assert!(err.is_empty(), "{err}");
            let mut source = zip::ZipArchive::new(io::Cursor::new(zip)).unwrap();
            for suffix in SUFFIXES {
                let mut expected = Vec::new();
                if suffix == ".sha256" {
                    expected = format!(
                        "{:x}  report.json\n",
                        Sha256::digest(scoped_report(case).as_bytes())
                    )
                    .into_bytes();
                } else {
                    io::copy(
                        &mut source.by_name(&format!("{RAW}{suffix}")).unwrap(),
                        &mut expected,
                    )
                    .unwrap();
                }
                assert_eq!(fs::read(target(suffix)).unwrap(), expected);
            }
        } else {
            assert!(err.contains("lean-report-scoped:"), "{case} {err}");
            for (i, suffix) in SUFFIXES.iter().enumerate() {
                if case == "concurrent" && *suffix == ".sha256" {
                    assert_eq!(fs::read(target(suffix)).unwrap(), b"other");
                } else {
                    assert_eq!(fs::read(target(suffix)).ok(), before[i]);
                }
            }
        }
        if case == "upper leaf" {
            assert_eq!(fs::read(&upper).unwrap(), b"original");
            fs::remove_file(&upper).unwrap();
        }
        match case {
            "link" | "hard alias" => fs::remove_file(&proof).unwrap(),
            "to directory" => fs::remove_dir(&proof).unwrap(),
            _ => (),
        }
        assert!(fs::read_dir(batch)
            .unwrap()
            .all(|p| SUFFIXES
                .iter()
                .any(|s| p.as_ref().unwrap().path() == target(s))));
        count += 1;
    };
    run("dangling seed", "", 2);
    run("cold", "CV", 0);
    run("large row", "CV", 0);
    for case in ["hard alias", "link", "to directory"] {
        run(case, "", 2);
    }
    run("absent", "CV", 0);
    run("different recorded", "C", 2);
    for case in [
        "wrong statement",
        "staged mutation",
        "rejected attestation",
        "changed after row",
        "concurrent",
    ] {
        run(case, "CV", 2);
    }
    run("registered output", "", 2);
    run("optional output", "", 2);
    run("excluded output", "CV", 0);
    let folds = root.join("PRIVATE BATCH/nested").is_dir();
    for case in ["prefix absent", "prefix existing"] {
        if folds {
            run(case, "", 2);
        } else {
            run(case, "CV", 0);
        }
    }
    if folds {
        run("upper leaf", "", 2);
    } else {
        run("upper leaf", "CV", 0);
    }
    run("pruned directory", "CV", 0);
    run("restored", "CV", 0);
    run("outside-cold", "CV", 0);
    run("outside-large row", "CV", 0);
    run("outside-wrong statement", "CV", 2);
    run("outside-restored", "CV", 0);
    println!("publication: {count} cases passed");
}

// Use the real producer and module ZIP, with this same Rust process acting
// as the fixed installation, both supervisor calls and the Inspector.
fn produce_child(root: &Path, case: &str, calls: &mut File, path: &Path) {
    let batch = PathBuf::from(env::var_os("PUBLISH_BATCH").unwrap());
    let args: Vec<_> = env::args().skip(1).collect();
    let call = &args[0];
    assert!(!batch.join("report.json.input.attestation").exists());
    let lake = match case {
        "lake path" | "empty lake" | "lake restored" | "lake shadow" => root.join("lake bin/lake"),
        _ => root.join("lake"),
    };
    if path == root.join("runtime") || path == root.join("fixed/trureturing-compiler-publication") {
        assert_eq!(env::var_os("LAKE_BIN").unwrap(), lake);
    }
    if path == root.join("fixed/trureturing-compiler-publication") {
        assert_eq!(args, ["report-utility-workspace", "--targets", "D5.A"]);
        assert_eq!(env::var("FULL_BUILD").unwrap(), "0");
        calls.write_all(b"U").unwrap();
        if case == "workspace failed" {
            process::exit(17);
        }
        let rows = requested_utilities();
        println!(
            "{}",
            json!({"modules":["D5.A"],"utilities":{"D5/A.lean":rows[0],"D5/Z.lean":rows[1]},"scope_inputs":{"D5/A.lean":["D5.A"]}})
        );
        return;
    }
    if path == root.join("runtime") {
        assert_eq!(env::var("FULL_BUILD").unwrap(), "0");
        assert_eq!(
            &args[..7],
            [
                "--host-root",
                root.to_str().unwrap(),
                "prebuilt",
                "--",
                lake.to_str().unwrap(),
                "-d",
                root.join("tools/lean-inspector-reg").to_str().unwrap()
            ]
        );
        if args[7] == "script" {
            calls.write_all(b"D").unwrap();
            if case == "lake shadow" {
                // If another lookup ran before the build it would select this file.
                fs::copy(root.join("lake"), root.join("initially absent/lake")).unwrap();
            }
            assert_eq!(&args[7..10], ["script", "run", "leanInspector/reportScope"]);
            assert_eq!(args.len(), 12);
            let request: Value = serde_json::from_slice(&fs::read(&args[10]).unwrap()).unwrap();
            assert_eq!(request["roots"], json!(["D5.A"]));
            if case == "scope failed" {
                process::exit(29);
            }
            fs::write(&args[11], scope().to_string()).unwrap();
            return;
        }
        calls.write_all(b"B").unwrap();
        assert_eq!(&args[7..], ["build", ":moduleReports"]);
        for (key, expected) in [
            ("STRATALINT_INSPECTOR_SCOPE_FILE", scope()),
            ("STRATALINT_INSPECTOR_UTILITY_INPUT", requested_utilities()),
        ] {
            let input: Value =
                serde_json::from_slice(&fs::read(env::var_os(key).unwrap()).unwrap()).unwrap();
            assert_eq!(input, expected);
        }
        let mut activity = File::options()
            .append(true)
            .open(env::var_os(LOGS[0].0).unwrap())
            .unwrap();
        match case {
            "malformed work" => activity.write_all(b"{}\n").unwrap(),
            "malformed UTF8" => activity.write_all(b"\xff").unwrap(),
            "missing discovery" => {
                writeln!(activity, "{}", json!({"operation":"discover"})).unwrap()
            }
            "lake classified" | "reader restored" => {
                // Restore the reader with zero discoveries. The subsequent
                // retry must replace this distinct record after a fault.
                let discoveries: &[&str] = if case == "reader restored" {
                    &[]
                } else {
                    &["Helper", "D5.A", "Helper"]
                };
                for name in discoveries {
                    writeln!(
                        activity,
                        "{}",
                        json!({"operation":"discover","module":name})
                    )
                    .unwrap();
                }
                writeln!(
                    activity,
                    "{}",
                    json!({"operation":"extract","module":"D5.A"})
                )
                .unwrap();
            }
            "missing name" => writeln!(activity, "{}", json!({"operation":"extract"})).unwrap(),
            "warm" => (),
            _ => {
                for op in ["discover", "extract", "extract"] {
                    write!(activity, "{}\r\n", json!({"operation":op,"module":"D5.A"})).unwrap();
                }
            }
        }
        if case == "build failed" {
            println!("first stream");
            eprintln!("second stream");
            process::exit(31);
        }
        if case == "build signal" {
            kill_process(getpid(), Signal::TERM).unwrap();
        }
        if case == "bad output" {
            io::stdout().write_all(b"\xff").unwrap();
        }
        if case != "warm" {
            println!("✔ [1/9] (Optional) Built pkg/D5.A:lean (12ms)\r\n✔ [2/9] Built D5.A");
            println!(
                "✔ [3/9] Built Unknown\n✔ [3/9] Built Other:exe\n✔ [3/9] Built Other and more"
            );
            println!("✔ [4/9] Replayed Other\n✔ [5/9] Built Linked\n✔ [6/9] Built Hidden");
            eprintln!("✔ [7/9] Built app\r✔ [8/9] Built pkg/Helper:lean\n✔ [9/9] Built D5.A");
        }
        if case == "module missing" {
            fs::remove_file(".lake/build/lean-inspector/modules/D5.A.zip").unwrap();
        }
        return;
    }
    assert_eq!(path, root.join("fixed").join(SELECTOR));
    match call.as_str() {
        "--capture-inputs" => {
            let second = fs::read("calls").unwrap().contains(&b'B');
            calls.write_all(b"C").unwrap();
            capture(root, case, second);
        }
        "--write-scoped-sidecars" => {
            calls.write_all(b"S").unwrap();
            let data: Value = serde_json::from_reader(io::stdin()).unwrap();
            assert_eq!(args[1], "--");
            assert_eq!(
                data["module_origins"]["D5.A"]["report_sha256"],
                origin_digest(case)
            );
            let mut zip =
                zip::ZipArchive::new(io::Cursor::new(bundle(&data["inputs"], case))).unwrap();
            for suffix in [".sha256", ".input.attestation", ".provenance.json"] {
                let mut member = zip.by_name(&format!("{RAW}{suffix}")).unwrap();
                io::copy(
                    &mut member,
                    &mut File::create_new(format!("{}{suffix}", args[2])).unwrap(),
                )
                .unwrap();
            }
            if case == "sidecar failed" {
                process::exit(15);
            }
            println!("written");
        }
        "--verify-captured-inputs" => {
            calls.write_all(b"V").unwrap();
            let data: Value = serde_json::from_reader(io::stdin()).unwrap();
            assert_eq!(data["expected"], data["current"]);
            assert_eq!(data["inputs"], data["current"]);
            assert_eq!(fs::read_to_string(&args[2]).unwrap(), scoped_report(case));
            if case == "rejected attestation" {
                process::exit(2);
            }
            println!("accepted");
        }
        "--read-canonical-report" => read_canonical(case),
        "--verify-captured-rows" => check_rows(case),
        _ => {
            calls.write_all(b"A").unwrap();
            assert_eq!(args.len(), 2);
            let ids: Value = serde_json::from_slice(&fs::read(&args[0]).unwrap()).unwrap();
            assert_eq!(ids[0]["module"], "D5.A");
            let rows: Vec<_> = io::stdin().lock().lines().map(Result::unwrap).collect();
            assert_eq!(rows, [wire(case)]);
            fs::write(&args[1], scoped_report(case)).unwrap();
        }
    }
}

fn produce_module(root: &Path, case: &str) {
    use zip::{write::SimpleFileOptions, CompressionMethod, ZipWriter};
    let file = root.join(".lake/build/lean-inspector/modules/D5.A.zip");
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    let mut zip = ZipWriter::new(File::create(file).unwrap());
    let mut member = |suffix: &str, data: &[u8]| {
        zip.start_file(
            format!("{RAW}{suffix}"),
            SimpleFileOptions::default().compression_method(CompressionMethod::Stored),
        )
        .unwrap();
        zip.write_all(data).unwrap();
    };
    member(
        "",
        format!(
            "{{\"modules\": [{}], \"schema\": \"stratalint-raw-lean-report-v4\"}}\n",
            wire(case)
        )
        .as_bytes(),
    );
    let origin = json!({"module":"D5.A","report_sha256":origin_digest(case),"producer_sources_sha256":"b".repeat(64),"inspector_executable_sha256":"c".repeat(64),"input_projection":{"module":"D5.A","schema":"stratalint-judge-input-projection-v1","inputs":[]}});
    member(".provenance.json", origin.to_string().as_bytes());
    member(".materials.zip", &material_zip(case));
    zip.finish().unwrap();
}

// The previous report and all of its receipts belong to the caller.
// The driver's diagnostic request has no authority to withdraw them.
fn check_overrides(root: &Path, binary: &Path) {
    use std::os::unix::ffi::OsStrExt;
    fixture(root, "");
    let temp = tempfile::Builder::new()
        .prefix("driver check ")
        .tempdir()
        .unwrap();
    let batch = temp.path().canonicalize().unwrap();
    let seal = batch.join("report.json.input.attestation");
    fs::write(&seal, b"previous seal").unwrap();
    let output = batch.join("report.json");
    fs::write(&output, b"previous output").unwrap();
    let error = "STRATALINT_SCOPED_REPORT_DRIVER must be lake or direct";
    let check = |value: Option<&[u8]>, roots: &str, expected: &str| {
        let mut c = Command::new(binary);
        c.current_dir(root)
            .env_clear()
            .env("PATH", root.join("no executables"))
            .env(
                "STRATALINT_REPORT_FACT_SELECTION",
                root.join("absent facts"),
            )
            .env(
                "STRATALINT_LEAN_REPORT_LOG_DIR",
                batch.join("must not exist"),
            )
            .args(["check-scoped-driver", roots])
            .arg(&batch);
        if let Some(raw) = value {
            c.env(
                "STRATALINT_SCOPED_REPORT_DRIVER",
                std::ffi::OsStr::from_bytes(raw),
            );
        }
        let start = Instant::now();
        let result = c.output().unwrap();
        let stderr = String::from_utf8(result.stderr).unwrap();
        assert_eq!(
            result.status.code(),
            Some(if expected.is_empty() { 0 } else { 2 }),
            "{stderr}"
        );
        if expected.is_empty() {
            assert!(stderr.is_empty(), "{stderr}");
        } else if expected == error {
            assert_eq!(stderr, format!("lean-report-scoped: {error}\n"));
        } else {
            assert!(
                stderr.starts_with("lean-report-scoped: ") && stderr.contains(expected),
                "{stderr}"
            );
        }
        assert!(result.stdout.is_empty());
        assert_eq!(fs::read(&seal).unwrap(), b"previous seal");
        assert_eq!(fs::read(&output).unwrap(), b"previous output");
        assert_eq!(
            fs::read_dir(&batch).unwrap().count(),
            if seal.is_symlink() { 3 } else { 2 }
        );
        assert!(fs::read(root.join("calls")).unwrap().is_empty());
        println!(
            "driver check {value:?} {roots} {} us",
            start.elapsed().as_micros()
        );
    };
    for raw in [b"".as_slice(), b" ", b"Lake", b"direct ", b"lake\xff"] {
        check(Some(raw), "D5.A D5.A", error);
    }
    check(Some(b""), "Unknown", "registered report modules");
    // Keep both the link and its target inside the private directory.
    let held = batch.join("held");
    fs::rename(&seal, &held).unwrap();
    symlink(&held, &seal).unwrap();
    check(Some(b""), "???", "invalid scope roots");
    check(Some(b""), "Unknown", "regular report destination");
    fs::remove_file(&seal).unwrap();
    fs::rename(&held, &seal).unwrap();
    for driver in [None, Some(b"direct".as_slice()), Some(b"lake")] {
        check(driver, "D5.A", "");
    }
}

fn produce_cases(root: &Path, binary: &Path, guard: &File) {
    check_overrides(root, binary);
    let temp = tempfile::Builder::new()
        .prefix("frozen-refresh-")
        .tempdir()
        .unwrap();
    let batch = temp.path().canonicalize().unwrap();
    let output = batch.join("report.json");
    let default_logs = batch.join("report.json.logs");
    let seal = batch.join("report.json.input.attestation");
    fs::copy(
        env::current_exe().unwrap(),
        root.join("fixed/trureturing-compiler-publication"),
    )
    .unwrap();
    let build = root.join(".lake/build");
    for path in [
        "lib/lean/D5/A.olean",
        "lib/lean/Helper.olean",
        "lib/lean/Other.olean",
        "bin/app",
        "lib/lean/Hidden.olean.trace",
        "other/lib/lean/Skip.olean",
    ] {
        let path = build.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, "").unwrap();
    }
    fs::create_dir_all(root.join("external/lib/lean")).unwrap();
    fs::write(root.join("external/lib/lean/Linked.olean"), "").unwrap();
    symlink(root.join("external"), build.join("foreign")).unwrap();
    for dir in [
        "not executable",
        "lake bin",
        "initially absent",
        "other bin",
    ] {
        fs::create_dir_all(root.join(dir)).unwrap();
    }
    fs::write(root.join("not executable/lake"), "no exec").unwrap();
    symlink(root.join("lake"), root.join("lake bin/lake")).unwrap();
    fs::copy(root.join("lake"), root.join("other bin/lake")).unwrap();
    let search = env::join_paths(
        [
            "not executable",
            "initially absent",
            "lake bin",
            "other bin",
        ]
        .map(|d| root.join(d)),
    )
    .unwrap();
    let mut count = 0;
    let mut run = |case: &str, calls: &str, code: i32| {
        fixture(root, "");
        produce_module(root, case);
        let old = fs::read(&output).ok();
        let location = match case {
            "absolute logs" => root.join("other logs"),
            "seal directory" => seal.join("nested"),
            "batch directory" => {
                symlink(&batch, root.join("batch-link")).unwrap();
                root.join("batch-link/report.json.input.attestation")
            }
            "relative logs" => PathBuf::from("custom/logs"),
            "glob directory" | "existing glob directory" => root.join("inputs/run.txt"),
            "optional file directory" => root.join("inputs/optional.txt"),
            "glob root" | "glob ancestor" | "glob sibling" => root.join("inputs/summary"),
            "registered logs" | "registered summary" => PathBuf::from("inputs/logs"),
            _ => PathBuf::new(),
        };
        let logs = if location.as_os_str().is_empty() {
            default_logs.clone()
        } else {
            root.join(&location)
        };
        let pattern = match case {
            "optional file directory" => Some("inputs/optional.txt"),
            "glob root" => Some("inputs/summary/work.json/*.txt"),
            "glob ancestor" => Some("inputs/summary/work.json/nested/*.txt"),
            "glob sibling" => Some("inputs/summary/work.json.old/*.txt"),
            _ => None,
        };
        if let Some(pattern) = pattern {
            let mut manifest = registration();
            manifest["config_inputs"]["include"]
                .as_array_mut()
                .unwrap()
                .push(json!({"pattern":pattern,"optional":true}));
            fs::write(root.join("lean-report-inputs.json"), manifest.to_string()).unwrap();
        }
        let registered = match case {
            "registered logs" => Some("scope.exit.log"),
            "registered summary" => Some("work.json"),
            _ => None,
        };
        if let Some(name) = registered {
            let mut manifest = registration();
            manifest["config_inputs"]["include"]
                .as_array_mut()
                .unwrap()
                .push(json!({"pattern":format!("inputs/logs/{name}"),"optional":false}));
            fs::write(root.join("lean-report-inputs.json"), manifest.to_string()).unwrap();
            fs::create_dir_all(&logs).unwrap();
            fs::write(logs.join(name), "original").unwrap();
        }
        if case == "bad log directory" {
            fs::rename(&logs, root.join("earlier-logs")).unwrap();
            fs::write(&logs, "owned").unwrap();
        }
        let prior_summary = fs::read(logs.join("work.json")).ok();
        let activity = match case {
            "relative activity" => PathBuf::from("producer.jsonl"),
            "absolute activity" => root.join("producer.jsonl"),
            "input activity" => root.join("inputs/config.txt"),
            "linked activity" => {
                fs::hard_link(root.join("inputs/config.txt"), root.join("link.jsonl")).unwrap();
                root.join("link.jsonl")
            }
            "aliased activity" => {
                symlink(root.join("inputs"), root.join("configuration")).unwrap();
                root.join("configuration/config.txt")
            }
            "phase activity" => logs.join("report.exit.log"),
            "batch activity" => output.clone(),
            "seal activity" => seal.clone(),
            _ => PathBuf::new(),
        };
        if case == "phase activity" {
            fs::write(&activity, b"prior phase").unwrap();
        }
        if case == "blocked work log" {
            fs::remove_file(logs.join("module-work.jsonl")).unwrap();
            fs::create_dir(logs.join("module-work.jsonl")).unwrap();
        }
        if case == "relative activity" {
            fs::write(root.join(&activity), b"prior\n").unwrap();
        }
        fs::write(&seal, b"previous seal").unwrap();
        if case == "summary blocked" {
            fs::remove_file(logs.join("work.json")).unwrap();
            fs::create_dir(logs.join("work.json")).unwrap();
        }
        let start = Instant::now();
        let mut cmd = Command::new(binary);
        cmd.current_dir(root)
            .env_clear()
            .env("PATH", root.join("bad"))
            .env("ROOT", root)
            .env("REPORT_CASE", case)
            .env("PRODUCE_TEST", "1")
            .env("STRATALINT_INSPECTOR_ACTIVITY", &activity)
            .env("STRATALINT_LEAN_REPORT_LOG_DIR", &location)
            .env("PUBLISH_BATCH", &batch)
            .env("GIT_COMMON_DIR", "inherited git")
            .env("LEAN_PATH", "chosen")
            .env("GUARD", guard.as_raw_fd().to_string())
            .env("STRATALINT_LEAN_PRODUCER_DLL", "must not run")
            .env(
                "STRATALINT_LEAN_SCOPE_SELECTOR",
                root.join("fixed").join(SELECTOR),
            )
            .env("TRURETURING_FROZEN_RUNTIME", root.join("runtime"))
            .env("LAKE_BIN", root.join("lake"))
            .args([
                "produce-scoped-report",
                if case == "bad root" {
                    "Unknown"
                } else {
                    "D5.A D5.A"
                },
            ])
            .arg(&batch);
        match case {
            "lake path" | "lake restored" | "lake shadow" => {
                cmd.env_remove("LAKE_BIN").env("PATH", &search);
            }
            "empty lake" => {
                cmd.env("LAKE_BIN", "").env("PATH", &search);
            }
            "explicit lake" => {
                cmd.env("PATH", &search);
            }
            "reader missing" | "reader redirected" | "reader restored" | "lake classified"
            | "missing discovery" => {
                cmd.env("STRATALINT_SCOPED_REPORT_DRIVER", "lake").env(
                    "STRATALINT_REPORT_FACT_SELECTION",
                    root.join("no such manifest"),
                );
            }
            "invalid lake" => {
                cmd.env("LAKE_BIN", root.join("not executable/lake"))
                    .env("PATH", &search);
            }
            "relative lake" => {
                cmd.env("LAKE_BIN", "lake").env("PATH", &search);
            }
            "missing lake" | "bad root" => {
                cmd.env_remove("LAKE_BIN")
                    .env("PATH", root.join("not executable"));
            }
            "relative path" => {
                cmd.env_remove("LAKE_BIN").env(
                    "PATH",
                    env::join_paths([PathBuf::from("other bin"), root.join("lake bin")]).unwrap(),
                );
            }
            _ => (),
        }
        let result = cmd.output().unwrap();
        let us = start.elapsed().as_micros();
        let stderr = String::from_utf8(result.stderr).unwrap();
        let stdout = String::from_utf8(result.stdout).unwrap();
        assert_eq!(
            result.status.code(),
            Some(code),
            "{case}: {stderr} {stdout}"
        );
        assert!(!stderr.contains("panicked"), "{case}: {stderr}");
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls,
            "{case}: {stderr}"
        );
        assert!(fs::read_dir(&batch).unwrap().all(|e| {
            let name = e.unwrap().file_name();
            name.to_str().unwrap().starts_with("report.json")
        }));
        if code == 0 {
            let expected = if matches!(case, "lake classified" | "reader restored") {
                let classes: &[&str] = if case == "reader restored" {
                    &[]
                } else {
                    &["D5.A", "Helper"]
                };
                json!({"classified_module_names":classes,"classified_modules":classes.len(),
                    "compile_observation":"lake-build-captions",
                    "compiled_module_names":["D5.A","Helper","app"],"compiled_modules":3,
                    "extracted_module_names":["D5.A"],"extracted_modules":1,"selected_modules":1})
            } else if case == "warm" {
                json!({"compiled_module_names":[],"compiled_modules":0,"extracted_module_names":[],"extracted_modules":0,"selected_modules":1})
            } else {
                json!({"compiled_module_names":["D5.A","Helper","app"],"compiled_modules":3,"extracted_module_names":["D5.A"],"extracted_modules":1,"selected_modules":1})
            };
            let summary = expected
                .to_string()
                .replace("\":", "\": ")
                .replace(',', ", ")
                + "\n";
            assert_eq!(fs::read_to_string(logs.join("work.json")).unwrap(), summary);
            let report = scoped_report(case);
            assert_eq!(fs::read_to_string(&output).unwrap(), report);
            let digest = format!("{:x}", Sha256::digest(report.as_bytes()));
            assert_eq!(
                stdout,
                format!("LEAN_INSPECTOR_AGGREGATE modules=1 declarations=2\nLEAN_INSPECTOR_SCOPED_WORK {summary}SCOPED_LEAN_REPORT path={} sha256={digest}\n", output.display())
            );
            if !activity.as_os_str().is_empty() {
                let rows = if case == "relative activity" { 1 } else { 2 };
                let record = "{\"kind\": \"aggregate\", \"count\": 1}\n";
                assert_eq!(
                    fs::read_to_string(root.join(&activity)).unwrap(),
                    format!("prior\n{}", record.repeat(rows))
                );
            }
            assert!(fs::read(logs.join("native-work.jsonl")).unwrap().is_empty());
            assert_eq!(
                fs::read_to_string(batch.join("report.json.sha256")).unwrap(),
                format!("{digest}  report.json\n")
            );
            let log_names: Vec<_> = fs::read_dir(&logs)
                .unwrap()
                .map(|e| e.unwrap().file_name())
                .collect();
            assert_eq!(log_names.len(), 14, "{case}: {log_names:?}");
            assert_eq!(fs::read(logs.join("report.exit.log")).unwrap(), b"0\n");
            assert_ne!(fs::read(&seal).unwrap(), b"previous seal");
            println!("produce-{case} {us} us");
        } else {
            assert!(
                !stdout.contains("SCOPED_WORK") && !stdout.contains("SCOPED_LEAN_REPORT"),
                "{stdout}"
            );
            if matches!(
                case,
                "missing lake" | "relative lake" | "invalid lake" | "relative path"
            ) {
                assert!(stderr.contains("LAKE_BIN"), "{case}: {stderr}");
            }
            if case == "bad root" {
                assert!(stderr.contains("registered report modules"), "{stderr}");
                assert_eq!(fs::read(&seal).unwrap(), b"previous seal");
            } else if matches!(
                case,
                "malformed work"
                    | "malformed UTF8"
                    | "missing name"
                    | "missing discovery"
                    | "bad output"
                    | "summary blocked"
                    | "registered summary"
                    | "glob root"
                    | "glob ancestor"
            ) {
                assert_ne!(fs::read(&seal).unwrap(), b"previous seal");
            } else {
                assert!(!seal.exists(), "{case}");
                assert_eq!(fs::read(&output).ok(), old);
            }
            if let Some(name) = registered {
                assert_eq!(fs::read(logs.join(name)).unwrap(), b"original");
                assert!(stderr.contains("registered input"), "{stderr}");
            }
            if case == "bad log directory" {
                assert_eq!(fs::read(&logs).unwrap(), b"owned");
                fs::remove_file(&logs).unwrap();
                fs::rename(root.join("earlier-logs"), &logs).unwrap();
            } else if case != "summary blocked" {
                assert_eq!(
                    fs::read(logs.join("work.json")).ok(),
                    prior_summary,
                    "{case}"
                );
            }
            if case == "build failed" {
                assert!(stderr.contains("first stream\nsecond stream\n"));
                assert_eq!(fs::read(logs.join("report.exit.log")).unwrap(), b"31\n");
            }
        }
        assert_eq!(
            fs::read(root.join("inputs/config.txt")).unwrap(),
            b"original"
        );
        if case == "phase activity" {
            assert_eq!(
                fs::read(logs.join("report.exit.log")).unwrap(),
                b"prior phase"
            );
        }
        if case == "optional file directory" {
            assert!(!logs.exists());
        }
        if case == "blocked work log" {
            fs::remove_dir(logs.join("module-work.jsonl")).unwrap();
        }
        if case == "summary blocked" {
            fs::remove_dir(logs.join("work.json")).unwrap();
        }
        count += 1;
    };
    let all = "UDCBCASCV";
    run("cold", all, 0);
    run("warm", all, 0);
    run("bad root", "", 2);
    run("lake path", all, 0);
    run("empty lake", all, 0);
    run("explicit lake", all, 0);
    let reader = root.join("fixed/trureturing-compiler-publication");
    let alias = root.join("bad/trureturing-compiler-publication");
    fs::rename(&reader, &alias).unwrap();
    run("reader missing", "", 2);
    symlink(&alias, &reader).unwrap();
    run("reader redirected", "", 2);
    fs::remove_file(&reader).unwrap();
    fs::rename(&alias, &reader).unwrap();
    run("reader restored", all, 0);
    run("missing discovery", all, 2);
    run("lake classified", all, 0);
    for case in [
        "invalid lake",
        "relative lake",
        "missing lake",
        "relative path",
    ] {
        run(case, "", 2);
    }
    run("lake restored", all, 0);
    run("lake shadow", all, 0);
    run("bad log directory", "UD", 2);
    run("blocked work log", "UDC", 2);
    run("registered logs", "UD", 2);
    run("registered summary", all, 2);
    run("relative activity", all, 0);
    run("absolute activity", all, 0);
    for case in [
        "input activity",
        "aliased activity",
        "linked activity",
        "phase activity",
        "batch activity",
        "seal activity",
    ] {
        run(case, "UD", 2);
    }
    run("seal directory", "UD", 2);
    run("batch directory", "UD", 2);
    run("glob directory", all, 0);
    run("existing glob directory", all, 0);
    run("optional file directory", "UD", 2);
    run("glob root", all, 2);
    run("glob ancestor", all, 2);
    run("glob sibling", all, 0);
    run("relative logs", all, 0);
    run("absolute logs", all, 0);
    run("workspace failed", "U", 17);
    run("scope failed", "UD", 29);
    run("early failure", "UDC", 2);
    run("build failed", "UDCB", 31);
    run("build signal", "UDCB", 1);
    run("late failure", "UDCBC", 2);
    run("module missing", "UDCBC", 2);
    run("sidecar failed", "UDCBCAS", 2);
    for case in [
        "wrong statement",
        "rejected attestation",
        "malformed work",
        "malformed UTF8",
        "missing name",
        "bad output",
        "summary blocked",
    ] {
        run(case, all, 2);
    }
    run("restored", all, 0);
    println!("production: {count} cases passed");
}
