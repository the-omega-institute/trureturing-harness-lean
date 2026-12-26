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
    if multi(case) {
        fs::write(root.join("D5/B.lean"), "second").unwrap();
    }
    let mut manifest = registration();
    if case == "no execution" {
        manifest.as_object_mut().unwrap().remove("report_execution");
    }
    fs::write(root.join("lean-report-inputs.json"), manifest.to_string()).unwrap();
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
    let config = if case == "registered summary" {
        json!([
            "inputs/config.txt",
            "inputs/logs/work.json",
            "lean-toolchain"
        ])
    } else {
        json!(["inputs/config.txt", "lean-toolchain"])
    };
    assert_eq!(
        data,
        json!({
           "scope": selected(case), "utilities": requested_utilities(), "execution": execution(),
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
    let mut value = json!({"schema":"stratalint-scoped-lean-report-v2","report_format":"stratalint-raw-lean-report-v4","scope":selected(case),"utilities":utilities(),"files":files,
        "execution":{"platform":native_platform(),"tools":["lake","lean"],"toolchain":"lean-toolchain","environment":{"LEAN_PATH":"chosen","LEAN_SRC_PATH":"","LEAN_SYSROOT":"","ELAN_TOOLCHAIN":"","LEAN_OPTS":""}}});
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
    produce_child(&root, case, &mut calls, &path);
}

fn main() {
    if let Ok(case) = env::var("REPORT_CASE") {
        return child(&case);
    }
    let exe = env::var_os("REPORT_PREPARE_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-report-prepare").into());
    let binary = fs::canonicalize(exe).unwrap();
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
    produce_cases(&root, &binary, &guard);
}

const RAW: &str = "raw-lean-report.json";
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
        "unsorted" => data["declarations"].as_array_mut().unwrap().reverse(),
        "bad kind" => data["declarations"][0]["kind"] = json!("unknown"),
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
    if case == "extra material" {
        zip.start_file(format!("sha256/{}", "0".repeat(64)), options)
            .unwrap();
        zip.write_all(b"Nat").unwrap();
    }
    let mut bytes = zip.finish().unwrap().into_inner();
    let pos = bytes.windows(4).position(|s| s == b"PK\x01\x02");
    match case {
        "inner crc" => {
            bytes[14] ^= 1;
            bytes[pos.unwrap() + 16] ^= 1;
        }
        "inner name" => bytes[30] ^= 1,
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
            let mut selected = selected(case);
            if case == "scope mismatch" {
                selected["roots"] = json!(["D5.Unknown"]);
            }
            fs::write(&args[11], selected.to_string()).unwrap();
            return;
        }
        calls.write_all(b"B").unwrap();
        assert_eq!(&args[7..], ["build", ":moduleReports"]);
        for (key, expected) in [
            ("STRATALINT_INSPECTOR_SCOPE_FILE", selected(case)),
            ("STRATALINT_INSPECTOR_UTILITY_INPUT", requested_utilities()),
        ] {
            let input: Value =
                serde_json::from_slice(&fs::read(env::var_os(key).unwrap()).unwrap()).unwrap();
            assert_eq!(input, expected);
        }
        let mut activity = File::options()
            .append(true)
            .open(env::var_os("STRATALINT_INSPECTOR_MODULE_WORK").unwrap())
            .unwrap();
        match case {
            "malformed work" => activity.write_all(b"{}\n").unwrap(),
            "malformed UTF8" => activity.write_all(b"\xff").unwrap(),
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
            let mut record = json!({"schema":"stratalint-scoped-lean-report-provenance-v1","report_sha256":"f".repeat(64),"inputs":data["inputs"],"module_origins":data["module_origins"]});
            match case {
                "wrong origin" => {
                    record["module_origins"]["D5.A"]["report_sha256"] = json!("0".repeat(64))
                }
                "different recorded" => {
                    record["inputs"]["files"]["D5/A.lean"] = json!("e".repeat(64))
                }
                "missing origin" => record["module_origins"] = json!({}),
                "malformed hash" => record["report_sha256"] = json!("invalid"),
                _ => (),
            }
            for (suffix, bytes) in [
                (".sha256", b"private.sha256".to_vec()),
                (".input.attestation", b"private.input.attestation".to_vec()),
                (".provenance.json", serde_json::to_vec(&record).unwrap()),
            ] {
                File::create_new(format!("{}{suffix}", args[2]))
                    .unwrap()
                    .write_all(&bytes)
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
            if multi(case) {
                assert_eq!(ids[1]["module"], "D5.B");
                assert_eq!(rows, [wire(case), second_wire(case)]);
            } else {
                assert_eq!(rows, [wire(case)]);
            }
            fs::write(&args[1], scoped_report(case)).unwrap();
        }
    }
}

fn produce_module(root: &Path, case: &str, name: &str, row: String) {
    use zip::{write::SimpleFileOptions, CompressionMethod, ZipWriter};
    let file = root
        .join(".lake/build/lean-inspector/modules")
        .join(format!("{name}.zip"));
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    let mut zip = ZipWriter::new(File::create(&file).unwrap());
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
        format!("{{\"modules\": [{row}], \"schema\": \"stratalint-raw-lean-report-v4\"}}\n")
            .as_bytes(),
    );
    let origin = json!({"module":name,"report_sha256":digest_row(&row),"producer_sources_sha256":"b".repeat(64),"inspector_executable_sha256":"c".repeat(64),"input_projection":{"module":name,"schema":"stratalint-judge-input-projection-v1","inputs":[]}});
    member(".provenance.json", origin.to_string().as_bytes());
    member(".materials.zip", &material_zip(case));
    drop(zip.finish().unwrap());
    if case == "module crc" {
        let mut bytes = fs::read(&file).unwrap();
        let end = bytes.len() - 22;
        let offset = u32::from_le_bytes(bytes[end + 16..end + 20].try_into().unwrap()) as usize;
        assert_eq!(&bytes[offset..offset + 4], b"PK\x01\x02");
        bytes[14] ^= 1;
        bytes[offset + 16] ^= 1;
        fs::write(file, bytes).unwrap();
    }
}

fn produce_cases(root: &Path, binary: &Path, guard: &File) {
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
        let markers =
            ["reader-started", "row-received", "second-received"].map(|name| root.join(name));
        for marker in &markers {
            if marker.exists() {
                fs::remove_file(marker).unwrap();
            }
        }
        fixture(root, case);
        produce_module(root, case, "D5.A", wire(case));
        if multi(case) {
            produce_module(root, case, "D5.B", second_wire(case));
        }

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
        if multi(case) {
            let received = match case {
                "two reversed" => [true, false, false],
                "two missing" | "two duplicate" | "two wrong statement" => [true, true, false],
                _ => [true, true, true],
            };
            assert_eq!(markers.map(|p| p.is_file()), received, "{case}");
        }
        if code == 0 {
            let modules = if multi(case) { 2 } else { 1 };
            let declarations = modules + 1;
            let expected = if case == "warm" {
                json!({"compiled_module_names":[],"compiled_modules":0,"extracted_module_names":[],"extracted_modules":0,"selected_modules":1})
            } else {
                json!({"compiled_module_names":["D5.A","Helper","app"],"compiled_modules":3,"extracted_module_names":["D5.A"],"extracted_modules":1,"selected_modules":modules})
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
                format!("LEAN_INSPECTOR_AGGREGATE modules={modules} declarations={declarations}\nLEAN_INSPECTOR_SCOPED_WORK {summary}SCOPED_LEAN_REPORT path={} sha256={digest}\n", output.display())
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
            assert_eq!(fs::read(&seal).unwrap(), b"private.input.attestation");
            let provenance: Value = serde_json::from_slice(
                &fs::read(batch.join("report.json.provenance.json")).unwrap(),
            )
            .unwrap();
            assert_eq!(provenance["inputs"]["scope"], selected(case));
            let origins = provenance["module_origins"].as_object().unwrap();
            assert_eq!(origins.len(), modules);
            assert_eq!(origins["D5.A"]["report_sha256"], origin_digest(case));
            if multi(case) {
                assert_eq!(
                    origins["D5.B"]["report_sha256"],
                    digest_row(&second_wire(case))
                );
            }
            let mut archive =
                zip::ZipArchive::new(File::open(batch.join("report.json.materials.zip")).unwrap())
                    .unwrap();
            assert_eq!(archive.len(), 1);
            let mut body = String::new();
            io::Read::read_to_string(
                &mut archive
                    .by_name(&format!("sha256/{}", material_hash()))
                    .unwrap(),
                &mut body,
            )
            .unwrap();
            assert_eq!(body, "Nat");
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
    run("scope mismatch", "UD", 2);
    for case in [
        "wrong scope",
        "wrong platform",
        "bad digest",
        "missing utilities",
        "wrong type",
        "missing key",
        "missing data",
        "malformed",
        "duplicate",
        "missing config",
        "swapped path",
        "alien utility",
        "empty files",
        "upper digest",
    ] {
        run(case, "UDC", 2);
    }
    for case in [
        "module missing",
        "module crc",
        "changed execution",
        "wrong name",
    ] {
        run(case, "UDCBC", 2);
    }
    for case in ["different recorded", "missing origin", "malformed hash"] {
        run(case, "UDCBCASC", 2);
    }
    run("sidecar failed", "UDCBCAS", 2);
    run("wrong origin", all, 2);
    for case in [
        "wrong statement",
        "bad type",
        "inner crc",
        "bad utf8",
        "extra material",
        "missing material",
        "wrong utility",
        "wrong import",
        "bad row reply",
        "changed after row",
        "row failure",
        "row signal",
        "extra reply",
        "short reply",
        "no row",
        "partial",
        "extra row",
        "rejected attestation",
        "malformed work",
        "malformed UTF8",
        "missing name",
        "bad output",
        "summary blocked",
    ] {
        run(case, all, 2);
    }
    run("no execution", "UD", 2);
    run("inner name", "UDCBC", 2);
    for case in [
        "reader failure",
        "wrong source",
        "bad template",
        "waiting rejection",
        "unsorted",
        "bad kind",
    ] {
        run(case, all, 2);
    }
    assert!(!root.join("timed-out").exists());
    run("two modules", all, 0);
    for case in [
        "two missing",
        "two duplicate",
        "two reversed",
        "two wrong statement",
        "two rejected",
        "two missing reply",
    ] {
        run(case, all, 2);
    }
    fs::remove_file(root.join("D5/B.lean")).unwrap();
    run("restored", all, 0);
    println!("production: {count} cases passed");
}
