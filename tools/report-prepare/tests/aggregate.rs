#![cfg(not(verus_keep_ghost))]
//! Private ZIP fixtures and a stand-in for the installed Inspector.
use flate2::{write::DeflateEncoder, Compression};
use rawzip::{CompressionMethod as Method, DataDescriptorOutput, ZipArchiveWriter};
use serde_json::{json, Value};
use std::env;
use std::fs::{self, File};
use std::io::{self, Cursor, Read, Write};
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::{self, Command};
use std::time::Instant;
use zip::{write::SimpleFileOptions, CompressionMethod, ZipArchive, ZipWriter};

const RAW: &str = "raw-lean-report.json";
const MAT: &str = "raw-lean-report.json.materials.zip";
const PROV: &str = "raw-lean-report.json.provenance.json";
const MODULES: &str = ".lake/build/lean-inspector/modules";
const TOOL: &str = "trureturing-scoped-report";
const HUGE: u64 = 5386374029;
fn identity(name: &str) -> Value {
    json!({"module":name,"source_path":format!("{name}.lean"),"imports":[],"source_sha256":format!("sha256:{}","a".repeat(64))})
}
fn observed() -> Value {
    let rows = ["A", "B"].map(|name| {
        let mut v = identity(name);
        v.as_object_mut().unwrap().remove("source_sha256");
        v
    });
    json!({"scope":{"roots":["A"],"modules":rows,"dependencies":rows},"files":{"A.lean":"a".repeat(64),"B.lean":"a".repeat(64)},"schema":"stratalint-scoped-lean-report-v2","report_format":"stratalint-raw-lean-report-v4","utilities":[],"execution":{}})
}
fn origin(name: &str) -> Value {
    json!({"module":name,"report_sha256":"0".repeat(64),"producer_sources_sha256":"c".repeat(64),"inspector_executable_sha256":"d".repeat(64),
        "input_projection":{"schema":"stratalint-judge-input-projection-v1","module":name,"inputs":[]}})
}
fn compressed(first: bool) -> Vec<u8> {
    let mut stream = DeflateEncoder::new(
        vec![],
        if first {
            Compression::none()
        } else {
            Compression::best()
        },
    );
    stream.write_all(b"hello").unwrap();
    stream.finish().unwrap()
}
fn nested(name: &str, case: &str) -> Vec<u8> {
    let first = name == "A";
    let mut writer = ZipArchiveWriter::new(vec![]);
    for key in if first {
        &["b", "a"][..]
    } else {
        &["a", "c"][..]
    } {
        let address = format!("sha256/{}", key.repeat(64));
        let mut method = Method::DEFLATE;
        if case == "stored" && *key == "c" {
            method = Method::STORE;
        }
        let (mut member, _) = writer
            .new_file(address.as_str())
            .compression_method(method)
            .unix_permissions(0o100644)
            .start()
            .unwrap();
        member.write_all(&compressed(first)).unwrap();
        let crc = if case == "crc" && !first {
            0
        } else {
            0x3610a686
        };
        let size = if case == "size" && !first {
            6
        } else if case == "zip64" && *key == "c" {
            HUGE
        } else {
            5
        };
        member.finish(DataDescriptorOutput::new(crc, size)).unwrap();
    }
    writer.finish().unwrap()
}
fn module(root: &Path, name: &str, case: &str) {
    let path = root.join(MODULES).join(format!("{name}.zip"));
    let mut row = identity(name);
    row["declarations"] = json!([{"note":"文😀"}]);
    let mut source = origin(name);
    let mut archive = ZipWriter::new(Cursor::new(Vec::new()));
    let options = SimpleFileOptions::default().compression_method(CompressionMethod::Stored);
    let mut materials = nested(name, case);
    if name == "B" {
        match case {
            "missing" => {
                fs::remove_file(path).unwrap();
                return;
            }
            "other" => row["module"] = json!("C"),
            "imports" => row["imports"] = json!(["Bad"]),
            "hash" => row["source_sha256"] = json!("mismatch"),
            "extra key" => row["extra"] = json!(true),
            "projection" => source["input_projection"] = json!({}),
            "invalid origin" => source["report_sha256"] = json!("xyz"),
            "wrong owner" => source["input_projection"]["module"] = json!("A"),
            "duplicate input" => {
                let input =
                    json!({"type":"LeanInformationAudit.Contract.Seal","owner":"B","name":"X"});
                source["input_projection"]["inputs"] = json!([input, input]);
            }
            "bad zip" => {
                fs::write(path, b"bad").unwrap();
                return;
            }
            "truncated" => materials.truncate(materials.len() - 10),
            "extra" => archive.start_file("extra", options).unwrap(),
            _ => (),
        }
    }
    let mut data = json!({"schema":"stratalint-raw-lean-report-v4","modules":[row]});
    if case == "wrong schema" {
        data["schema"] = json!("bad");
    }
    if case == "many" {
        data["modules"] = json!([row, row]);
    }
    archive.start_file(RAW, options).unwrap();
    if case == "lossy template" {
        data["modules"][0]["information_templates"] = json!({"records": [1e-7]});
        archive.write_all(data.to_string().as_bytes()).unwrap();
    } else if case == "compact template" {
        row["information_templates"] = json!({"records": [42]});
        writeln!(
            archive,
            r#"{{"modules": [{}], "schema": "stratalint-raw-lean-report-v4"}}"#,
            row
        )
        .unwrap();
    } else if case == "opaque" {
        let wire = r#"{"modules": [{"declarations": [{"note": "文\uD83D\uDE00"}], "imports": [], "information_templates": {"inventory": [], "records": [1234567890123456789012345678, 1e-07], "registered": [], "schema_version": 1}, "module": "NAME", "source_path": "NAME.lean", "source_sha256": "sha256:HASH"}], "schema": "stratalint-raw-lean-report-v4"}"#;
        writeln!(
            archive,
            "{}",
            wire.replace("NAME", name).replace("HASH", &"a".repeat(64))
        )
        .unwrap();
    } else {
        archive.write_all(data.to_string().as_bytes()).unwrap();
    }
    archive.start_file(PROV, options).unwrap();
    archive.write_all(source.to_string().as_bytes()).unwrap();
    if case != "absent member" {
        archive.start_file(MAT, options).unwrap();
        archive.write_all(&materials).unwrap();
    }
    let mut bytes = archive.finish().unwrap().into_inner();
    if case == "local name" {
        bytes[30] = b'X';
    }
    if case == "encrypted" || case == "symlink" {
        let pos = bytes.windows(4).position(|p| p == b"PK\x01\x02").unwrap();
        if case == "encrypted" {
            bytes[pos + 8] |= 1;
        } else {
            bytes[pos + 38..pos + 42].copy_from_slice(&(0o120777u32 << 16).to_le_bytes());
        }
    }
    if case == "outer crc" {
        let pos = bytes.windows(4).position(|p| p == b"PK\x01\x02").unwrap();
        // Corrupt only the CRC fields. Leave the entire JSON body unchanged.
        bytes[14] ^= 1;
        bytes[pos + 16] ^= 1;
    }
    fs::write(path, bytes).unwrap();
}
fn child(case: &str) {
    let args: Vec<_> = env::args().collect();
    let mut calls = File::options().append(true).open("calls").unwrap();
    if args[1] == "--write-scoped-sidecars" {
        assert_eq!(args.len(), 4);
        assert_eq!(args[2], "--");
        calls.write_all(b"S").unwrap();
        let data: Value = serde_json::from_reader(io::stdin()).unwrap();
        assert_eq!(
            data,
            json!({"inputs":observed(),"module_origins":{"A":origin("A"),"B":origin("B")}})
        );
        for suffix in [".sha256", ".input.attestation", ".provenance.json"] {
            if case == "absent proof" && suffix == ".input.attestation" {
                continue;
            }
            fs::write(format!("{}{suffix}", args[3]), suffix).unwrap();
        }
        if case == "drift" {
            fs::write("work/captured-inputs.json", "changed").unwrap();
        }
        if case == "module drift" {
            let path = Path::new(MODULES).join("B.zip");
            let data = fs::read(&path).unwrap();
            fs::remove_file(&path).unwrap();
            fs::write(path, data).unwrap();
        }
        if case == "race" {
            fs::write("bundle.zip", "keep").unwrap();
        }
        if case == "bad reply" {
            println!("extra");
        }
        println!("written");
        if case == "sidecar failure" {
            io::stdout().flush().unwrap();
            eprintln!("sidecar failed");
            process::exit(19);
        }
    } else {
        calls.write_all(b"A").unwrap();
        if case == "assembler failure" {
            process::exit(23);
        }
        assert_eq!(args.len(), 3);
        assert_eq!(Path::new(&args[2]).file_name().unwrap(), RAW);
        let ids: Value = serde_json::from_slice(&fs::read(&args[1]).unwrap()).unwrap();
        assert_eq!(ids, json!([identity("A"), identity("B")]));
        let mut rows = Vec::new();
        for (i, line) in io::stdin().lines().enumerate() {
            let line = line.unwrap();
            assert!(line.contains(r#""declarations": [{"note": "文\uD83D\uDE00"}]"#));
            let mut value: Value = serde_json::from_str(&line).unwrap();
            value.as_object_mut().unwrap().remove("declarations");
            if case == "compact template" {
                assert!(line.contains(r#""information_templates": {"records": [42]}"#));
                value
                    .as_object_mut()
                    .unwrap()
                    .remove("information_templates");
            }
            if case == "opaque" {
                assert!(line.contains("[1234567890123456789012345678, 1e-07]"));
                value
                    .as_object_mut()
                    .unwrap()
                    .remove("information_templates");
            }
            if value != ids[i] {
                process::exit(2);
            }
            rows.push(line);
        }
        assert_eq!(rows.len(), 2);
        fs::write(&args[2], rows.join("\n")).unwrap();
    }
}
fn verify(output: &Path, case: &str) {
    let mut zip = ZipArchive::new(File::open(output).unwrap()).unwrap();
    assert_eq!(zip.len(), 5);
    for (index, key) in [
        RAW,
        "raw-lean-report.json.sha256",
        "raw-lean-report.json.input.attestation",
        PROV,
        MAT,
    ]
    .iter()
    .enumerate()
    {
        let member = zip.by_index(index).unwrap();
        assert_eq!(member.name().unwrap(), *key);
        assert_eq!(member.compression(), CompressionMethod::Stored);
        assert_eq!(member.unix_mode(), Some(0o100644));
    }
    let mut bytes = Vec::new();
    zip.by_name(MAT).unwrap().read_to_end(&mut bytes).unwrap();
    let mut archive = ZipArchive::new(Cursor::new(bytes)).unwrap();
    assert_eq!(archive.len(), 3);
    for (i, name) in ["a", "b", "c"].iter().enumerate() {
        let mut file = archive.by_index_raw(i).unwrap();
        assert_eq!(file.name().unwrap(), format!("sha256/{}", name.repeat(64)));
        assert_eq!(file.unix_mode(), Some(0o100644));
        assert_eq!(
            file.size(),
            if case == "zip64" && i == 2 { HUGE } else { 5 }
        );
        let mut raw = Vec::new();
        file.read_to_end(&mut raw).unwrap();
        assert_eq!(raw, compressed(i != 2));
        drop(file);
        if case != "zip64" {
            let mut text = String::new();
            archive
                .by_index(i)
                .unwrap()
                .read_to_string(&mut text)
                .unwrap();
            assert_eq!(text, "hello");
        }
    }
}
fn main() {
    if let Ok(case) = env::var("AGGREGATE_CASE") {
        return child(&case);
    }
    let exe = env::var_os("REPORT_PREPARE_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-report-prepare").into());
    let binary = fs::canonicalize(exe).unwrap();
    let tmp = tempfile::Builder::new()
        .prefix("scoped zip ")
        .tempdir()
        .unwrap();
    let root = tmp.path().canonicalize().unwrap();
    fs::create_dir_all(root.join(MODULES)).unwrap();
    let work = root.join("work");
    fs::create_dir(&work).unwrap();
    let selector = root.join(TOOL);
    fs::copy(env::current_exe().unwrap(), &selector).unwrap();
    let output = root.join("bundle.zip");
    let mut original = Vec::new();
    let mut count = 0;
    let mut run = |case: &str, calls: &str, code: i32| {
        let mut capture = observed();
        if case == "capture schema" {
            capture["schema"] = json!("bad");
        }
        if case == "capture digest" {
            capture["files"]["A.lean"] = json!("bad");
        }
        if case == "order" {
            capture["scope"]["modules"]
                .as_array_mut()
                .unwrap()
                .reverse();
        }
        if case == "invalid name" {
            capture["scope"]["modules"][0]["module"] = json!("../Z");
        }
        fs::write(work.join("captured-inputs.json"), capture.to_string()).unwrap();
        fs::write(root.join(MODULES).join("Unselected.zip"), b"broken").unwrap();
        module(&root, "A", case);
        module(&root, "B", case);
        let first = fs::read(root.join(MODULES).join("A.zip")).unwrap();
        fs::write(root.join("calls"), "").unwrap();
        if case == "occupied" {
            fs::write(&output, "keep").unwrap();
        }
        if case == "dangling" {
            symlink(root.join("unavailable"), &output).unwrap();
        }
        let activity = root.join("activity.jsonl");
        fs::write(&activity, b"existing\n").unwrap();
        let alias = root.join("log-alias");
        let log = match case {
            "log module" => {
                fs::hard_link(root.join(MODULES).join("A.zip"), &alias).unwrap();
                &alias
            }
            "log selector" => {
                fs::hard_link(&selector, &alias).unwrap();
                &alias
            }
            "log output" => &output,
            _ => &activity,
        };
        let start = Instant::now();
        let out = Command::new(&binary)
            .current_dir(&root)
            .env_clear()
            .env("AGGREGATE_CASE", case)
            .env("TMPDIR", root.join("not-a-directory"))
            .env("STRATALINT_INSPECTOR_ACTIVITY", log)
            .env("STRATALINT_LEAN_SCOPE_SELECTOR", &selector)
            .args(["aggregate-scoped-reports"])
            .arg(&work)
            .arg(&output)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(code), "{case} {err}");
        assert!(!err.contains("panicked"), "{case} {err}");
        assert_eq!(
            fs::read_to_string(root.join("calls")).unwrap(),
            calls,
            "{case} {err}"
        );
        assert_eq!(fs::read(root.join(MODULES).join("A.zip")).unwrap(), first);
        assert_eq!(
            fs::read_to_string(&activity).unwrap(),
            if code == 0 {
                "existing\n{\"kind\": \"aggregate\", \"count\": 1}\n"
            } else {
                "existing\n"
            }
        );
        count += 1;
        if code == 0 {
            println!("{case} {} us", start.elapsed().as_micros());
            assert_eq!(
                out.stdout,
                b"LEAN_INSPECTOR_AGGREGATE modules=2 declarations=2\n"
            );
            verify(&output, case);
            if case == "cold" {
                original = fs::read(&output).unwrap();
            }
            if case == "restored" {
                assert_eq!(original, fs::read(&output).unwrap());
            }
            fs::remove_file(&output).unwrap();
        } else {
            assert!(out.stdout.is_empty());
            assert!(err.contains("lean-report-scoped:"), "{case} {err}");
            if case == "sidecar failure" {
                assert!(
                    err.contains("sidecar failed") && err.contains("scoped sidecar generation"),
                    "{err}"
                );
            }
            match case {
                "log output" | "log module" | "log selector" => {
                    assert!(err.contains("activity log"), "{err}");
                    assert_eq!(fs::read(&output).unwrap(), original);
                    fs::remove_file(&output).unwrap();
                    if case == "log selector" {
                        assert_eq!(
                            fs::metadata(&selector).unwrap().len(),
                            fs::metadata(env::current_exe().unwrap()).unwrap().len()
                        );
                    }
                    if case != "log output" {
                        fs::remove_file(&alias).unwrap();
                    }
                }
                "occupied" | "race" => {
                    assert_eq!(fs::read(&output).unwrap(), b"keep");
                    fs::remove_file(&output).unwrap();
                }
                "dangling" => {
                    assert!(output.is_symlink());
                    fs::remove_file(&output).unwrap();
                }
                _ => assert!(!output.exists(), "{case}"),
            }
        }
        assert!(!fs::read_dir(&root)
            .unwrap()
            .flatten()
            .any(|e| e.file_name().to_string_lossy().starts_with(".aggregate-")));
    };
    run("cold", "AS", 0);
    run("zip64", "AS", 0);
    run("opaque", "AS", 0);
    run("log output", "AS", 2);
    run("log module", "AS", 2);
    run("log selector", "AS", 2);
    run("compact template", "AS", 0);
    run("lossy template", "", 2);
    run("module drift", "AS", 2);
    for case in [
        "missing",
        "other",
        "extra key",
        "projection",
        "invalid origin",
        "wrong owner",
        "duplicate input",
        "bad zip",
        "truncated",
        "extra",
        "wrong schema",
        "many",
        "absent member",
        "local name",
        "outer crc",
        "order",
        "capture schema",
        "capture digest",
        "encrypted",
        "symlink",
        "invalid name",
        "crc",
        "size",
        "stored",
        "occupied",
        "dangling",
    ] {
        run(case, "", 2);
    }
    for case in ["hash", "imports", "assembler failure"] {
        run(case, "A", 2);
    }
    for case in [
        "sidecar failure",
        "bad reply",
        "absent proof",
        "drift",
        "race",
    ] {
        run(case, "AS", 2);
    }
    run("restored", "AS", 0);
    println!("aggregate: {count} cases passed");
}
