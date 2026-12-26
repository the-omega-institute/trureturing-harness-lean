#![cfg(not(verus_keep_ghost))]
//! One reader for program admission, discovery and both hash domains.
use super::*;
use flate2::{write::GzEncoder, Compression};
use sha2::{Digest, Sha256};

const BASE: &str = ".lake/build/lean-inspector";
const CLAIM: &str = "Claim.D";
const PART_NAMES: [&str; 5] = ["olean", "olean.server", "olean.private", "ir.sig", "ir"];

pub(super) fn child() {
    compiled::environment();
    let partial = env::var("CASE").unwrap().ends_with(" partial");
    let args: Vec<_> = env::args().skip(1).collect();
    if args[0] == "lean-utility-input" {
        assert_eq!(
            args,
            [
                "lean-utility-input",
                "--with-scope",
                "--targets",
                if partial { "A B" } else { "A" }
            ]
        );
        event("utility");
        let sha = Sha256::digest(fs::read("Claim/D.lean").unwrap());
        let obligation = |name: &str| {
            json!({"modulePath":format!("{name}.lean"),"claimModule":CLAIM,"claimSourcePath":"Claim/D.lean",
            "claimSourceSha256":format!("sha256:{sha:x}"),"claimGid":"a","claimSelector":"b",
            "resultModule":name,"resultGid":"d","resultSelector":"e"})
        };
        emit(if partial {
            json!(["A", "B", "C"].map(obligation))
        } else {
            json!([obligation("A")])
        });
        emit(json!([]));
        return;
    }
    assert_eq!(args, ["--capture-inputs", "--", &env::var("HOST").unwrap()]);
    event("capture");
    let request: Value = serde_json::from_reader(io::stdin().lock()).unwrap();
    assert_eq!(request["scope"]["modules"][0]["imports"], json!(["C"]));
    let mut execution = request["execution"].clone();
    execution["environment"] = json!({"LEAN_PATH":"","LEAN_SRC_PATH":"","LEAN_SYSROOT":"","ELAN_TOOLCHAIN":"","LEAN_OPTS":""});
    execution["platform"] = request["platform"].clone();
    let mut files = json!({});
    for path in ["A.lean", "C.lean", "Claim/D.lean", "lean-toolchain"] {
        files[path] = json!(format!("{:x}", Sha256::digest(fs::read(path).unwrap())));
    }
    if partial {
        files["B.lean"] = json!(format!("{:x}", Sha256::digest(fs::read("B.lean").unwrap())));
    }
    emit(
        json!({"schema":"stratalint-scoped-lean-report-v2","report_format":"stratalint-raw-lean-report-v4",
        "scope":request["scope"],"utilities":request["utilities"],"files":files,"execution":execution}),
    );
}

pub(super) fn scope(root: &Path, batch: &Value, case: &str) -> Value {
    let rows:Vec<_>=batch.as_array().unwrap().iter().map(|q| {
        let name=q[0].as_str().unwrap();
        assert!(matches!(name,"A"|"B"|"C"|CLAIM));
        assert_eq!(q[1],name!="C");
        let src=root.join(name.replace('.',"/")).with_extension("lean");
        let modern=name!=CLAIM;
        let imports=if name=="A" {
            json!([["C",true,false,false],["C",false,true,false],["C",false,true,true]])
        } else { json!([]) };
        let mode=if name=="A" && case=="direct stale config" {3} else {2};
        json!([{"workspace":name!=CLAIM,"target":true,"source":src,"olean":olean(root,name)},src,
            [[modern,imports],[modern.then(||hex(PLATFORM)),[hex(LEAN),hex(NIL),hex(mode),hex(digest(name.as_bytes())),hex(3),hex(4)]]]])
    }).collect();
    json!(rows)
}

pub(super) fn hashes(root: &Path, query: &[Value], case: &str) -> Value {
    event("direct hashes");
    let mut files = vec![olean(root, CLAIM)];
    let partial = case.ends_with(" partial");
    for name in if partial { ["C", "B"] } else { ["A", "C"] } {
        files.extend(PART_NAMES.map(|ext| olean(root, name).with_extension(ext)));
    }
    files.push(root.join(BASE).join("report-format"));
    let wanted: &[&str] = if partial { &["B", "C"] } else { &["A"] };
    files.extend(wanted.iter().map(|name| root.join(format!("{name}.lean"))));
    files.extend(
        wanted
            .iter()
            .map(|name| root.join(BASE).join(format!("inputs/{name}.json"))),
    );
    let texts = (if partial {
        ["Claim/D.lean", "C.lean", "B.lean"]
    } else {
        ["Claim/D.lean", "A.lean", "C.lean"]
    })
    .map(|name| root.join(name));
    assert_eq!(query[1], json!(files));
    assert_eq!(query[2], json!(texts));
    let mut binary: Vec<_> = files.iter().map(|f| file_hash(f)).collect();
    let text = texts.map(|f| {
        hex(digest(
            fs::read_to_string(f)
                .unwrap()
                .replace("\r\n", "\n")
                .as_bytes(),
        ))
    });
    if case == "direct incomplete" {
        binary.pop();
    }
    if case == "direct wrong domain" {
        binary[12] = text[1].clone();
        return json!([
            binary,
            [
                text[0].clone(),
                file_hash(&root.join("A.lean")),
                text[2].clone()
            ]
        ]);
    }
    json!([binary, text])
}

fn install_module(root: &Path, name: &str, imports: u64) -> Vec<u64> {
    let modern = name != CLAIM;
    let path = olean(root, name);
    write(
        &root.join(name.replace('.', "/")).with_extension("lean"),
        format!("module {name}\r\n"),
    );
    let hashes: Vec<_> = PART_NAMES
        .iter()
        .take(if modern { 5 } else { 1 })
        .map(|ext| {
            let data = format!("{name}.{ext}");
            write(&path.with_extension(ext), &data);
            digest(data.as_bytes())
        })
        .collect();
    let desc = |i: usize| format!("{}.{}", hex(hashes[i]), PART_NAMES[i]);
    let output = if modern {
        json!({"m":true,"o":[desc(0),desc(1),desc(2)],"rs":desc(3),"r":desc(4)})
    } else {
        json!({"m":false,"o":[desc(0)]})
    };
    let mut parts = vec![mix(&[mix(&[NIL]), imports]), mix(&[NIL; 4])];
    if modern {
        parts.push(PLATFORM);
    }
    parts.extend([
        LEAN,
        digest(format!("module {name}\n").as_bytes()),
        NIL,
        2,
        digest(name.as_bytes()),
        3,
        4,
    ]);
    write(
        &path.with_extension("trace"),
        json!({"schemaVersion":"2025-09-10","outputs":output,"depHash":hex(mix(&parts))})
            .to_string(),
    );
    hashes
}

fn expected(root: &Path, name: &str, a: &[u64], claim: u64, legacy: u64) -> Value {
    let mut rows: Vec<_> = PART_NAMES
        .iter()
        .zip(a)
        .map(|(ext, h)| json!([format!("{name}.{ext}"), hex(*h)]))
        .collect();
    rows.push(json!([
        format!("{name} transitive imports (legacy)"),
        hex(legacy)
    ]));
    let export = json!([format!("{name}:importAllArts"), rows]);
    let obligation = json!([
        "Claim.D:importAllArts",
        [
            ["Claim/D.olean", hex(claim)],
            ["Claim.D transitive imports (legacy)", hex(NIL)]
        ]
    ]);
    let version = 0x0112be96d6a7b8d4;
    let mut parts = a.to_vec();
    parts.push(legacy);
    let key = mix(&[NIL, mix(&parts), version]);
    let nil = json!(["<nil>", hex(NIL)]);
    let entry = |rel: &str| json!([rel, file_hash(&root.join(rel))]);
    let pair = json!([
        "<nil>",
        [
            entry(&format!("{name}.lean")),
            entry(&format!("{BASE}/inputs/{name}.json"))
        ]
    ]);
    json!({"module":name,"classification":{"inputs":[nil,export,["<hash>",hex(version)]],"depHash":hex(key)},
        "report_prefix":[nil,pair,export,obligation],"report_format":entry(".lake/build/lean-inspector/report-format")})
}

fn covered(root: &Path) {
    let address = "a".repeat(64);
    write(
        &root.join("selection"),
        json!({"schema":"lean-report-fact-selection-v1","keys":{"A":address}}).to_string(),
    );
    let cache = root.join(BASE).join("report-facts");
    fs::create_dir_all(&cache).unwrap();
    let mut out = GzEncoder::new(
        fs::File::create(cache.join("A.json.gz")).unwrap(),
        Compression::fast(),
    );
    let origin = json!({"module":"A","report_sha256":"b".repeat(64),"producer_sources_sha256":"c".repeat(64),
        "inspector_executable_sha256":"d".repeat(64),"input_projection":{"module":"A","schema":"stratalint-judge-input-projection-v1","inputs":[]}});
    let fact = json!({"header":{"module":"A"},"origin":origin,"axioms":[],"declarations":[]});
    serde_json::to_writer(&mut out,&json!({"schema":"lean-report-root-facts-v1","module":"A","input":address,"facts":{"A":fact}})).unwrap();
    out.finish().unwrap();
}

pub(super) fn exercise(root: &Path) {
    let lock = fs::File::open(root.join("writer.lock")).unwrap();
    lock.try_lock_shared().unwrap();
    let selector = root.join("trureturing-scoped-report");
    fs::copy(env::current_exe().unwrap(), &selector).unwrap();
    let declaration = root.join("lean-report-inputs.json");
    let mut data: Value = serde_json::from_slice(&fs::read(&declaration).unwrap()).unwrap();
    let files = |names: &[&str]| json!({"include":names.iter().map(|p|json!({"pattern":p,"optional":false})).collect::<Vec<_>>(),"exclude":[]});
    data["report_modules"] = files(&["A.lean"]);
    data["dependency_sources"] = files(&["C.lean", "Claim/D.lean"]);
    data["config_inputs"] = files(&["lean-toolchain"]);
    data["report_execution"] = json!({"toolchain":"lean-toolchain","tools":["lake","lean"],"platform":["system","machine"],"environment":["LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","ELAN_TOOLCHAIN","LEAN_OPTS"]});
    write(&declaration, data.to_string());
    let b = install_module(root, "B", NIL);
    let c = install_module(root, "C", NIL);
    let claim = install_module(root, CLAIM, NIL);
    let all = mix(&c);
    let legacy = mix(&[NIL, all, NIL, all, NIL, all]);
    let imports = mix(&[NIL, mix(&c[..1]), NIL, mix(&[c[0], c[3], c[4]]), NIL, all]);
    assert_ne!(legacy, imports);
    let a = install_module(root, "A", imports);
    let memo = root.join(BUILD).join(MEMO);
    let before = (memo_record(&memo), fs::read(&memo).unwrap());
    let run = |case: &str, error: &str| {
        let start = Instant::now();
        let tmp = tempfile::tempdir_in(root).unwrap();
        let dir = tmp.path().join("direct preparation");
        let partial = case.ends_with("partial");
        let conflict = case.starts_with("registered ");
        let mut registration = data.clone();
        if partial {
            registration["report_modules"] = files(&["A.lean", "B.lean", "C.lean"]);
            registration["dependency_sources"] = files(&["Claim/D.lean"]);
        }
        if conflict || case == "distinct prefix" {
            let path = dir
                .strip_prefix(root)
                .unwrap()
                .join(case.strip_prefix("registered ").unwrap_or("LOGS/*.log"));
            registration["config_inputs"]["include"]
                .as_array_mut()
                .unwrap()
                .push(json!({"pattern":path,"optional":true}));
        }
        write(&declaration, registration.to_string());
        let exe = env::var_os("REPORT_PREPARE_BINARY")
            .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-report-prepare").into());
        write(&root.join("events"), "");
        write(&root.join("compiled-reader"), "");
        let mut cmd = Command::new(fs::canonicalize(exe).unwrap());
        cmd.env_clear();
        if case == "covered" || partial {
            cmd.env("STRATALINT_REPORT_FACT_SELECTION", root.join("selection"));
        }
        let result = cmd
            .current_dir(root)
            .env("HOST", root)
            .env("CASE", format!("direct {case}"))
            .env("PATH", root.join("empty"))
            .env("LEAN", root.join("tool chain/bin/lean"))
            .env("FULL_BUILD", "0")
            .env("GIT_COMMON_DIR", "inherited git")
            .env(
                "TRURETURING_COMPILER_PUBLICATION",
                env::current_exe().unwrap(),
            )
            .env("STRATALINT_LEAN_SCOPE_SELECTOR", &selector)
            .args([
                "discover-report-scope",
                "--direct-inputs",
                if partial { "B A" } else { " A\tA" },
            ])
            .arg(&dir)
            .output()
            .unwrap();
        let events = fs::read_to_string(root.join("events")).unwrap();
        let err = String::from_utf8_lossy(&result.stderr);
        let success = error.is_empty();
        let code = if success { 0 } else { 2 };
        assert_eq!(result.status.code(), Some(code), "{case}: {err}\n{events}");
        assert!(
            result.stdout.is_empty() && !err.contains("panicked") && err.contains(error),
            "{case}: {err}"
        );
        assert_eq!(events.lines().filter(|s| *s == "reader").count(), 1);
        assert_eq!(
            events.lines().filter(|s| *s == "capture").count(),
            usize::from(!conflict)
        );
        assert_eq!(
            events.matches("direct hashes").count(),
            usize::from(case != "covered" && !conflict)
        );
        assert_eq!((memo_record(&memo), fs::read(&memo).unwrap()), before);
        let id = fs::read_to_string(root.join("compiled-reader"))
            .unwrap()
            .parse::<i32>()
            .unwrap();
        assert!(id > 0);
        assert_eq!(unsafe { libc::kill(id, 0) }, -1);
        assert_eq!(io::Error::last_os_error().raw_os_error(), Some(libc::ESRCH));
        assert_eq!(
            fs::read_dir(tmp.path()).unwrap().count(),
            usize::from(success)
        );
        let mut pending = Value::Null;
        if success {
            let mut doc: Value =
                serde_json::from_slice(&fs::read(dir.join("direct-inputs.json")).unwrap()).unwrap();
            if case.starts_with("projection ") {
                pending = doc["pending"].take();
            } else if case == "covered" {
                assert_eq!(doc["pending"], json!([]));
                assert_eq!(doc["plan"]["hits"], json!(["A"]));
            } else if partial {
                assert_eq!(doc["plan"]["hits"], json!(["A"]));
                assert_eq!(
                    doc["pending"],
                    json!([
                        expected(root, "B", &b, claim[0], NIL),
                        expected(root, "C", &c, claim[0], NIL)
                    ])
                );
            } else {
                assert_eq!(
                    doc["pending"],
                    json!([expected(root, "A", &a, claim[0], legacy)])
                );
                assert_eq!(doc["plan"]["missing"], json!(["A"]));
            }
        }
        println!("direct {case} exit={code} elapsed={:?}", start.elapsed());
        pending
    };
    run("cold", "");
    let input = root.join(BASE).join("inputs/A.json");
    let original = fs::read(&input).unwrap();
    run("warm", "");
    let format = root.join(BASE).join("report-format");
    fs::remove_file(&format).unwrap();
    fs::hard_link(&input, &format).unwrap();
    run("linked", "");
    assert_eq!(
        fs::read(&format).unwrap(),
        b"stratalint-raw-lean-report-v4\n"
    );
    assert_eq!(fs::read(&input).unwrap(), original);
    for conflict in [
        "registered direct-inputs.json",
        "registered logs/*.log",
        "registered logs",
    ] {
        run(conflict, "registered input");
        run("recovered", "");
    }
    if root.join("a.lean").exists() {
        run("registered LOGS/*.log", "registered input");
        run("recovered", "");
    } else {
        run("distinct prefix", "");
    }
    let private = olean(root, "A").with_extension("olean.private");
    write(&private, "stale");
    run("stale part", "compiler artifact differs from trace");
    covered(root);
    fs::remove_file(&input).unwrap();
    run("covered", "");
    run("partial", "");
    assert!(!input.exists());
    write(&private, "A.olean.private");
    run("recovered", "");
    for (case, error) in [
        ("stale config", "compiler input hash differs"),
        ("wrong domain", "compiler input hash differs"),
        ("incomplete", "incorrect workspace file hashes"),
        ("late source", "changed program input"),
        ("late part", "changed program input"),
        ("late input", "changed program input"),
    ] {
        run(case, error);
        if case == "late source" {
            write(&root.join("A.lean"), "module A\r\n");
        }
        if case == "late part" {
            write(&private, "A.olean.private");
        }
        run("recovered", "");
        assert_eq!(fs::read(&input).unwrap(), original);
    }
    projection::exercise(
        root,
        &run,
        expected(root, "A", &a, claim[0], legacy),
        expected(root, "B", &b, claim[0], NIL),
    );
}
