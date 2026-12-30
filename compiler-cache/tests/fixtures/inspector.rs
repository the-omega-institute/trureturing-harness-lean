#![cfg(not(verus_keep_ghost))]

//! Lake sends a request file even for one miss. Only Lake promotes pending ZIPs.
use super::{Digest, Path, PathBuf, Sha256, Value, fixture, fs, json, program_command};
use std::{env, io::Write, os::unix::fs::symlink};

const SPOOL: &str = "stratalint-lean-inspector-spool-v1";
const RAW: &str = "raw-lean-report.json";
const STATE: &str = ".lake/build/lean-inspector";
fn hash(data: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(data))
}

pub(super) fn inspector(args: &[&str]) {
    let ["--request-file", file] = args else {
        panic!("unexpected Inspector args {args:?}")
    };
    let args: Vec<String> = serde_json::from_slice(&fs::read(file).unwrap()).unwrap();
    let mut args = args.iter().map(String::as_str).peekable();
    let mode = env::var("INSPECTION").unwrap();
    let root = env::current_dir().unwrap();
    let mut index = None;
    if args.next_if_eq(&"--generated-index").is_some() {
        let path = PathBuf::from(args.next().unwrap());
        assert!(path.is_absolute());
        index = Some(path);
    }
    let check = args.next_if_eq(&"--check-batch-constants").is_some();
    assert_eq!(args.next(), Some("--output"));
    let out = args.next().unwrap();
    assert_eq!(args.next(), Some("--material-spool"));
    let spool = Path::new(args.next().unwrap());
    assert_eq!(args.next(), Some("--utility-input"));
    let utility: Value = serde_json::from_slice(&fs::read(args.next().unwrap()).unwrap()).unwrap();
    let mut rows = vec![];
    let mut expected = vec![];
    for name in args.by_ref().collect::<Vec<_>>().chunks(3) {
        let &[module, src, digest] = name else {
            panic!("missing triple")
        };
        assert_eq!(src, format!("{module}.lean"));
        assert_eq!(digest, format!("sha256:{}", hash(fs::read(src).unwrap())));
        let record: Value =
            serde_json::from_slice(&fs::read(format!("{module}.json")).unwrap()).unwrap();
        expected.extend_from_slice(record["utilities"].as_array().unwrap());
        let mut row = json!({"module":module,"source_path":src,"source_sha256":digest,"imports":[],"declarations":[]});
        if module == "Z" {
            if mode == "capture" || mode == "signal" {
                println!("inspector out");
                eprintln!("inspector err");
                if mode == "signal" {
                    rustix::process::kill_process(
                        rustix::process::getpid(),
                        rustix::process::Signal::KILL,
                    )
                    .unwrap();
                    unreachable!();
                }
            }
            if mode == "exit" {
                std::process::exit(7);
            }
            if mode == "short" {
                continue;
            }
            if mode == "wrong" {
                row["module"] = json!("X");
            }
            if mode == "path" {
                row["source_path"] = json!("Y.lean");
            }
            if mode == "leftover" {
                fs::write(spool.join("9.statement"), "unused").unwrap();
            }
            if mode == "refute" || mode == "bad-claim" {
                row["utility_refutation"] = json!({"claim_gid":if mode=="bad-claim" {"bad"} else {"g"},"claim_source_path":"A.lean","claim_source_sha256":format!("sha256:{}",hash("A")),"result_gid":"r","is_closed_negation":true});
            }
        }
        for i in 0..2 {
            let id = 2 * rows.len() + i;
            let material = format!("{id}.statement{}", if i == 0 { "" } else { ".gz" });
            let data: &[u8] = if matches!(mode.as_str(), "utf8" | "combined" | "exp-utf8") {
                b"\xff"
            } else {
                b"Nat"
            };
            let path = spool.join(&material);
            if i == 0 {
                fs::write(path, data).unwrap()
            } else {
                let mut w = flate2::write::GzEncoder::new(
                    fs::File::create(path).unwrap(),
                    flate2::Compression::default(),
                );
                w.write_all(data).unwrap();
                w.finish().unwrap();
            }
            let key = format!("{module}.{i}");
            row["declarations"].as_array_mut().unwrap().push(json!({"name":key,"name_key":key,"kind":"theorem","include_in_statement":true,"axioms":[],"material_file":material}));
        }
        rows.push(row);
    }
    if mode != "short" {
        assert_eq!(utility, json!(expected));
    }
    let names = rows
        .iter()
        .map(|r| r["module"].as_str().unwrap())
        .collect::<Vec<_>>()
        .join(",");
    let mut calls = fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(root.join("calls"))
        .unwrap();
    writeln!(calls, "{check}:{names}").unwrap();
    if check {
        assert!(index.is_none());
        if mode == "constant" {
            std::process::exit(9);
        }
        return;
    }
    if let Some(path) = index {
        let prior = fs::read_to_string(&path).unwrap();
        if names == "A" {
            assert_eq!(prior, "[]");
            fs::write(path, "[1]").unwrap();
        } else {
            assert_eq!(prior, "[1]");
        }
    }
    let mut bytes = serde_json::to_vec(&json!({"schema":SPOOL,"modules":rows})).unwrap();
    if matches!(
        mode.as_str(),
        "wide"
            | "huge"
            | "overflow"
            | "duplicate"
            | "nested"
            | "combined"
            | "siblings"
            | "dup-digit"
            | "digit-dup"
            | "dup-exp"
            | "exp-dup"
            | "open-dup"
            | "list-order"
            | "exp-utf8"
            | "exp-digit"
            | "exp"
            | "exp-missing"
            | "list-first"
            | "list-last"
            | "list-nested"
            | "list-huge"
            | "template-twice"
    ) {
        let token = match mode.as_str() {
            "wide" => "18446744073709551617".to_owned(),
            "huge" => "9".repeat(4300),
            "dup-digit" => format!(r#"[{{"x":1,"x":2}},{}]"#, "9".repeat(4301)),
            "digit-dup" => format!(r#"[{},{{"x":1,"x":2}}]"#, "9".repeat(4301)),
            "dup-exp" | "list-order" => r#"[{"x":1,"x":2},1e400]"#.to_owned(),
            "exp" | "exp-utf8" | "exp-digit" | "exp-missing" => "1e400".to_owned(),
            "open-dup" => r#"{"x":1,"x":1e400}"#.to_owned(),
            "exp-dup" => r#"[1e400,{"x":1,"x":2}]"#.to_owned(),
            "nested" => r#"{"x":1,"x":{"a":1,"\u0061":2}}"#.to_owned(),
            "siblings" => format!(
                r#"{{"z":[{},{{"x":1,"x":2}}],"a":{{"y":1,"y":2}}}}"#,
                "9".repeat(4300)
            ),
            "combined" | "duplicate" => r#"{"x":1,"\u0078":2}"#.to_owned(),
            _ => "9".repeat(4301),
        };
        let raw = String::from_utf8(bytes).unwrap();
        let field = format!(
            r#""information_templates":{{"records":[{{"z":{token},"a":["12",0.25,-0,1.00000000000000011102230246251565404236316680908203125]}}],"schema_version":1,"registered":[],"inventory":[]}},"module":"Z""#
        );
        let field = if mode == "list-order" || mode == "exp-digit" {
            field.replace(
                r#""inventory":[]"#,
                &format!(r#""inventory":[{}]"#, "9".repeat(4301)),
            )
        } else {
            field
        };
        let duplicate = match mode.as_str() {
            "list-first" => Some(r#""records":[1e400],"rec\u006frds":[]"#.to_owned()),
            "list-last" => Some(r#""records":[],"records":[1e400]"#.to_owned()),
            "list-nested" => Some(r#""records":[],"records":[1e400,{"a":1,"a":2}]"#.to_owned()),
            "list-huge" => Some(format!(r#""records":[{}],"records":[]"#, "9".repeat(4300))),
            "template-twice" => Some(r#""records":[1e400],"inventory":[],"registered":[],"schema_version":1},"information_templates":{"records":[]"#.to_owned()),
            _=>None
        };
        let field = if let Some(dup) = duplicate {
            format!(
                r#""information_templates":{{{dup},"inventory":[],"registered":[],"schema_version":1}},"module":"Z""#
            )
        } else {
            field
        };
        if mode == "exp-missing" {
            fs::remove_file(spool.join("0.statement")).unwrap();
        }
        bytes = raw.replace(r#""module":"Z""#, &field).into_bytes();
    }
    if mode == "tail" {
        bytes.push(b'!');
    }
    fs::write(out, bytes).unwrap();
}

fn verify(path: &Path, name: &str, exe: &Path) -> String {
    let mut archive = zip::ZipArchive::new(fs::File::open(path).unwrap()).unwrap();
    let mut parts = vec![];
    for key in [
        RAW,
        "raw-lean-report.json.materials.zip",
        "raw-lean-report.json.provenance.json",
    ] {
        let mut member = archive.by_index(parts.len()).unwrap();
        assert_eq!(member.name().unwrap(), key);
        assert_eq!(member.compression(), zip::CompressionMethod::Stored);
        let mut out = vec![];
        std::io::copy(&mut member, &mut out).unwrap();
        parts.push(out);
    }
    assert_eq!(archive.len(), 3);
    let raw: Value = serde_json::from_slice(&parts[0]).unwrap();
    let row = &raw["modules"][0];
    assert_eq!(row["module"], name);
    let items = row["declarations"].as_array().unwrap();
    assert_eq!(items.len(), 2);
    assert_eq!(items[0]["type_sha256"], items[1]["type_sha256"]);
    assert_ne!(items[0]["statement_id"], items[1]["statement_id"]);
    let mut archive = zip::ZipArchive::new(std::io::Cursor::new(&parts[1])).unwrap();
    assert_eq!(archive.len(), 1);
    let mut material = archive.by_index(0).unwrap();
    assert_eq!(material.compression(), zip::CompressionMethod::Deflated);
    let mut data = vec![];
    std::io::copy(&mut material, &mut data).unwrap();
    assert_eq!(data, b"Nat");
    assert_eq!(
        material.name().unwrap(),
        format!("sha256/{}", hash(b"trureturing:statement:v1\0Nat"))
    );
    let origin: Value = serde_json::from_slice(&parts[2]).unwrap();
    assert_eq!(origin["module"], name);
    assert_eq!(origin["input_projection"]["module"], name);
    assert_eq!(origin["report_sha256"], hash(&parts[0]));
    assert_eq!(
        origin["inspector_executable_sha256"],
        hash(fs::read(exe).unwrap())
    );
    origin["producer_sources_sha256"]
        .as_str()
        .unwrap()
        .to_owned()
}

pub(super) fn exercise(program: &str) {
    let d = fixture("batch");
    let root = &d.0;
    let exe = root.join("inspector");
    symlink(env::current_exe().unwrap(), &exe).unwrap();
    let state = root.join(STATE);
    let projections = state.join("judge-inputs");
    fs::create_dir_all(&projections).unwrap();
    fs::create_dir_all(root.join("tools/scripts/report")).unwrap();
    let source = "lean-report-inputs.json";
    let loader = "tools/scripts/report/lean-report-selection.py";
    let paths = |names: &[&str]| json!({"include":names.iter().map(|s|json!({"pattern":s,"optional":false})).collect::<Vec<_>>(),"exclude":[]});
    let mut manifest = json!({"schema_version":1,"report_modules":paths(&["A.lean","Z.lean"]),"inspector_sources":paths(&["Inspector.lean",loader]),"config_inputs":paths(&[]),"producer_scopes":{"lean-report":paths(&[loader,source]),"scribe-content":paths(&[])}});
    d.file(source, manifest.to_string());
    d.file(loader, "");
    d.file("Inspector.lean", "inspector");
    manifest["producer_scopes"]
        .as_object_mut()
        .unwrap()
        .remove("scribe-content");
    let fingerprint = hash(format!(
        "Inspector.lean\0{}\n{source}\0{}\n{loader}\0{}\n",
        hash("inspector"),
        hash(format!("{manifest}\n")),
        hash("")
    ));
    let project = |name: &str, inputs: Value| {
        fs::write(
            projections.join(format!("{name}.json")),
            json!({"schema":"stratalint-judge-input-projection-v1","module":name,"inputs":inputs})
                .to_string(),
        )
        .unwrap();
    };
    let judged =
        json!({"name":"claim","type":"LeanInformationAudit.Contract.Registration","owner":"A"});
    let row = |name: &str| {
        let src = d.file(&format!("{name}.lean"), name);
        let utility = d.file(
            &format!("{name}.json"),
            json!({"source_path":format!("{name}.lean"),"utilities":[]}).to_string(),
        );
        d.file(
            &format!("{name}.json.sources.json"),
            format!(r#"["{name}.lean"]"#),
        );
        json!([
            root,
            name,
            src,
            utility,
            exe,
            state.join(format!("{name}.zip.pending"))
        ])
    };
    let a = row("A");
    let z = row("Z");
    let pending = |name: &str| state.join(format!("{name}.zip.pending"));
    let run = |rows: &[&Value], cap: &str, mode: &str, code: i32| {
        let requests = rows
            .iter()
            .map(|v| json!(["produce", v]))
            .collect::<Vec<_>>();
        let request = d.file("batch.json", json!(requests).to_string());
        d.file("calls", "");
        let out = program_command(&d, "inspector-batch", program)
            .arg(request)
            .env("INSPECTION", mode)
            .env("STRATALINT_NATIVE_BATCH_MODULES", cap)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        if code == 0 {
            assert!(out.stderr.is_empty(), "{out:?}");
        }
        assert!(!state.join("Z.zip").exists());
        assert!(
            fs::read_dir(&state).unwrap().all(|x| !x
                .unwrap()
                .file_name()
                .as_encoded_bytes()
                .starts_with(b"."))
        );
        String::from_utf8(out.stderr).unwrap()
    };
    project("Z", json!([]));
    project("A", json!([judged]));
    let expect =
        |err: String, why: &str| assert_eq!(err, format!("lean-inspector-native: {why}\n"));
    let calls = || fs::read_to_string(root.join("calls")).unwrap();
    // Lake owns promotion. No failed executable may replace a pending file.
    fs::write(pending("Z"), "prior").unwrap();
    let unchanged = || {
        assert_eq!(calls(), "");
        assert_eq!(fs::read(pending("Z")).unwrap(), b"prior");
        assert!(!state.join("Z.zip").exists());
    };
    fs::remove_file(&exe).unwrap();
    for errno in [libc::ENOENT, libc::EACCES] {
        if errno == libc::EACCES {
            fs::write(&exe, b"not executable").unwrap();
        }
        let err = run(&[&z], "100", "ok", 1);
        assert!(
            err.contains(&format!("[Errno {errno}]")) && err.contains(exe.to_str().unwrap()),
            "{err}"
        );
        unchanged();
    }
    fs::remove_file(&exe).unwrap();
    fs::create_dir(&exe).unwrap();
    expect(
        run(&[&z], "100", "ok", 1),
        &std::io::Error::from_raw_os_error(libc::EISDIR).to_string(),
    );
    unchanged();
    fs::remove_dir(&exe).unwrap();
    let pipe = root.join("pipe");
    symlink(&pipe, &exe).unwrap();
    let request = d.file("batch.json", json!([["produce", z]]).to_string());
    let mut command = program_command(&d, "inspector-batch", program);
    command.arg(request).env("INSPECTION", "ok");
    let output = super::without_writer(&pipe, command);
    expect(
        String::from_utf8(output.stderr).unwrap(),
        &format!("expected regular Inspector executable: {}", exe.display()),
    );
    unchanged();
    fs::remove_file(&exe).unwrap();
    fs::remove_file(pipe).unwrap();
    symlink(env::current_exe().unwrap(), &exe).unwrap();
    run(&[&z], "100", "ok", 0);
    assert_eq!(calls(), "false:Z\n");
    assert_eq!(verify(&pending("Z"), "Z", &exe), fingerprint);
    for cap in ["0", "01", "101"] {
        expect(
            run(&[&z], cap, "ok", 1),
            "STRATALINT_NATIVE_BATCH_MODULES requires an integer from 1 to 100",
        );
    }
    for width in [5, 7] {
        let mut bad = a.clone();
        bad.as_array_mut().unwrap().resize(width, json!("extra"));
        let reason = if width == 5 {
            "not enough values to unpack (expected 6, got 5)"
        } else {
            "too many values to unpack (expected 6)"
        };
        fs::write(pending("A"), "prior").unwrap();
        expect(run(&[&bad, &z], "100", "ok", 1), reason);
        assert_eq!(calls(), "false:Z\n");
        assert_eq!(verify(&pending("Z"), "Z", &exe), fingerprint);
        assert_eq!(fs::read(pending("A")).unwrap(), b"prior");
        let mut missing = z.clone();
        missing[3] = json!(root.join("missing-utility"));
        let err = run(&[&bad, &missing], "100", "ok", 1);
        assert!(
            err.contains("missing-utility") && !err.contains("unpack"),
            "{err}"
        );
        assert_eq!(calls(), "");
    }
    let mut bad = judged.clone();
    bad["owner"] = json!("Z");
    project("A", json!([bad, {}]));
    expect(
        run(&[&z, &a], "100", "ok", 1),
        "contract.discovery:invalid_projection_entry:A",
    );
    assert_eq!(calls(), "");
    project("A", json!([]));
    for (mode, why) in [
        ("exit", "raw.reader_failed:exit=7"),
        ("short", "incomplete native inspection batch"),
        ("wrong", "incomplete native inspection batch"),
        ("path", "native module source path mismatch"),
        (
            "utf8",
            "statement material spool is not strict UTF-8: 0.statement",
        ),
        ("refute", "unexpected utility evidence"),
    ] {
        fs::write(pending("Z"), "old").unwrap();
        expect(run(&[&z], "100", mode, 1), why);
        assert_eq!(fs::read(pending("Z")).unwrap(), b"old");
    }
    for (mode, why) in [
        ("tail", "invalid raw report schema"),
        ("leftover", "unreferenced batch materials"),
    ] {
        expect(run(&[&z], "100", mode, 1), why);
        assert_eq!(verify(&pending("Z"), "Z", &exe), fingerprint);
    }
    fs::write(pending("A"), "prior").unwrap();
    expect(
        run(&[&z, &a], "1", "constant", 1),
        "raw.reader_failed:exit=9",
    );
    assert_eq!(calls(), "true:A,Z\n");
    expect(run(&[&z, &a], "1", "exit", 1), "raw.reader_failed:exit=7");
    assert_eq!(fs::read(pending("A")).unwrap(), b"prior");
    fs::remove_file(pending("Z")).unwrap();
    fs::create_dir(pending("Z")).unwrap();
    let err = run(&[&z, &a], "1", "ok", 1);
    assert!(err.contains("Z.zip.pending"), "{err}");
    assert_eq!(verify(&pending("A"), "A", &exe), fingerprint);
    fs::remove_dir(pending("Z")).unwrap();
    run(&[&z, &a], "1", "ok", 0);
    assert_eq!(calls(), "true:A,Z\nfalse:A\nfalse:Z\n");
    assert_eq!(verify(&pending("Z"), "Z", &exe), fingerprint);
    for (mode, token) in [
        ("wide", "18446744073709551617".to_owned()),
        ("huge", "9".repeat(4300)),
    ] {
        run(&[&z], "100", mode, 0);
        let mut zip = zip::ZipArchive::new(fs::File::open(pending("Z")).unwrap()).unwrap();
        let mut raw = String::new();
        use std::io::Read;
        zip.by_name(RAW).unwrap().read_to_string(&mut raw).unwrap();
        let expected = format!(r#""records": [{{"a": ["12", 0.25, 0, 1.0], "z": {token}}}]"#);
        assert!(raw.contains(&expected), "{raw}");
        let origin: Value =
            serde_json::from_reader(zip.by_name("raw-lean-report.json.provenance.json").unwrap())
                .unwrap();
        assert_eq!(origin["report_sha256"], hash(raw));
    }
    let old = fs::read(pending("Z")).unwrap();
    for (mode, why) in [
        ("dup-digit", "duplicate JSON field: x"),
        ("digit-dup", "invalid template integer"),
        ("dup-exp", "duplicate JSON field: x"),
        ("exp-dup", "duplicate JSON field: x"),
        ("open-dup", "duplicate JSON field: x"),
        ("exp-digit", "invalid template integer"),
        ("list-first", "duplicate JSON field: records"),
        ("list-last", "duplicate JSON field: records"),
        ("list-nested", "duplicate JSON field: a"),
        ("list-huge", "duplicate JSON field: records"),
        (
            "template-twice",
            "duplicate JSON field: information_templates",
        ),
        (
            "exp-missing",
            "statement material spool is missing: 0.statement",
        ),
        ("exp", "nonfinite report number"),
        ("exp-utf8", "nonfinite report number"),
        ("list-order", "duplicate JSON field: x"),
        ("combined", "duplicate JSON field: x"),
        ("nested", "duplicate JSON field: a"),
        ("siblings", "duplicate JSON field: x"),
        ("duplicate", "duplicate JSON field: x"),
        ("overflow", "invalid template integer"),
    ] {
        expect(run(&[&z], "100", mode, 1), why);
        assert_eq!(fs::read(pending("Z")).unwrap(), old);
    }
    run(&[&z], "100", "ok", 0);
    assert_eq!(verify(&pending("Z"), "Z", &exe), fingerprint);
    let saved = fs::read(root.join(source)).unwrap();
    // A required glob can still match after losing one producer input.
    // Check the exact provenance of the pending archive in both cases.
    {
        let (first, last) = ("tools/pins/A.rs", "tools/pins/B.rs");
        fs::create_dir(root.join("tools/pins")).unwrap();
        d.file(last, "beta");
        d.file(first, "alpha");
        let mut registered = manifest.clone();
        registered["producer_scopes"]["lean-report"] =
            paths(&[loader, source, "tools/pins/*.rs", first]);
        let mut full = registered.clone();
        full["producer_scopes"]["scribe-content"] = paths(&[]);
        d.file(source, full.to_string());
        let expected = |second: Option<&str>| {
            let extra = second
                .map(|data| format!("{last}\0{}\n", hash(data)))
                .unwrap_or_default();
            hash(format!(
                "Inspector.lean\0{}\n{source}\0{}\n{first}\0{}\n{extra}{loader}\0{}\n",
                hash("inspector"),
                hash(format!("{registered}\n")),
                hash("alpha"),
                hash("")
            ))
        };
        let check = |second| {
            run(&[&z], "100", "ok", 0);
            assert_eq!(verify(&pending("Z"), "Z", &exe), expected(second));
        };
        check(Some("beta"));
        d.file(last, "changed");
        check(Some("changed"));
        fs::remove_file(root.join(last)).unwrap();
        check(None);
        let prior = fs::read(pending("Z")).unwrap();
        fs::remove_file(root.join(first)).unwrap();
        expect(
            run(&[&z], "100", "ok", 1),
            "missing required registration tools/pins/*.rs",
        );
        assert_eq!(calls(), "");
        assert_eq!(fs::read(pending("Z")).unwrap(), prior);
        d.file(first, "alpha");
        d.file(last, "beta");
        check(Some("beta"));
        d.file(source, &saved);
    }
    let mut config: Value = serde_json::from_slice(&saved).unwrap();
    fs::create_dir_all(root.join("dir/sub")).unwrap();
    symlink("sub", root.join("dir/alias.cfg")).unwrap();
    symlink("missing", root.join("dir/link.cfg")).unwrap();
    for pattern in ["dir/alias.*", "dir/alias.cfg/absent"] {
        config["config_inputs"]["include"] = json!([{"pattern":pattern,"optional":true}]);
        d.file(source, config.to_string());
        run(&[&z], "100", "ok", 0);
    }
    symlink("missing", root.join("dir/sub/link.cfg")).unwrap();
    for pattern in [
        "dir/link.cfg",
        "dir/link.*",
        "dir/alias.cfg",
        "dir/**/*.cfg",
    ] {
        config["config_inputs"]["include"] = json!([{"pattern":pattern,"optional":true}]);
        d.file(source, config.to_string());
        let link = if pattern.contains("alias") {
            "alias"
        } else {
            "link"
        };
        expect(
            run(&[&z], "100", "ok", 1),
            &format!(
                "lean-report-inputs.json: dir/{link}.cfg: registered input must not traverse a symlink"
            ),
        );
        assert_eq!(calls(), "");
    }
    d.file("a.txt", "");
    d.file("z.txt", "");
    config["config_inputs"] = paths(&[]);
    config["dependency_sources"] = paths(&["z.txt", "a.txt"]);
    d.file(source, config.to_string());
    expect(
        run(&[&z], "100", "ok", 1),
        "lean-report-inputs.json: a.txt: dependency_sources must select Lean source files",
    );
    assert_eq!(calls(), "");
    d.file(source, saved);
    fs::create_dir_all(root.join("tools/lean-inspector")).unwrap();
    d.file("tools/lean-inspector/Inspector.lean", "inspector");
    d.file("lean-toolchain", "test\n");
    let prior = fs::read(pending("Z")).unwrap();
    for mode in ["signal", "capture"] {
        let request = d.file("batch.json", json!([["produce", z]]).to_string());
        let phases = d.file("phases", "");
        let stdout = d.file("child.out", "old\n");
        let stderr = d.file("child.err", "old\n");
        let output = program_command(&d, "inspector-batch", program)
            .arg(request)
            .env("INSPECTION", mode)
            .env("STRATALINT_INSPECTOR_PHASES", &phases)
            .env("STRATALINT_INSPECTOR_CHILD_STDOUT", &stdout)
            .env("STRATALINT_INSPECTOR_CHILD_STDERR", &stderr)
            .output()
            .unwrap();
        let success = mode == "capture";
        assert_eq!(
            output.status.code(),
            Some(if success { 0 } else { 1 }),
            "{output:?}"
        );
        assert_eq!(fs::read(stdout).unwrap(), b"old\ninspector out\n");
        assert_eq!(fs::read(stderr).unwrap(), b"old\ninspector err\n");
        assert!(output.stdout.starts_with(b"inspector out\n"));
        assert_eq!(
            output.stderr,
            if success {
                &b"inspector err\n"[..]
            } else {
                &b"inspector err\nlean-inspector-native: raw.reader_failed:exit=-9\n"[..]
            }
        );
        let events = fs::read_to_string(phases)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .collect::<Vec<_>>();
        let inspect = events
            .iter()
            .find(|v| v["phase"] == "native-inspect" && v["boundary"] == "finish")
            .unwrap();
        assert_eq!(inspect["success"], success);
        assert_eq!(events.last().unwrap()["success"], success);
        let request: Value = serde_json::from_slice(
            &fs::read(inspect["request_capture"].as_str().unwrap()).unwrap(),
        )
        .unwrap();
        assert_eq!(request["arguments"][6], "Z");
        assert_eq!(request["arguments"][7], "Z.lean");
        assert_eq!(request["arguments"][8], format!("sha256:{}", hash("Z")));
        assert_eq!(request["origin"]["producer_sources_sha256"], fingerprint);
        if success {
            assert_eq!(verify(&pending("Z"), "Z", &exe), fingerprint);
        } else {
            assert_eq!(fs::read(pending("Z")).unwrap(), prior);
        }
    }
    // An unsplit group publishes rows as they arrive. Lake still owns
    // promotion, even when the final row is missing or activity logging fails.
    run(&[], "0", "ok", 0);
    assert_eq!(calls(), "");
    fs::write(pending("A"), "first").unwrap();
    fs::write(pending("Z"), "second").unwrap();
    expect(
        run(&[&z, &a], "100", "short", 1),
        "incomplete native inspection batch",
    );
    assert_eq!(verify(&pending("A"), "A", &exe), fingerprint);
    assert_eq!(fs::read(pending("Z")).unwrap(), b"second");
    d.file("Z.json.sources.json", r#"["Z.lean","unknown.lean"]"#);
    expect(
        run(&[&z], "100", "ok", 1),
        "unregistered native dependency sources: unknown.lean",
    );
    assert_eq!(calls(), "");
    assert_eq!(fs::read(pending("Z")).unwrap(), b"second");
    d.file("Z.json.sources.json", r#"["Z.lean","A.lean","Z.lean"]"#);
    let request = d.file("batch.json", json!([["produce", z]]).to_string());
    let work = d.file("module-work", "");
    let activity = root.join("activity");
    fs::create_dir(&activity).unwrap();
    for success in [false, true] {
        let out = program_command(&d, "inspector-batch", program)
            .arg(&request)
            .env("INSPECTION", "ok")
            .env("STRATALINT_INSPECTOR_ACTIVITY", &activity)
            .env("STRATALINT_INSPECTOR_MODULE_WORK", &work)
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(if success { 0 } else { 1 }),
            "{out:?}"
        );
        assert_eq!(verify(&pending("Z"), "Z", &exe), fingerprint);
        assert!(!state.join("Z.zip").exists());
        if success {
            assert_eq!(
                fs::read_to_string(&activity).unwrap(),
                "{\"kind\": \"extract\", \"count\": 1}\n"
            );
        } else {
            assert!(
                String::from_utf8_lossy(&out.stderr).contains("/activity"),
                "{out:?}"
            );
            fs::remove_dir(&activity).unwrap();
        }
    }
    assert_eq!(
        fs::read_to_string(work).unwrap(),
        "{\"operation\": \"extract\", \"module\": \"Z\"}\n".repeat(2)
    );
    let obligation = json!({"claimGid":"g","claimSourcePath":"A.lean","claimSourceSha256":format!("sha256:{}",hash("A")),"resultGid":"r"});
    d.file(
        "Z.json",
        json!({"source_path":"Z.lean","utilities":[obligation,{}]}).to_string(),
    );
    expect(
        run(&[&z], "100", "bad-claim", 1),
        "native utility binding mismatch",
    );
    run(&[&z], "100", "refute", 0);
    assert_eq!(verify(&pending("Z"), "Z", &exe), fingerprint);
}
