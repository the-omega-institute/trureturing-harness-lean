#![cfg(not(verus_keep_ghost))]
//! The parent fixture supplies real prepared programs and compiler traces.
use super::*;
use std::collections::BTreeMap;

const SCOPE_INPUT: &str = r#"[{"modulePath":"A.lean","inputModules":["I"]},{"modulePath":"B.lean","inputModules":["Never"]}]"#;
const CLAIM: &str = r#"[{"claimGid":"a","claimModule":"C","claimSelector":"b","claimSourcePath":"C.lean","claimSourceSha256":"c","modulePath":"B.lean","resultGid":"d","resultModule":"B","resultSelector":"e"}]"#;

fn claims(multi: bool) -> String {
    if !multi {
        return CLAIM.to_string();
    }
    // Two independent obligations on B. The second makes D mandatory
    // even though it is also an ordinary import.
    let mut rows: Vec<Value> = serde_json::from_str(CLAIM).unwrap();
    let mut extra = rows[0].clone();
    extra["claimModule"] = json!("D");
    extra["claimSourcePath"] = json!("D.lean");
    rows.push(extra);
    serde_json::to_string(&rows).unwrap()
}

pub(super) fn environment() {
    assert_eq!(env::var("FULL_BUILD").unwrap(), "0");
    assert_eq!(env::var("GIT_COMMON_DIR").unwrap(), "inherited git");
    for key in [SCOPE, UTILITY, "STRATALINT_LEAN_PRODUCER_DLL"] {
        assert!(env::var_os(key).is_none(), "{key}");
    }
    let lock = fs::File::open("writer.lock").unwrap();
    assert!(matches!(lock.try_lock(), Err(fs::TryLockError::WouldBlock)));
}

pub(super) fn publication() {
    environment();
    let multi = env::var("CASE").unwrap() == "compiled multiple";
    assert_eq!(
        env::args().skip(1).collect::<Vec<_>>(),
        [
            "lean-utility-input",
            "--with-scope",
            "--targets",
            if multi { "A E" } else { "A" }
        ]
    );
    event("publication");
    match env::var("CASE").unwrap().as_str() {
        "compiled utility exit" => {
            println!("before failure");
            eprintln!("failed reader");
            process::exit(37);
        }
        "compiled utility extra" => println!("[]"),
        _ => (),
    }
    println!("{}\n{SCOPE_INPUT}", claims(multi));
}

fn imports(name: &str) -> Vec<String> {
    let mut names: Vec<_> = match name {
        "A" => vec!["I", "C", "B", "Outside", "Lib", "B"],
        "B" => vec!["Ignore000", "A", "C", "D"],
        "I" => vec!["D"],
        "Outside" => vec!["S"],
        "Lib" => vec!["E"],
        "C" => vec!["A"],
        _ => vec![],
    }
    .into_iter()
    .map(String::from)
    .collect();
    if name == "A" {
        names.extend((0..124).map(|i| format!("Ignore{i:03}")));
    }
    names
}

fn module_source(root: &Path, name: &str) -> PathBuf {
    match name {
        "Lib" => root.join(".lake/packages/Lib.lean"),
        "Outside" => PathBuf::from(env::var_os("EXTERNAL_SOURCE").unwrap()),
        _ => root.join(format!("{name}.lean")),
    }
}

pub(super) fn respond(root: &Path, value: &Value, case: &str) -> Value {
    let requests: Vec<(String, bool)> = serde_json::from_value(value.clone()).unwrap();
    assert!(!requests.is_empty() && requests.len() <= 128);
    event(&format!("scope {value}"));
    let mut rows = Vec::new();
    for (name, required) in requests {
        if name.starts_with("Ignore") {
            assert!(!required);
            rows.push(
                json!([{"workspace":false,"target":false,"source":null,"olean":null},null,null]),
            );
            continue;
        }
        let source = module_source(root, &name);
        let mut location = json!({"workspace":!matches!(name.as_str(),"C"|"I"),"target":true,"source":source,"olean":olean(root,&name)});
        if !required && name == "C" {
            rows.push(json!([location, null, null]));
            continue;
        }
        let edges: Vec<_> = imports(&name)
            .iter()
            .map(|n| json!([n, true, false, false]))
            .collect();
        let mut header = json!([
            [true, edges],
            [null, [hex(LEAN), hex(NIL), hex(2), hex(3), hex(4), hex(5)]]
        ]);
        let mut resolved = json!(source);
        if name == "B" {
            header[0][0] = json!(false);
            header[1][0] = json!(hex(PLATFORM));
        }
        if name == "C" {
            assert!(required);
            match case {
                "compiled changed" => location["olean"] = json!(olean(root, "D")),
                "compiled transient configuration" => {
                    write(&root.join(REG).join(".lake/package-overrides.json"), "[]")
                }
                "compiled bad configuration" => header[1][1][3] = json!("broken"),
                "compiled stale" => header = Value::Null,
                "compiled wrong header" => header[0][1][0][1] = json!(1),
                "compiled wrong source" => resolved = json!(root.join("D.lean")),
                "compiled early EOF" => process::exit(0),
                _ => (),
            }
        } else if name == "A" {
            match case {
                "compiled missing olean" => location["olean"] = Value::Null,
                "compiled no target" => location["target"] = json!(false),
                "compiled no source" => resolved = Value::Null,
                "compiled short" => continue,
                "compiled extra" => rows.push(json!([location, resolved, header])),
                "compiled missing file" => location["olean"] = json!(olean(root, "Missing")),
                _ => (),
            }
        }
        rows.push(json!([location, resolved, header]));
    }
    json!(rows)
}

fn accepted(root: &Path, dir: &Path, events: &[&str], cold: bool, multi: bool) {
    let (ordinary, tail) = events.split_at(
        events
            .iter()
            .position(|&line| line == "publication")
            .unwrap(),
    );
    assert_eq!(tail.last(), Some(&"EOF"));
    let mut program = ordinary.to_vec();
    program.push("EOF");
    let hashes: &[&str] = if cold {
        &["reportInspector", "inputDiscovery"]
    } else {
        &[]
    };
    check_events(root, &program, hashes, "compiled");
    let mut batches = Vec::new();
    let mut seen: BTreeMap<String, Vec<bool>> = BTreeMap::new();
    for line in &tail[1..tail.len() - 1] {
        let batch: Vec<(String, bool)> =
            serde_json::from_str(line.strip_prefix("scope ").unwrap()).unwrap();
        batches.push(batch.len());
        for (name, required) in batch {
            seen.entry(name).or_default().push(required);
        }
    }
    if multi {
        assert_eq!(batches, [2, 128, 1, 3]);
        assert_eq!(seen["E"], [true]);
        assert_eq!(seen["D"], [true]);
    } else {
        assert_eq!(batches, [1, 128, 1, 4]);
        assert_eq!(seen["D"], [false]);
        assert_eq!(seen["E"], [false]);
    }
    assert_eq!(seen.len(), 133);
    assert_eq!(seen["A"], [true]);
    assert_eq!(seen["I"], [true]);
    assert_eq!(seen["C"], [false, true]);
    assert_eq!(seen["Ignore000"], [false]);
    assert!(seen
        .iter()
        .all(|(k, v)| matches!(k.as_str(), "A" | "I" | "C" | "D" | "E") || v == &[false]));
    let mut a = vec!["B".to_owned(), "C".into(), "I".into()];
    a.extend((0..124).map(|i| format!("Ignore{i:03}")));
    a.extend(["Lib".to_owned(), "Outside".into()]);
    let row = |module: &str, imports: Value| json!({"module":module,"source_path":format!("{module}.lean"),"imports":imports});
    let dependencies = vec![
        row("A", json!(a)),
        row("B", json!(["A", "C", "D", "Ignore000"])),
        row("C", json!(["A"])),
        row("D", json!([])),
        row("E", json!([])),
        row("I", json!(["D"])),
        row("S", json!([])),
    ];
    let modules: Vec<_> = [0, 1, 4, 5].iter().map(|&i| &dependencies[i]).collect();
    let actual: Value =
        serde_json::from_slice(&fs::read(dir.join("selected-modules.json")).unwrap()).unwrap();
    let expected = if multi { vec!["A", "E"] } else { vec!["A"] };
    assert_eq!(
        actual,
        json!({"roots":expected,"modules":modules,"dependencies":dependencies})
    );
    let claim = claims(multi);
    for (path, data) in [
        ("utility-input.json", claim.as_str()),
        ("logs/utility.stdout.log", claim.as_str()),
        ("logs/utility-scope.stdout.log", SCOPE_INPUT),
    ] {
        assert_eq!(
            fs::read_to_string(dir.join(path)).unwrap(),
            format!("{data}\n")
        );
    }
    for phase in ["utility", "utility-scope", "scope"] {
        assert_eq!(
            fs::read(dir.join(format!("logs/{phase}.exit.log"))).unwrap(),
            b"0\n"
        );
    }
}

pub(super) fn exercise(root: &Path) {
    let external = tempfile::tempdir().unwrap();
    let external = external.path().canonicalize().unwrap().join("Outside.lean");
    for name in [
        "A", "B", "C", "D", "E", "I", "S", "Outside", "Lib", "Unused",
    ] {
        let file = match name {
            "Outside" => external.clone(),
            "Lib" => root.join(".lake/packages/Lib.lean"),
            _ => root.join(format!("{name}.lean")),
        };
        write(&file, name);
        write(&olean(root, name), name);
    }
    let decl = root.join("lean-report-inputs.json");
    let mut data: Value = serde_json::from_slice(&fs::read(&decl).unwrap()).unwrap();
    let files = |names: &[&str]| json!({"include":names.iter().map(|p|json!({"pattern":format!("{p}.lean"),"optional":false})).collect::<Vec<_>>(),"exclude":[]});
    data["report_modules"] = files(&["A", "B", "E", "I", "Unused"]);
    data["dependency_sources"] = files(&["C", "D", "S"]);
    write(&decl, data.to_string());
    let lock = fs::File::open(root.join("writer.lock")).unwrap();
    lock.try_lock_shared().unwrap();
    let memo = root.join(BUILD).join(MEMO);
    let snapshot = || {
        memo.exists()
            .then(|| (memo_record(&memo), fs::read(&memo).unwrap()))
    };
    let run = |case: &str, code: i32| {
        let batch = tempfile::tempdir_in(root).unwrap();
        let dir = batch.path().join("selected scope");
        let before = snapshot();
        write(&root.join("events"), b"");
        let pid = root.join("compiled-reader");
        if pid.exists() {
            fs::remove_file(&pid).unwrap();
        }
        let exe = env::var_os("REPORT_PREPARE_BINARY")
            .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-report-prepare").into());
        let start = Instant::now();
        let multi = case == "multiple";
        let result = Command::new(fs::canonicalize(exe).unwrap())
            .current_dir(root)
            .env_clear()
            .env("HOST", root)
            .env("CASE", format!("compiled {case}"))
            .env("LEAN", root.join("tool chain/bin/lean"))
            .env("PATH", root.join("empty"))
            .env(
                "TRURETURING_COMPILER_PUBLICATION",
                env::current_exe().unwrap(),
            )
            .env("EXTERNAL_SOURCE", &external)
            .env("FULL_BUILD", "1")
            .env("GIT_COMMON_DIR", "inherited git")
            .env(SCOPE, "old")
            .env(UTILITY, "old")
            .env("STRATALINT_LEAN_PRODUCER_DLL", "old")
            .args([
                "discover-report-scope",
                "--prebuilt",
                if multi { "E A E" } else { " A\tA" },
            ])
            .arg(&dir)
            .output()
            .unwrap();
        let elapsed = start.elapsed();
        let events = fs::read_to_string(root.join("events")).unwrap();
        let err = String::from_utf8_lossy(&result.stderr);
        assert_eq!(
            result.status.code(),
            Some(code),
            "{case}: {result:?}\n{events}"
        );
        assert!(
            result.stdout.is_empty() && !err.contains("panicked"),
            "{case}: {result:?}"
        );
        assert_eq!(snapshot(), before, "changed memo in {case}");
        let id = fs::read_to_string(pid).unwrap().parse::<i32>().unwrap();
        assert!(id > 0);
        assert_eq!(unsafe { libc::kill(id, 0) }, -1);
        assert_eq!(io::Error::last_os_error().raw_os_error(), Some(libc::ESRCH));
        assert_eq!(
            fs::read_dir(batch.path()).unwrap().count(),
            usize::from(code == 0),
            "{case}"
        );
        if code == 0 {
            accepted(
                root,
                &dir,
                &events.lines().collect::<Vec<_>>(),
                before.is_none(),
                multi,
            );
            assert!(err.contains("phase=scope status=completed exit=0"));
        } else {
            assert!(!dir.exists() && !err.is_empty());
            match case {
                "changed" => assert!(err.contains("module location changed"), "{err}"),
                "short" | "extra" => {
                    assert!(err.contains("incomplete compiled scope reply"), "{err}")
                }
                "transient configuration" | "late registration" | "late source" => {
                    assert!(err.contains("changed program input"), "{err}")
                }
                "missing file" | "wrong source" => {
                    assert!(err.contains("invalid compiled module paths"), "{err}")
                }
                _ => (),
            }
            if case.starts_with("utility") {
                assert!(!events.contains("scope ["));
            }
            if code == 37 {
                assert!(err.contains("before failure\nfailed reader\n"));
            }
        }
        println!("compiled {case} exit={code} elapsed={elapsed:?}");
    };
    let saved = root.join("saved-memo");
    fs::rename(&memo, &saved).unwrap();
    run("cold", 0);
    fs::rename(&saved, &memo).unwrap();
    run("warm", 0);
    run("multiple", 0);
    for case in [
        "utility exit",
        "utility extra",
        "short",
        "extra",
        "changed",
        "stale",
        "wrong header",
        "missing olean",
        "missing file",
        "bad configuration",
        "no target",
        "no source",
        "wrong source",
        "early EOF",
        "reader exit",
        "late source",
        "late registration",
        "transient configuration",
    ] {
        run(case, if case == "utility exit" { 37 } else { 2 });
        if case == "late source" {
            write(&root.join("A.lean"), "A");
        }
        if case == "late registration" {
            write(&decl, data.to_string());
        }
        if case == "transient configuration" {
            let overrides = root.join(REG).join(".lake/package-overrides.json");
            if overrides.exists() {
                fs::remove_file(overrides).unwrap();
            }
        }
        run("restored", 0);
    }
}
