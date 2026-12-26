#![cfg(not(verus_keep_ghost))]
//! A private discovery and a Rust stand-in for the installed capture reader.
use super::*;
use flate2::{write::GzEncoder, Compression};

const WIDE: &str = "1234567890123456789012345678";
const KEY: &str = "STRATALINT_REPORT_FACT_SELECTION";
const A: &str = "D5.A";
const B: &str = "D5.B";
const C: &str = "D5.C";
const D: &str = "D5.D";
const ALL: [&str; 4] = [A, B, C, D];

pub(super) fn graph() -> Value {
    let rows = ALL.map(|name| {
        let imports = match name {
            A => vec!["Helper"],
            B => vec![A,C],
            C => vec![D],
            D => vec![C],
            _ => unreachable!(),
        };
        json!({"module": name, "source_path":format!("{}.lean", name.replace('.',"/")), "imports":imports})
    });
    let mut deps = rows.to_vec();
    deps.push(json!({"module":"Helper","source_path":"Helper.lean","imports":[B]}));
    json!({"roots":[A],"modules":rows,"dependencies":deps})
}

pub(super) fn fact(name: &str) -> Value {
    let mut header = graph()["dependencies"]
        .as_array()
        .unwrap()
        .iter()
        .find(|v| v["module"] == name)
        .unwrap()
        .clone();
    header["source_sha256"] = json!(format!("sha256:{}", "0".repeat(64)));
    let decl = declaration("a", header["source_path"].as_str().unwrap());
    let mut row = header.clone();
    row["declarations"] = json!([decl]);
    let digest = digest_row(&row.to_string().replace("\":", "\": ").replace(',', ", "));
    json!({"header":header,"axioms":[[]],"declarations":[["a","a","def",true,0,decl["statement_id"],decl["type_sha256"]]],
        "origin":{"module":name,"report_sha256":digest,"producer_sources_sha256":"b".repeat(64),"inspector_executable_sha256":"c".repeat(64),
          "input_projection":{"module":name,"schema":"stratalint-judge-input-projection-v1","inputs":[]}}})
}
pub(super) fn bundle(name: &str) -> Value {
    json!({"schema":"lean-report-root-facts-v1","module":name,"input":"a".repeat(64),"facts":{(name):fact(name)}})
}

pub(super) fn gzip(path: &Path, data: impl AsRef<[u8]>) {
    let mut encoder = GzEncoder::new(File::create(path).unwrap(), Compression::fast());
    encoder.write_all(data.as_ref()).unwrap();
    encoder.finish().unwrap();
}

pub(super) fn exercise(binary: &Path) {
    let tmp = tempfile::Builder::new()
        .prefix("direct facts ")
        .tempdir()
        .unwrap();
    let root = tmp.path().canonicalize().unwrap();
    fixture(&root, "");
    let guard = File::open(root.join("guard")).unwrap();
    fcntl_setfd(&guard, FdFlags::empty()).unwrap();
    let selector = root.join("fixed").join(SELECTOR);
    fs::copy(env::current_exe().unwrap(), &selector).unwrap();
    let dir = root.join("discovery");
    let cache = root.join(".lake/build/lean-inspector/report-facts");
    fs::create_dir_all(&cache).unwrap();
    fs::create_dir(dir.join("logs")).unwrap();
    let input = dir.join("logs/utility-scope.stdout.log");
    let manifest = root.join("selected facts.json");
    let path = |name: &str| cache.join(format!("{name}.json.gz"));
    for name in ["B", "C", "D"] {
        fs::write(root.join(format!("D5/{name}.lean")), "original").unwrap();
    }
    fs::write(dir.join(SCOPE), graph().to_string()).unwrap();
    let mut edges = vec![
        json!({"modulePath":"D5/A.lean","inputModules":[B]}),
        json!({"modulePath":"D5/B.lean","inputModules":[C]}),
        json!({"modulePath":"D5/C.lean","inputModules":[D]}),
    ];
    let ordered = serde_json::to_vec(&edges).unwrap();
    let mut keys = json!({});
    for name in ALL.into_iter().chain(["Helper"]) {
        keys[name] = json!("a".repeat(64));
    }
    let selection = |keys: &Value| {
        json!({"schema":"lean-report-fact-selection-v1","keys":keys,"rows":{"D5.A":"b".repeat(64)}})
            .to_string()
    };
    let healthy = || {
        fs::write(&input, &ordered).unwrap();
        fs::write(&manifest, selection(&keys)).unwrap();
        for name in ALL {
            gzip(&path(name), bundle(name).to_string());
        }
    };
    let count = std::cell::Cell::new(0usize);
    let run = |label: &str, selection: Option<&Path>, failure: &str| {
        fs::write(root.join("calls"), "").unwrap();
        let mut cmd = Command::new(binary);
        cmd.current_dir(&root)
            .env_clear()
            .env("PATH", root.join("bad"))
            .env("ROOT", &root)
            .env("REPORT_CASE", format!("facts {label}"))
            .env("GIT_COMMON_DIR", "inherited git")
            .env("LEAN_PATH", "chosen")
            .env("GUARD", guard.as_raw_fd().to_string())
            .env("STRATALINT_LEAN_PRODUCER_DLL", "must not run")
            .env("STRATALINT_LEAN_SCOPE_SELECTOR", &selector)
            .args(["protected-facts", A])
            .arg(&dir);
        if let Some(file) = selection {
            cmd.env(KEY, file);
        }
        if label == "unwritable stdout" {
            cmd.stdout(File::open(&manifest).unwrap());
        }
        let start = Instant::now();
        let out = cmd.output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        let code = out.status.code().unwrap();
        println!(
            "protected {label} exit={code} elapsed={:?}",
            start.elapsed()
        );
        count.set(count.get() + 1);
        assert_eq!(
            code,
            if failure.is_empty() { 0 } else { 2 },
            "{label}: {stderr}"
        );
        assert_eq!(fs::read(root.join("calls")).unwrap(), b"C");
        assert_eq!(
            fs::read(dir.join(SCOPE)).unwrap(),
            graph().to_string().as_bytes()
        );
        if failure.is_empty() {
            assert!(stderr.is_empty(), "{stderr}");
            if label == "wide" {
                let text = std::str::from_utf8(&out.stdout).unwrap();
                let token = "9".repeat(4300);
                assert!(text.contains(&format!("[{token}]")));
                return serde_json::from_str(&text.replace(&token, "1")).unwrap();
            }
            if label == "opaque" {
                let text = std::str::from_utf8(&out.stdout).unwrap();
                assert!(text.contains(&format!("[{WIDE},1e-07]")));
            }
            serde_json::from_slice::<Value>(&out.stdout).unwrap()
        } else {
            assert!(
                out.stdout.is_empty() && stderr.contains(failure),
                "{label}: {stderr}"
            );
            Value::Null
        }
    };
    let ok = |label: &str| run(label, Some(&manifest), "");
    let check = |v: &Value| {
        assert_eq!(v["selected"], true);
        assert_eq!(v["roots"], json!([A, B]));
        assert_eq!(v["hits"], json!([A, B, C]));
        assert_eq!(v["missing"], json!([D]));
        assert_eq!(v["modules"].as_object().unwrap().len(), 3);
        for name in [A, B, C] {
            let source = fact(name);
            let mut expected = source["header"].clone();
            expected["declarations"] =
                json!([declaration("a", expected["source_path"].as_str().unwrap())]);
            assert_eq!(
                v["modules"][name],
                json!({"row":expected,"origin":source["origin"]})
            );
        }
    };
    healthy();
    let baseline = ok("ordered");
    check(&baseline);
    edges.reverse();
    fs::write(&input, serde_json::to_vec(&edges).unwrap()).unwrap();
    assert_eq!(ok("reversed"), baseline);
    let recover = || {
        healthy();
        assert_eq!(ok("restored"), baseline);
    };
    let reject = |label: &str, text: &str| {
        run(label, Some(&manifest), text);
        recover();
    };
    reject("unwritable stdout", "lean-report-scoped");
    fs::remove_file(&input).unwrap();
    fs::write(&manifest, selection(&json!({}))).unwrap();
    for plan in [
        run("absent", None, ""),
        run("empty", Some(Path::new("")), ""),
        ok("no keys"),
    ] {
        assert_eq!(
            plan,
            json!({"selected":false,"hits":[],"roots":[A],"missing":ALL,"modules":{}})
        );
    }
    healthy();
    fs::write(&manifest, selection(&json!({"Other":"e".repeat(64)}))).unwrap();
    assert_eq!(
        ok("zero hits"),
        json!({"selected":true,"hits":[],"roots":[A,B],"modules":{},"missing":ALL})
    );
    fs::write(&manifest, selection(&json!({"Helper":"a".repeat(64)}))).unwrap();
    gzip(&path("Helper"), bundle("Helper").to_string());
    assert_eq!(
        ok("no covered members"),
        json!({"selected":true,"hits":["Helper"],"roots":[A,B],"modules":{},"missing":ALL})
    );
    fs::remove_file(path("Helper")).unwrap();
    healthy();
    fs::remove_file(path(C)).unwrap();
    let miss = ok("missing bundle");
    assert_eq!(miss["hits"], json!([A, B, D]));
    assert_eq!(miss["missing"], json!([C]));
    for field in ["schema", "input", "module"] {
        let mut stale = bundle(C);
        stale[field] = json!("other");
        // The first mismatch is enough. Later address fields may be absent.
        if field == "schema" {
            stale.as_object_mut().unwrap().remove("input");
        }
        if field != "module" {
            stale.as_object_mut().unwrap().remove("module");
        }
        stale.as_object_mut().unwrap().remove("facts");
        gzip(&path(C), stale.to_string());
        assert_eq!(ok(field), miss);
    }
    fs::remove_file(path(D)).unwrap();
    assert_eq!(ok("cycle")["hits"], json!([A, B]));
    healthy();
    let mut combined = bundle(C);
    combined["facts"][D] = fact(D);
    gzip(&path(C), combined.to_string());
    fs::write(path(D), "must never open").unwrap();
    let all = ok("stop at first hit");
    assert_eq!(all["hits"], json!([A, B, C]));
    assert_eq!(all["missing"], json!([]));
    assert_eq!(all["modules"][D]["origin"], fact(D)["origin"]);
    healthy();
    let mut rich = bundle(A);
    rich["facts"][A]["declarations"][0][4] = json!(1);
    rich["facts"][A]["axioms"] = json!([["unused"], ["Classical.choice", "propext"]]);
    rich["facts"][A]["header"]["information_templates"] =
        json!({"inventory":[],"records":["values"],"registered":[],"schema_version":1});
    let rich_bytes = rich
        .to_string()
        .replace("\"values\"", &format!("{WIDE},1e-07"));
    gzip(&path(A), rich_bytes);
    assert_eq!(
        ok("opaque")["modules"][A]["row"]["declarations"][0]["axioms"],
        json!(["Classical.choice", "propext"])
    );
    let wide = |digits: usize| rich.to_string().replace("\"values\"", &"9".repeat(digits));
    gzip(&path(A), wide(4300));
    assert_eq!(ok("wide")["hits"], json!([A, B, C]));
    gzip(&path(A), wide(4301));
    reject("oversized integer", "invalid fact integer");
    let mut large = bundle(B);
    let note = "x".repeat(1024 * 1024);
    large["facts"][B]["header"]["information_templates"] =
        json!({"inventory":[],"records":[note],"registered":[],"schema_version":1});
    gzip(&path(B), large.to_string());
    let selected = ok("one MiB");
    assert_eq!(
        selected["modules"][B]["row"]["information_templates"]["records"][0],
        note
    );
    healthy();
    let mut first = bundle(A);
    first["facts"]["Helper"] = fact("Helper");
    gzip(&path(A), first.to_string());
    let mut second = bundle(B);
    second["facts"]["Helper"] = fact("Helper");
    gzip(&path(B), second.to_string());
    assert_eq!(ok("shared origin"), baseline);
    second["facts"]["Helper"]["origin"]["report_sha256"] = json!("f".repeat(64));
    gzip(&path(B), second.to_string());
    reject(
        "outside conflict",
        "cached report inputs disagree on Helper",
    );
    fs::write(&manifest, "malformed selection").unwrap();
    reject("failed", "capture refused");
    reject("changed", "changed program input");
    fs::write(
        &manifest,
        r#"{"schema":"lean-report-fact-selection-v1","keys":{},"ke\u0079s":{}}"#,
    )
    .unwrap();
    reject("duplicate manifest", "duplicate JSON field");
    for key in [
        json!({"unused":"A".repeat(64)}),
        json!({"../A":"a".repeat(64)}),
        json!({"D5.A":null}),
    ] {
        fs::write(&manifest, selection(&key)).unwrap();
        reject("bad address", "invalid restored report fact address");
    }
    fs::write(&manifest, r#"{"keys":{}}"#).unwrap();
    reject("bad schema", "invalid restored report fact selection");
    fs::write(&input, r#"[{"modulePath":"A","inputModules":["/bad"]}]"#).unwrap();
    reject("bad edges", "invalid authoritative utility scope input");
    let mut damaged = fs::read(path(A)).unwrap();
    damaged.pop();
    fs::write(path(A), damaged).unwrap();
    reject("truncated gzip", "lean-report-scoped");
    gzip(
        &path(A),
        bundle(A)
            .to_string()
            .replace("{\"axioms\":", "{\"axioms\":[],\"axioms\":"),
    );
    reject("duplicate field", "duplicate JSON field");
    let nested = rich
        .to_string()
        .replace("\"values\"", r#"{"name":1,"n\u0061me":2}"#);
    gzip(&path(A), nested);
    reject("duplicate template key", "duplicate JSON field");
    fs::remove_file(&manifest).unwrap();
    reject("absent file", "selected facts.json");
    fs::remove_file(path(C)).unwrap();
    fs::create_dir(path(C)).unwrap();
    run(
        "wrong file kind",
        Some(&manifest),
        "expected regular report fact input",
    );
    fs::remove_dir(path(C)).unwrap();
    recover();
    let mut incomplete = bundle(A);
    incomplete["facts"] = json!({});
    gzip(&path(A), incomplete.to_string());
    reject("missing root", "missing report root facts");
    for field in ["module", "input", "schema"] {
        let mut bad = bundle(A);
        bad.as_object_mut().unwrap().remove(field);
        gzip(&path(A), bad.to_string());
        reject("incomplete address", "missing report fact");
    }
    let mut bad = bundle(A);
    bad["facts"][A]["declarations"][0][4] = json!(1);
    gzip(&path(A), bad.to_string());
    reject("bad index", "invalid axiom index");
    let mut bad = bundle(A);
    bad["facts"][A]["declarations"][0] = json!([]);
    gzip(&path(A), bad.to_string());
    reject("short row", "invalid compact declaration");
    let mut bad = bundle(A);
    bad["facts"][A]["origin"] = json!({});
    gzip(&path(A), bad.to_string());
    reject("missing provenance", "missing report origin digest");
    let mut bad = bundle(A);
    bad["facts"][A]["header"]["module"] = json!("D5.B");
    gzip(&path(A), bad.to_string());
    reject("wrong row", "mismatched fact header");
    for (field, value) in [("module", "D5.B"), ("report_sha256", "")] {
        let mut bad = bundle(A);
        bad["facts"][A]["origin"][field] = json!(value);
        gzip(&path(A), bad.to_string());
        reject("wrong origin", "invalid module production origin");
    }
    println!("protected: {} cases passed", count.get());
}
