#![cfg(not(verus_keep_ghost))]
//! Read the live entries under an actual candidate guard. The prepared
//! fixture independently supplies the known classifier inputs and hashes.
use super::*;
use sha2::{Digest, Sha256};

const BASE: &str = ".lake/build/lean-inspector";
const LIVE: &str = ".lake/build/lean-inspector/judge-inputs";
const LOCK: &str = "report-candidates.lock";

pub(super) fn on_eof(root: &Path, case: &str) {
    let lock = fs::File::open(root.join(BASE).join(LOCK)).unwrap();
    assert!(matches!(lock.try_lock(), Err(fs::TryLockError::WouldBlock)));
    lock.try_lock_shared().unwrap();
    lock.unlock().unwrap();
    let dir = root.join(LIVE);
    match case {
        "direct projection late receipt" | "direct projection new receipt" => {
            write(&dir.join("A.projection-receipt.json"), "{}")
        }
        "direct projection restore late proof" => write(
            &root
                .join(BASE)
                .join("report-candidates/A.classification.json"),
            "{}",
        ),
        "direct projection restore late value" => write(&dir.join("A.json"), "{}"),
        "direct projection restore late trace" => write(&dir.join("A.json.trace"), "stale"),
        "direct projection late program" => {
            let alias = root.join("selected-discovery");
            fs::remove_file(&alias).unwrap();
            std::os::unix::fs::symlink(binary(root, "reportInspector"), alias).unwrap();
        }
        "direct projection late data" => write(&dir.join("A.json"), "{}"),
        "direct projection late sidecar" => write(&dir.join("A.json.hash"), "changed"),
        "direct projection late trace" => write(&dir.join("A.json.trace"), "{}"),
        _ => (),
    }
}

pub(super) fn row(name: &str, judged: bool) -> Value {
    let inputs = if judged {
        json!([{"owner":name,"name":"T","type":"LeanInformationAudit.Contract.RootCatalog"}])
    } else {
        json!([])
    };
    json!({"module":name,"schema":"stratalint-judge-input-projection-v1","inputs":inputs})
}

pub(super) fn proof(root: &Path, item: &Value, bytes: &[u8]) -> Value {
    let program = fs::read(binary(root, "inputDiscovery")).unwrap();
    json!({"algorithm":"stratalint-judge-input-types-v2","module":item["module"],
        "compiler_inputs":item["classification"]["depHash"],"discovery_sha256":format!("{:x}",Sha256::digest(program)),
        "projection_sha256":format!("{:x}",Sha256::digest(bytes))})
}

pub(super) fn hit(item: &Value, evidence: &str, projection: &Value) -> Value {
    let mut result = item.clone();
    result["live"] = json!({"evidence":evidence,"projection":projection,"judged":projection["inputs"]!=json!([])});
    result
}

pub(super) fn exercise(root: &Path, run: &impl Fn(&str, &str) -> Value, a: Value, b: Value) {
    let live = root.join(LIVE);
    let data = live.join("A.json");
    let direct = live.join("A.projection-receipt.json");
    let trace = live.join("A.json.trace");
    let hash = live.join("A.json.hash");
    let lock = root.join(BASE).join(LOCK);
    let empty = row("A", false);
    let full = row("A", true);
    let bytes = format!("{}\n", full);
    let receipt = proof(root, &a, bytes.as_bytes());
    let mut lake = json!({"synthetic":false,"outputs":null,"schemaVersion":"2025-09-10",
        "log":[{"message":"stdout:\nLEAN_INSPECTOR_DISCOVER module=A inputs=0"}],
        "inputs":a["classification"]["inputs"],"depHash":a["classification"]["depHash"]});
    lake["inputs"][1][1][0][0] = json!("old\\root\\A.olean");
    let check = |label: &str, expected: Value| {
        let snapshot = || {
            [&data, &direct, &trace, &hash]
                .map(|p| fs::read(p).ok().map(|bytes| (bytes, memo_record(p))))
        };
        let before = snapshot();
        let result = run(&format!("projection {label}"), "");
        assert_eq!(result, json!([expected]), "{label}");
        assert_eq!(snapshot(), before, "cache changed in {label}");
        fs::File::open(&lock).unwrap().try_lock().unwrap();
    };
    let restore = || {
        write(&data, &bytes);
        write(&direct, receipt.to_string());
        check("direct hit", hit(&a, "direct", &full));
    };
    restore();
    write(&data, full.to_string());
    check("whitespace changed", a.clone());
    restore();
    for (key, value) in [
        ("module", json!("Z")),
        ("algorithm", json!("other")),
        ("extra", json!(true)),
        ("discovery_sha256", json!("1".repeat(64))),
        ("compiler_inputs", json!(hex(NIL))),
        ("projection_sha256", json!("0".repeat(64))),
    ] {
        let mut invalid = receipt.clone();
        invalid[key] = value;
        write(&direct, invalid.to_string());
        check(key, a.clone());
    }
    for key in ["type", "name", "owner", "duplicate", "extra"] {
        let mut invalid = full.clone();
        match key {
            "duplicate" => invalid["inputs"] = json!([full["inputs"][0], full["inputs"][0]]),
            "extra" => invalid["extra"] = json!(1),
            _ => invalid["inputs"][0][key] = json!(""),
        }
        let raw = invalid.to_string();
        write(&data, &raw);
        write(&direct, proof(root, &a, raw.as_bytes()).to_string());
        check(&format!("invalid {key}"), a.clone());
    }
    restore();
    std::os::unix::fs::symlink(
        binary(root, "inputDiscovery"),
        root.join("selected-discovery"),
    )
    .unwrap();
    for (label, error) in [
        ("late program", "changed program input"),
        ("wrong program", "different input discovery"),
        ("no program", "missing prepared input discovery"),
        ("late data", "changed program input"),
        ("late receipt", "changed program input"),
    ] {
        run(&format!("projection {label}"), error);
        restore();
    }
    write(&data, empty.to_string());
    write(&trace, lake.to_string());
    write(&hash, file_hash(&data));
    write(
        &direct,
        proof(root, &a, empty.to_string().as_bytes()).to_string(),
    );
    check("direct empty", hit(&a, "direct", &empty));
    write(&direct, "{}");
    check("stale receipt masks lake", a.clone());
    write(&direct, b"{");
    check("broken receipt masks lake", a.clone());
    fs::remove_file(&direct).unwrap();
    let zero = || {
        write(&trace, lake.to_string());
        write(&data, empty.to_string());
        write(&hash, file_hash(&data));
        check("lake empty", hit(&a, "lake-zero", &empty));
    };
    zero();
    write(&data, &bytes);
    write(&hash, file_hash(&data));
    check("count cannot cover entries", a.clone());
    zero();
    write(&hash, format!("{}\n", file_hash(&data)));
    check("hash newline", a.clone());
    zero();
    // Keep the correct prefix but extend the file without allocating
    // the apparent size in the test. Exercise stale and matching trees.
    fs::OpenOptions::new()
        .write(true)
        .open(&hash)
        .unwrap()
        .set_len(64 * 1024 * 1024)
        .unwrap();
    for stale in [true, false] {
        let mut tree = lake.clone();
        if stale {
            tree["inputs"][1][0] = json!("wrong label");
        }
        write(&trace, tree.to_string());
        let label = if stale {
            "projection stale sparse"
        } else {
            "projection sparse"
        };
        assert_eq!(run(label, ""), json!([a]));
        assert_eq!(fs::metadata(&hash).unwrap().len(), 64 * 1024 * 1024);
    }
    zero();
    for (key, value) in [
        (
            "/log/0/message",
            json!("stdout:\nLEAN_INSPECTOR_DISCOVER module=A inputs=0\n"),
        ),
        ("/log", json!([null, lake["log"][0]])),
        ("/inputs/1/0", json!("A:importArts")),
        ("/inputs/1/1/0/0", json!("notA.olean")),
        ("/outputs", json!("present")),
        ("/synthetic", json!(true)),
        ("/depHash", json!(hex(NIL))),
    ] {
        let mut damaged = lake.clone();
        *damaged.pointer_mut(key).unwrap() = value;
        write(&trace, damaged.to_string());
        check(key, a.clone());
    }
    zero();
    let mut logged = lake.clone();
    logged["log"] = json!([lake["log"][0], null]);
    write(&trace, logged.to_string());
    check("count before malformed log", hit(&a, "lake-zero", &empty));
    for label in ["late trace", "late sidecar", "new receipt"] {
        run(&format!("projection {label}"), "changed program input");
        if direct.exists() {
            fs::remove_file(&direct).unwrap();
        }
        zero();
    }
    let other = row("B", true);
    let raw = other.to_string();
    write(&live.join("B.json"), &raw);
    write(
        &live.join("B.projection-receipt.json"),
        proof(root, &b, raw.as_bytes()).to_string(),
    );
    let partial = run("projection partial", "");
    assert_eq!(partial[0], hit(&b, "direct", &other));
    assert_eq!(partial[1]["module"], "C");
    assert!(partial[1].get("live").is_none());
    assert_eq!(partial.as_array().unwrap().len(), 2);
    recovery::exercise(root, run, &a);
}
