#![cfg(not(verus_keep_ghost))]
//! Restored classifications as consumed by the direct producer.
use super::*;
use projection::{hit, proof, row};

pub(super) fn exercise(root: &Path, run: &impl Fn(&str, &str) -> Value, item: &Value) {
    let base = root.join(".lake/build/lean-inspector");
    let dir = base.join("judge-inputs");
    let live = dir.join("A.json");
    let receipt = dir.join("A.projection-receipt.json");
    let trace = dir.join("A.json.trace");
    let hash = dir.join("A.json.hash");
    let adjacent = dir.join("A.json.classification.json");
    let restored = base.join("report-candidates/A.classification.json");
    let empty = row("A", false);
    let mut full = row("A", true);
    full["inputs"][0]["name"] = json!("α𝄞");
    let canonical = concat!(
        r#"{"inputs": [{"name": "α\uD834\uDD1E", "owner": "A", "type": "LeanInformationAudit.Contract.RootCatalog"}], "#,
        r#""module": "A", "schema": "stratalint-judge-input-projection-v1"}"#,
        "\n"
    );
    let issued = |value: &Value| {
        json!({"algorithm":"stratalint-judge-input-types-v2","module":"A",
        "compiler_inputs":item["classification"]["depHash"],"projection":value})
    };
    let program = proof(root, item, &[]);
    let mut bound = issued(&full);
    bound["discovery_sha256"] = program["discovery_sha256"].clone();
    let check = |label: &str, want: Value| {
        let result = run(&format!("projection restore {label}"), "");
        assert_eq!(result, json!([want]), "{label}");
        if let Some(v) = want.get("live") {
            let disk: Value = serde_json::from_slice(&fs::read(&live).unwrap()).unwrap();
            assert_eq!(disk, v["projection"]);
            assert_eq!(v["judged"], disk["inputs"] != json!([]));
        }
    };
    // The previous case left a valid live zero. Both proofs must be ignored.
    write(&adjacent, issued(&full).to_string());
    write(&restored, bound.to_string());
    check("live precedence", hit(item, "lake-zero", &empty));
    write(&receipt, "{}");
    write(&adjacent, issued(&empty).to_string());
    let stamps = || [&live, &trace, &hash, &receipt].map(|p| memo_record(p));
    let before = stamps();
    check("first equal", hit(item, "adjacent", &empty));
    assert_eq!(stamps(), before);
    let prior = root.join("saved-projection");
    fs::hard_link(&live, &prior).unwrap();
    write(&adjacent, "{");
    let receipt_stamp = memo_record(&receipt);
    check("second", hit(item, "restored", &full));
    assert_eq!(fs::read_to_string(&live).unwrap(), canonical);
    assert_eq!(fs::read_to_string(&prior).unwrap(), empty.to_string());
    assert!(!trace.exists() && !hash.exists());
    assert_eq!(memo_record(&receipt), receipt_stamp);
    fs::remove_file(&live).unwrap();
    write(&adjacent, issued(&full).to_string());
    write(&restored, issued(&empty).to_string());
    check("first missing", hit(item, "adjacent", &full));
    assert_eq!(fs::read_to_string(&live).unwrap(), canonical);
    write(&live, "{");
    check("malformed live", item.clone());
    assert_eq!(fs::read(&live).unwrap(), b"{");
    write(&live, "null");
    check("parsed different", hit(item, "adjacent", &full));
    fs::remove_file(&adjacent).unwrap();
    check("install empty", hit(item, "restored", &empty));
    assert_eq!(memo_record(&receipt), receipt_stamp);
    fs::remove_file(&live).unwrap();
    for (key, v) in [
        ("/module", json!("B")),
        ("/algorithm", json!("other")),
        ("/compiler_inputs", json!(hex(NIL))),
        ("/discovery_sha256", json!("b".repeat(64))),
        ("/discovery_sha256", Value::Null),
        ("/projection/inputs/0/owner", json!("B")),
        ("/projection/inputs/0/type", json!("other")),
    ] {
        let mut bad = bound.clone();
        *bad.pointer_mut(key).unwrap() = v;
        write(&restored, bad.to_string());
        check(key, item.clone());
        assert!(!live.exists());
    }
    let mut bad = bound.clone();
    bad["extra"] = json!(true);
    write(&restored, bad.to_string());
    check("extra", item.clone());
    write(&restored, bound.to_string());
    write(&live, empty.to_string());
    fs::create_dir(&trace).unwrap();
    write(&hash, "previous");
    check("trace denied", item.clone());
    assert_eq!(fs::read(&hash).unwrap(), b"previous");
    assert_eq!(fs::read_to_string(&live).unwrap(), empty.to_string());
    fs::remove_dir(&trace).unwrap();
    fs::remove_file(&hash).unwrap();
    fs::create_dir(&hash).unwrap();
    write(&trace, "previous");
    check("hash denied", item.clone());
    assert!(!trace.exists());
    assert_eq!(fs::read_to_string(&live).unwrap(), empty.to_string());
    fs::remove_dir(&hash).unwrap();
    check("retry", hit(item, "restored", &full));
    // A linked destination can be read, but it must not redirect a write.
    fs::remove_file(&live).unwrap();
    std::os::unix::fs::symlink(&prior, &live).unwrap();
    write(&trace, "old trace");
    write(&hash, "old hash");
    check("linked destination", item.clone());
    assert!(live.is_symlink());
    assert_eq!(fs::read_to_string(&prior).unwrap(), empty.to_string());
    assert!(!trace.exists() && !hash.exists());
    fs::remove_file(&live).unwrap();
    check("retry", hit(item, "restored", &full));
    for label in ["late proof", "late value", "late trace"] {
        fs::remove_file(&live).unwrap();
        run(
            &format!("projection restore {label}"),
            "changed program input",
        );
        write(&restored, bound.to_string());
        if trace.exists() {
            fs::remove_file(&trace).unwrap();
        }
        check("retry", hit(item, "restored", &full));
    }
    assert_eq!(memo_record(&receipt), receipt_stamp);
}
