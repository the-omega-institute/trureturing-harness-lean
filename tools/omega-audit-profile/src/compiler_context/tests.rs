use super::*;
use serde_json::{json, Value};
use std::fmt::Write;

fn digest(data: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(data))
}

fn request() -> Value {
    json!({
        "host": ["host"], "product": {"key": 1}, "shared_files": {"s":"shared"},
        "overlay_files": {"o":"overlay"}, "plan_sources": {"p":"plan"},
        "strict_files": {"s":"strict"}, "hosted_files": {"f":"file"},
        "hosted_sources": {"h":"source"}, "audit_sources": {"a":"audit"}
    })
}

fn local_workers(root: &Path) -> (String, BTreeMap<&'static str, String>) {
    let mut registered = BTreeMap::new();
    let mut samples = BTreeMap::new();
    let mut manifest = String::new();
    for row in WORKER_INPUTS.lines() {
        let (checksum, name) = row.split_once("  ").unwrap();
        assert!(registered.insert(name, checksum).is_none());
    }
    assert_eq!(registered.len(), 26);
    // Canonical path-to-digest map measured from the independent runtime #164.
    assert_eq!(
        digest(serde_json::to_vec(&registered).unwrap()),
        "6381b824df2ed98ac71d7f63799edada5e89f13416765467ddd53232857ff2db"
    );

    // Keep the real paths. Give every file distinct local bytes and hash them
    // independently of the production reader, in reverse registration order.
    for &name in registered.keys().rev() {
        let path = root.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, name).unwrap();
        let hash = digest(name);
        writeln!(manifest, "{hash}  {name}").unwrap();
        samples.insert(name, hash);
    }
    (manifest, samples)
}

#[test]
fn worker_bytes_and_backend_dependencies_determine_the_five_contexts() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let (manifest, samples) = local_workers(root);
    let compute = |q| contexts(root, serde_json::from_value(q).unwrap(), &manifest);
    let original = compute(request()).unwrap();
    let hash = |v: Value| digest(serde_json::to_vec(&v).unwrap());
    let product =
        hash(json!([["host"], {"key":1}, {"s":"shared"}, ["omega-compiler-worker-v1", samples]]));
    let reference = hash(json!([product, {"o":"overlay"}, {"p":"plan"}]));
    let strict = hash(json!([reference, {"s":"strict"}]));
    let hosted = hash(json!([strict, {"f":"file"}, {"h":"source"}]));
    let both = hash(json!([reference, {"a":"audit"}]));
    assert_eq!(
        original,
        BTreeMap::from([
            ("product", product),
            ("reference", reference),
            ("strict", strict),
            ("hosted", hosted),
            ("both", both)
        ])
    );

    for (field, affected) in [
        ("strict_files", &["hosted", "strict"][..]),
        ("audit_sources", &["both"]),
        ("plan_sources", &["both", "hosted", "reference", "strict"]),
        ("overlay_files", &["both", "hosted", "reference", "strict"]),
        ("hosted_files", &["hosted"]),
        ("hosted_sources", &["hosted"]),
        (
            "shared_files",
            &["both", "hosted", "product", "reference", "strict"],
        ),
    ] {
        let mut q = request();
        q[field] = json!({"edit":"changed"});
        let after = compute(q).unwrap();
        let changes: Vec<_> = original
            .keys()
            .copied()
            .filter(|k| after[k] != original[k])
            .collect();
        assert_eq!(changes, affected, "{field}");
    }
}

#[test]
fn every_worker_is_required_and_restoring_the_pin_takes_precedence() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let (manifest, samples) = local_workers(root);
    let compute = || contexts(root, serde_json::from_value(request()).unwrap(), &manifest);
    let original = compute().unwrap();
    for &name in samples.keys() {
        let path = root.join(name);
        fs::write(&path, "changed").unwrap();
        assert_eq!(
            compute().unwrap_err().to_string(),
            format!("compiler worker input differs from its registered source: {name}")
        );
        fs::remove_file(&path).unwrap();
        assert!(compute()
            .unwrap_err()
            .to_string()
            .starts_with(&format!("compiler worker input {name}: ")));
        fs::write(path, name).unwrap();
        assert_eq!(compute().unwrap(), original, "{name}");
    }
    fs::create_dir(root.join("Meta")).unwrap();
    fs::write(root.join("Meta/tools-release.json"), b"{}\n").unwrap();
    let aggregate = compute().unwrap();
    for (name, value) in original {
        assert_ne!(aggregate[name], value, "{name}");
    }
}
