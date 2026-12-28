#![cfg(not(verus_keep_ghost))]

use super::*;
use std::io::Cursor;
use std::sync::atomic::{AtomicUsize, Ordering};

const MODULE: &str = "Root.Leaf";
const SOURCE: &str = "Root/Leaf.lean";
const INPUT: &str = "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc";
const REPORT_KEY: &str = "5d1bfdafd29e00c6733b9de8307877c8aa87f7828b6c7795dbb294c01c374df5";
const FINGERPRINT: &str = "52767edc0688ec3ce07caad4d29a4eac8dd04308fb28f50727a6a3ba1e78fff3";
const LAKE_HASH: &str = "0123456789abcdef";
const ARCHIVE: &[u8] = b"mock Chrono archive contents";
const LEAN_SOURCE: &[u8] = b"def answer := 42\n";

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn encoded(value: &Value) -> Vec<u8> {
    serde_json::to_vec(value).unwrap()
}

fn upload(id: u64, name: &str, label: Option<&str>, bytes: &[u8]) -> Value {
    json!({"name": name, "label": label, "id": id, "state": "uploaded", "size": bytes.len(),
        "digest": format!("sha256:{}", digest(bytes))})
}

struct Fixture {
    work: PathBuf,
    request: Value,
    report: Value,
    document: Value,
    unpacked: Value,
    observations: Value,
    release_lookup: Option<Value>,
}

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let work = loop {
            let path = std::env::temp_dir().join(format!(
                "report-admission-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => break path,
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("create fixture: {error}"),
            }
        };
        let source = "a".repeat(40);
        let mathlib = "b".repeat(40);
        let compiler_version = format!("lean-modules-{source}");
        let version = format!("{compiler_version}-report");
        let fixture = Self {
            request: json!({
                "root": work.join("checkout"), "work": work, "module": MODULE,
                "source": SOURCE, "current": INPUT,
                "compiler": {"schema": SCHEMA, "kind": "compiler", "version": compiler_version,
                    "source": source, "mathlib": mathlib,
                    "targets": {MODULE: {"key": INPUT, "shard": "root"},
                        "Root.Other": {"shard": "lower"}},
                    "shards": {"root": {"key": "cached-root", "members": [MODULE, "Root.Unreported"]},
                        "lower": {"version": "other-owner"}}},
                "release": {"tag_name": version, "draft": false, "prerelease": false,
                    "assets": [null, upload(2, "cached-root-report", None, ARCHIVE), {"name": "unrelated"}]},
                "reference": {"ref": format!("refs/tags/{version}"), "object": {"type": "commit", "sha": source}},
            }),
            report: json!({
                "schema": SCHEMA, "kind": "report", "version": version,
                "compiler_version": compiler_version, "source": source, "mathlib": mathlib,
                "targets": {MODULE: {"key": REPORT_KEY, "compiler_input": INPUT,
                    "report_inputs": [MODULE], "shard": "root"}, "Root.Other": {"shard": "lower"}},
                "shards": {"root": {"artifact_kind": "report", "key": "cached-root-report",
                    "asset": "cached-root-report", "version": version, "members": [MODULE],
                    "fingerprint": FINGERPRINT, "sha256": digest(ARCHIVE), "bytes": ARCHIVE.len()},
                    "lower": {"version": "other-owner"}},
            }),
            document: json!({"schema": FORMAT, "modules": [{"module": MODULE,
                "source_path": SOURCE, "source_sha256": format!("sha256:{}", digest(LEAN_SOURCE))}]}),
            unpacked: json!({"members": 4, "inspector_available": true}),
            observations: json!({"inspector": "valid", "lake_hashes": [LAKE_HASH]}),
            release_lookup: None,
            work,
        };
        fixture.write("checkout/Root/Leaf.lean", LEAN_SOURCE);
        fixture.selection("**/*.lean", &[]);
        fixture.manifest_paths(paths(MODULE));
        let [zip, hash, trace] = paths(MODULE);
        fixture.write(&format!("report/{zip}"), b"mock Inspector bundle");
        fixture.write(&format!("report/{hash}"), LAKE_HASH.as_bytes());
        fixture.write(
            &format!("report/{trace}"),
            &encoded(&json!({"outputs": format!("{LAKE_HASH}.zip")})),
        );
        fixture.write("report.tar.gz", ARCHIVE);
        fixture
    }

    fn write(&self, path: &str, bytes: &[u8]) {
        let path = self.work.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, bytes).unwrap();
    }

    fn selection(&self, include: &str, exclude: &[&str]) {
        self.write("checkout/lean-report-inputs.json", &encoded(&json!({
            "report_modules": {"include": [{"pattern": include, "optional": true}], "exclude": exclude}
        })));
    }

    fn manifest_paths(&self, paths: [String; 3]) {
        self.write(
            "report/shard-members.json",
            &encoded(&json!({MODULE: {"report": true, "paths": paths}})),
        );
    }

    fn run(&self) -> (Result<()>, Vec<Value>) {
        let index = encoded(&self.report);
        self.write("report-index.json", &index);
        let mut request = self.request.clone();
        if request["release"]["assets"][0].is_null() {
            request["release"]["assets"][0] =
                upload(1, "index.json", Some("verified-report-index"), &index);
        }
        let request_fields = request.as_object_mut().unwrap();
        let release = request_fields.remove("release").unwrap();
        let reference = request_fields.remove("reference").unwrap();
        request["release_lookup"] = self.release_lookup.clone().unwrap_or_else(|| {
            json!({"exit_code": 0, "http_status": 200, "body": release.to_string(), "diagnostic": ""})
        });
        let document = encoded(&self.document);
        self.write("inspection/raw-lean-report.json", &document);
        let mut observations = self.observations.clone();
        if observations["document_sha256"].is_null() {
            observations["document_sha256"] = json!(digest(&document));
        }
        let mut input = Vec::new();
        for message in [
            request,
            reference,
            Value::Null,
            self.unpacked.clone(),
            observations,
        ] {
            send(&mut input, message).unwrap();
        }
        let mut output = Vec::new();
        let result = run(&mut Cursor::new(input), &mut output);
        let records = Cursor::new(output)
            .lines()
            .map(|line| serde_json::from_str(&line.unwrap()).unwrap())
            .collect();
        (result, records)
    }

    fn fails(&self, unsupported: bool, message: &str) {
        let error = self.run().0.unwrap_err();
        assert_eq!(error.is::<Unsupported>(), unsupported, "{error}");
        assert!(error.to_string().contains(message), "{error}");
    }
}

#[test]
fn falls_back_only_for_a_missing_companion_release() {
    let mut fixture = Fixture::new();
    let missing = json!({"message": "Not Found", "status": "404"});
    let lookup = |exit, status, body: Option<&str>, diagnostic| json!({"exit_code": exit, "http_status": status, "body": body, "diagnostic": diagnostic});
    for status in [json!("404"), json!(404)] {
        let body = json!({"message": "Not Found", "status": status}).to_string();
        fixture.release_lookup = Some(lookup(
            1,
            Some(404),
            Some(&body),
            "gh: Not Found (HTTP 404)",
        ));
        let (result, messages) = fixture.run();
        let error = result.unwrap_err();
        assert!(error.is::<Unsupported>());
        assert_eq!(error.to_string(), "companion report release is missing");
        assert!(messages.is_empty(), "{messages:?}");
    }

    let missing = missing.to_string();
    for (exit, status, body, diagnostic) in [
        (1, None, None, "dial tcp: connection refused"),
        (1, None, Some(missing.as_str()), "gh: Not Found (HTTP 404)"),
        (1, Some(401), Some(missing.as_str()), "gh: Bad credentials"),
        (
            1,
            Some(403),
            Some(missing.as_str()),
            "gh: API rate limit exceeded",
        ),
        (
            1,
            Some(500),
            Some(missing.as_str()),
            "gh: Internal Server Error",
        ),
        (1, Some(404), Some("{"), "gh: invalid JSON"),
        (
            1,
            Some(404),
            Some(r#"{"message":"Not Found","status":"0404"}"#),
            "gh: invalid structured status",
        ),
        (
            1,
            Some(404),
            Some(r#"{"message":"Not Found"}"#),
            "gh: missing structured status",
        ),
        (
            1,
            Some(404),
            Some(r#"{"message":"Not Found","status":401}"#),
            "gh: mismatched status",
        ),
        (
            1,
            Some(404),
            Some(r#"{"message":"Resource not accessible","status":"404"}"#),
            "gh: authentication error",
        ),
        (
            0,
            Some(404),
            Some(missing.as_str()),
            "inconsistent process status",
        ),
    ] {
        fixture.release_lookup = Some(lookup(exit, status, body, diagnostic));
        let (result, messages) = fixture.run();
        let error = result.unwrap_err();
        assert!(!error.is::<Unsupported>());
        assert!(error.to_string().contains(diagnostic), "{error}");
        assert!(messages.is_empty(), "{messages:?}");
    }

    fixture.release_lookup = Some(lookup(0, Some(200), Some(&missing), ""));
    fixture.fails(false, "missing field");
    fixture.release_lookup = Some(lookup(
        1,
        Some(401),
        Some(r#"{"message":"Bad credentials","status":"401"}"#),
        "",
    ));
    fixture.fails(false, "Bad credentials");
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.work);
    }
}

#[test]
fn admits_selected_leaf_in_a_partial_publication() {
    let fixture = Fixture::new();
    let mut reordered = paths(MODULE);
    reordered.reverse();
    fixture.manifest_paths(reordered.clone());
    let (result, messages) = fixture.run();
    result.unwrap();
    assert_eq!(messages[0], json!({"tag": fixture.report["version"]}));
    assert_eq!(messages[1], json!({"index_asset": 1}));
    assert_eq!(messages[2]["archive_asset"], 2);
    assert_eq!(messages[2]["unpack"]["sha256"], digest(ARCHIVE));
    assert_eq!(
        messages[3]["artifact"],
        format!("report/{}", paths(MODULE)[0])
    );
    assert_eq!(messages[4], json!({"paths": reordered}));
}

#[test]
fn distinguishes_ineligible_reports_from_wrong_publications() {
    let mut fixture = Fixture::new();
    let report = fixture.report.clone();
    fixture.report["compiler_version"] = json!("unpaired-version");
    fixture.fails(false, "unpaired report publication");
    fixture.report = report.clone();
    fixture.report["targets"]
        .as_object_mut()
        .unwrap()
        .remove(MODULE);
    fixture.fails(true, "report selection reader");
    fixture.report = report.clone();
    fixture.report["targets"][MODULE]["report_inputs"] = json!([MODULE, "Root.Other"]);
    fixture.fails(true, "additional report inputs");
    fixture.report = report.clone();
    fixture.report["shards"]["root"]["version"] = json!("older-owner");
    fixture.report["shards"]["root"]
        .as_object_mut()
        .unwrap()
        .remove("sha256");
    fixture.fails(true, "separate publication owner");
    fixture.report = report;
    fixture.report["shards"]["root"]["fingerprint"] = json!(REPORT_KEY);
    fixture.fails(false, "membership or fingerprint");
}

#[test]
fn rejects_mismatched_release_asset_and_physical_digest() {
    let mut fixture = Fixture::new();
    let reference = fixture.request["reference"]["ref"].clone();
    fixture.request["reference"]["ref"] = json!("refs/tags/other");
    fixture.fails(false, "release does not identify");
    fixture.request["reference"]["ref"] = reference;
    fixture.request["reference"]["object"]["type"] = json!("tag");
    fixture.fails(false, "release does not identify");
    fixture.request["reference"]["object"]["type"] = json!("commit");
    fixture.request["release"]["assets"][0] =
        upload(1, "index.json", None, &encoded(&fixture.report));
    fixture.fails(true, "promotion requires");
    fixture.request["release"]["assets"][0]["label"] = json!("verified-report-index");
    fixture.request["release"]["assets"][0]["digest"] = json!(format!("sha256:{REPORT_KEY}"));
    fixture.fails(false, "asset length or digest");
    fixture.request["release"]["assets"][0] = Value::Null;
    let asset = fixture.request["release"]["assets"][1].clone();
    fixture.request["release"]["assets"][1]["digest"] = json!(format!("sha256:{REPORT_KEY}"));
    fixture.fails(false, "shard length or digest");
    fixture.request["release"]["assets"][1] = asset;
    fixture.write("report.tar.gz", &vec![b'X'; ARCHIVE.len()]);
    fixture.fails(false, "asset length or digest");
}

#[test]
fn enforces_manifest_ownership_and_checkout_selection() {
    let mut fixture = Fixture::new();
    fixture.unpacked["members"] = json!(5);
    fixture.fails(false, "archive members differ");
    fixture.unpacked["members"] = json!(4);
    fixture.manifest_paths(paths("Root.Other"));
    fixture.fails(false, "module ownership");
    fixture.manifest_paths(paths(MODULE));
    fixture.unpacked["inspector_available"] = json!(false);
    fixture.fails(true, "independent Inspector");
    fixture.unpacked["inspector_available"] = json!(true);
    fixture.selection("*.lean", &[]);
    fixture.fails(true, "outside the checkout report selection");
    fixture.selection("**/*.lean", &["Root/**"]);
    fixture.fails(true, "outside the checkout report selection");
    fixture.selection("**/*.lean", &["../**"]);
    fixture.fails(false, "unsafe report_modules pattern");
}

#[test]
fn binds_inspected_bytes_source_trace_and_sidecar() {
    let mut fixture = Fixture::new();
    let observations = fixture.observations.clone();
    fixture.observations = json!({"inspector": "invalid", "error": "invalid provenance"});
    fixture.fails(false, "invalid provenance");
    fixture.observations = observations;
    fixture.observations["document_sha256"] = json!(REPORT_KEY);
    fixture.fails(false, "inspected document");
    fixture.observations["document_sha256"] = Value::Null;
    fixture.document["modules"][0]["source_path"] = json!("Root/Other.lean");
    fixture.fails(false, "current module and source");
    fixture.document["modules"][0]["source_path"] = json!(SOURCE);
    fixture.write("checkout/Root/Leaf.lean", b"def answer := 43\n");
    fixture.fails(false, "current module and source");
    fixture.write("checkout/Root/Leaf.lean", LEAN_SOURCE);
    fixture.observations["lake_hashes"] = json!(["1123456789abcdef"]);
    fixture.fails(false, "Lake output or sidecar");
    fixture.observations["lake_hashes"] = json!([LAKE_HASH]);
    fixture.write(&format!("report/{}", paths(MODULE)[1]), b"1123456789abcdef");
    fixture.fails(false, "Lake output or sidecar");
}

#[test]
fn uses_the_producer_glob_grammar() {
    for (pattern, source, expected) in [
        ("D5/**/*.lean", "", false),
        ("D5/**/*.lean", "D5/Root.lean", true),
        ("D5/**/*.lean", "d5/Root.lean", false),
        ("**/X", "dX", false),
        ("**/X", "X/", false),
        ("**/.lake/**", ".lake/", true),
        ("**/.lake/**", "tools/Inspector/.lake/build/X", true),
        ("**/.lake/**", "other.lake/", false),
        ("*", "", true),
        ("**", "", true),
        ("**", "a\nb/c", true),
        ("***/X", "X", false),
        ("****/X", "dX", true),
        ("Root/a b/...", "Root/a b/...", true),
        ("**/Leaf.lean", "Leaf.lean", true),
        ("**/Leaf.lean", "Root/Sub/Leaf.lean", true),
        ("Root/*/Leaf.lean", "Root/Sub/Leaf.lean", true),
        ("Root/*/Leaf.lean", "Root/Sub/Deep/Leaf.lean", false),
        ("Root/**Leaf.lean", "Root/Sub/Deep/Leaf.lean", true),
        ("Root/[Leaf].lean", "Root/[Leaf].lean", true),
        ("Root/[Leaf].lean", "Root/L.lean", false),
    ] {
        assert_eq!(
            matches_glob(pattern, source).unwrap(),
            expected,
            "{pattern} {source}"
        );
    }
}

#[test]
fn validates_patterns_even_without_a_source() {
    for pattern in [
        "", " D5", "D5 ", "/D5", "D5/", "D5//X", ".", "..", "./X", "../X", "D5/.", "D5/../X",
        "D5/./X", "D5/..", "D5\\X", "D5/?", "D5/\0", "D5/\n", "D5/\x7f", "D5/λ",
    ] {
        assert_eq!(
            matches_glob(pattern, "").unwrap_err().to_string(),
            format!("unsafe report_modules pattern {pattern:?}"),
        );
    }
}
