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
                "reference": {"object": {"type": "commit", "sha": source}},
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
        let document = encoded(&self.document);
        self.write("inspection/raw-lean-report.json", &document);
        let mut observations = self.observations.clone();
        if observations["document_sha256"].is_null() {
            observations["document_sha256"] = json!(digest(&document));
        }
        let mut input = Vec::new();
        for message in [request, Value::Null, self.unpacked.clone(), observations] {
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
    assert_eq!(messages[0], json!({"index_asset": 1}));
    assert_eq!(messages[1]["archive_asset"], 2);
    assert_eq!(messages[1]["unpack"]["sha256"], digest(ARCHIVE));
    assert_eq!(
        messages[2]["artifact"],
        format!("report/{}", paths(MODULE)[0])
    );
    assert_eq!(messages[3], json!({"paths": reordered}));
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
