#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../src/facts.rs"]
mod facts;
#[cfg(verus_keep_ghost)]
#[path = "../src/json_input.rs"]
mod json_input;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
fn stored_keys_and_duplicate_fields_are_rejected_at_the_reader() {
    let short = vec![48u8, 97u8];
    let short_accepted = facts::valid_digest(&short);
    assert(!short_accepted);
    let valid = vec![102u8; 64];
    assert forall|i: int| 0 <= i < 64 implies facts::hex_digit(#[trigger] valid@[i]) by {};
    let valid_accepted = facts::valid_digest(&valid);
    assert(valid_accepted);
    let fresh = json_input::require_unique(false, || -> u8 { 2u8 });
    assert(fresh.is_ok());
    let duplicate = json_input::require_unique(true, || -> (code: u8) ensures code == 2, { 2u8 });
    assert(duplicate == Err::<(), u8>(2u8));
}
}

#[cfg(not(verus_keep_ghost))]
use flate2::{Compression, write::GzEncoder};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{fs, io::Write, path::Path, process::Command};

#[cfg(not(verus_keep_ghost))]
fn store(folder: &Path, name: &str, key: &str, facts: Value) {
    let path = folder
        .join("lean-inspector/report-facts")
        .join(format!("{name}.json.gz"));
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    let mut encoder = GzEncoder::new(fs::File::create(path).unwrap(), Compression::fast());
    let bundle =
        json!({"schema":"lean-report-root-facts-v1","input":key,"module":name,"facts":facts});
    encoder
        .write_all(&serde_json::to_vec(&bundle).unwrap())
        .unwrap();
    encoder.finish().unwrap();
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn protected_facts_bind_to_the_source_graph_and_original_digest() {
    let dir = tempfile::tempdir().unwrap();
    let host = dir.path();
    let selection = host.join("selected facts.json");
    let scope = host.join("scope.json");
    let inputs = host.join("utility.json");
    let key = "a".repeat(64);
    let other = "b".repeat(64);
    let scope_data = json!({"roots":["Root"],"dependencies":[{"module":"Root","imports":["Input"]},{"module":"Input","imports":[]},{"module":"Other","imports":[]}],
        "modules":[{"module":"Root","source_path":"Root.lean"},{"module":"Input","source_path":"Input.lean"},{"module":"Other","source_path":"Other.lean"}]});
    fs::write(&scope, scope_data.to_string()).unwrap();
    fs::write(
        &inputs,
        r#"[{"modulePath":"Root.lean","inputModules":["Other"]}]"#,
    )
    .unwrap();
    fs::write(&selection,json!({"schema":"lean-report-fact-selection-v1","keys":{"Root":key,"Input":key,"Other":key}}).to_string()).unwrap();
    let execute = || {
        Command::new(env!("CARGO_BIN_EXE_trureturing-scoped-report"))
            .arg("protected-facts")
            .args([&selection, &scope, &inputs])
            .arg(host)
            .output()
            .unwrap()
    };
    let read = || {
        let result = execute();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        serde_json::from_slice::<Value>(&result.stdout).unwrap()
    };
    let fact = |name: &str, digest: &str| json!({"origin":{"report_sha256":digest},"header":{"module":name},"declarations":[["n","key","theorem",true,0,"statement","type"]],"axioms":[["axiom"]]});
    assert_eq!(read()["hits"], json!([]));
    store(host, "Root", &other, json!({"Root":fact("Root",&key)}));
    store(host, "Input", &key, json!({"Input":fact("Input",&key)}));
    store(host, "Other", &key, json!({"Other":fact("Other",&key)}));
    let selected = read();
    assert_eq!(selected["hits"], json!(["Input", "Other"]));
    assert_eq!(
        selected["modules"]["Input"]["row"]["declarations"][0]["axioms"],
        json!(["axiom"])
    );
    store(
        host,
        "Root",
        &key,
        json!({"Root":fact("Root",&key),"Input":fact("Input",&key),"Unrequested":fact("Unrequested",&other)}),
    );
    assert_eq!(read()["hits"], json!(["Other", "Root"]));
    assert!(read()["modules"].get("Unrequested").is_none());
    store(
        host,
        "Other",
        &key,
        json!({"Other":fact("Other",&key),"Input":fact("Input",&other)}),
    );
    let conflict = execute();
    assert_eq!(conflict.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&conflict.stderr)
            .contains("cached report inputs disagree on Input")
    );
    fs::write(
        &selection,
        r#"{"schema":"lean-report-fact-selection-v1","keys":{},"keys":{}}"#,
    )
    .unwrap();
    assert_eq!(execute().status.code(), Some(2));
}
