use flate2::{Compression, write::GzEncoder};
use serde_json::{Value, json};
use std::{fs, io::Write, path::Path, process::Command};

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
