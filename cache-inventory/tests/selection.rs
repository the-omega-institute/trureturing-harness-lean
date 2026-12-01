use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Output, Stdio};

fn run(request: Value) -> Output {
    let mut reader = Command::new(env!("CARGO_BIN_EXE_trureturing-cache-inventory"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    reader
        .stdin
        .take()
        .unwrap()
        .write_all(request.to_string().as_bytes())
        .unwrap();
    reader.wait_with_output().unwrap()
}

#[test]
fn release_and_requested_identity_bind_the_preserved_rows() {
    let digest = "1".repeat(64);
    let pin = |version: &str, bytes: u64, number: usize| {
        json!({"version":version,"asset":"shared.tar.gz","bytes":bytes,"sha256":digest,
               "members":["D5.A"],"legacy_metadata":number})
    };
    let asset = json!({"name":"shared.tar.gz","state":"uploaded","size":42,"digest":format!("sha256:{digest}")});
    let first = pin("compiler", 42, 1);
    let alias = pin("compiler", 42, 2);
    let other = pin("report", 17, 3);
    let mut conflicting = pin("compiler", 42, 5);
    conflicting["sha256"] = json!("3".repeat(64));
    let request = json!({
        "rows":{"first":first,"alias":alias,"different-length":pin("compiler",17,4),
                "conflicting":conflicting,"report":other,"missing-release":pin("absent",42,6)},
        "catalogs":{"compiler":[asset],"report":[{"name":"shared.tar.gz","size":17,
            "state":"uploaded","digest":format!("sha256:{digest}")}],"absent":[]}
    });
    let output = run(request);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let actual: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(actual, json!({"first":first,"alias":alias,"report":other}));
}

#[test]
fn unknown_catalog_or_ambiguous_physical_observation_has_no_partial_output() {
    let digest = "2".repeat(64);
    let row = json!({"version":"one","asset":"shard","bytes":55,"sha256":digest});
    let asset =
        json!({"name":"shard","state":"uploaded","size":55,"digest":format!("sha256:{digest}")});
    for catalogs in [json!({}), json!({"one":[asset,asset]})] {
        let observed = run(json!({"rows":{"logical":row},"catalogs":catalogs}));
        assert_eq!(observed.status.code(), Some(2));
        assert!(observed.stdout.is_empty());
    }
}
