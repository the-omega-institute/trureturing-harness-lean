use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fs;
use std::io::Write;
use std::process::{Command, Stdio};

fn command() -> Command {
    Command::new(env!("CARGO_BIN_EXE_trureturing-scoped-report"))
}

#[test]
fn capture_hashes_the_selected_files_and_filters_utilities() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    for path in ["X.lean", "Y.lean", "lean-toolchain"] {
        fs::write(root.join(path), path).unwrap();
    }
    let request = json!({
        "scope":{"modules":[{"source_path":"Y.lean"},{"source_path":"X.lean"}],
            "dependencies":[{"source_path":"X.lean"},{"source_path":"Y.lean"}]},
        "config_inputs":["lean-toolchain","X.lean"],
        "utilities":[{"modulePath":"Y.lean"},{"modulePath":"Other.lean"},{"modulePath":"X.lean"}],
        "execution":{"toolchain":"lean-toolchain","tools":["lean","lake"],
            "platform":["system","machine"],"environment":["LEAN_PATH","LEAN_OPTS"]},
        "platform":{"system":"Linux","machine":"aarch64"}
    });
    let invoke = |data: &Value| {
        let mut child = command()
            .args(["--capture-inputs", "--"])
            .arg(root)
            .env("LEAN_OPTS", "-T500")
            .env_remove("LEAN_PATH")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(data.to_string().as_bytes())
            .unwrap();
        child.wait_with_output().unwrap()
    };
    let result = invoke(&request);
    assert!(result.status.success(), "{result:?}");
    let value: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(value["schema"], "stratalint-scoped-lean-report-v2");
    assert_eq!(value["report_format"], "stratalint-raw-lean-report-v4");
    assert_eq!(value["scope"], request["scope"]);
    assert_eq!(value["execution"]["platform"], request["platform"]);
    assert_eq!(
        value["execution"]["environment"],
        json!({"LEAN_PATH":"","LEAN_OPTS":"-T500"})
    );
    assert_eq!(
        value["utilities"],
        json!([{"modulePath":"X.lean"},{"modulePath":"Y.lean"}])
    );
    for name in ["X.lean", "Y.lean", "lean-toolchain"] {
        assert_eq!(
            value["files"][name],
            format!("{:x}", Sha256::digest(name.as_bytes()))
        );
    }
    let mut altered = request.clone();
    altered["execution"]["environment"] = json!(["HOME"]);
    assert_eq!(invoke(&altered).status.code(), Some(2));
    for path in [
        "..",
        "../X.lean",
        "./X.lean",
        "/X.lean",
        "X.lean/",
        "absent",
    ] {
        let mut altered = request.clone();
        altered["config_inputs"] = json!([path]);
        assert_eq!(invoke(&altered).status.code(), Some(2));
    }
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(root, root.join("via")).unwrap();
        let mut altered = request;
        altered["config_inputs"] = json!(["via/X.lean"]);
        assert_eq!(invoke(&altered).status.code(), Some(2));
    }
}

#[test]
fn only_registered_fact_selection_rows_are_trusted() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("selection.json");
    let invoke = |data: &str| {
        fs::write(&path, data).unwrap();
        command()
            .arg("--protected-rows")
            .env("STRATALINT_REPORT_FACT_SELECTION", &path)
            .output()
            .unwrap()
    };
    let sample = json!({"schema":"lean-report-fact-selection-v1","keys":{"A":"archive"},
                      "rows":{"A._y'":"a".repeat(64)}});
    let result = invoke(&sample.to_string());
    assert!(result.status.success());
    assert_eq!(
        serde_json::from_slice::<Value>(&result.stdout).unwrap(),
        sample["rows"]
    );
    for data in [
        r#"{"schema":"other","rows":false}"#,
        r#"{"schema":"lean-report-fact-selection-v1","keys":{}}"#,
    ] {
        let result = invoke(data);
        assert!(result.status.success());
        assert_eq!(result.stdout, b"{}");
    }
    for data in [
        "{}".to_owned(),
        sample.to_string().replace("A._y'", "A..y"),
        sample.to_string().replace(&"a".repeat(64), &"B".repeat(64)),
        sample
            .to_string()
            .replace("\"rows\":", "\"rows\":{},\"rows\":"),
    ] {
        assert_eq!(invoke(&data).status.code(), Some(2));
    }
}
