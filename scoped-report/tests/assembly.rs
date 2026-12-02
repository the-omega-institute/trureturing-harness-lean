use serde_json::json;
use std::{
    fs,
    io::Write,
    process::{Command, Stdio},
};

#[test]
fn only_the_requested_rows_can_replace_the_report() {
    let work = tempfile::tempdir().unwrap();
    let request = work.path().join("request.json");
    let output = work.path().join("report.json");
    let a = json!({"module":"A","source_path":"A.lean","source_sha256":"sha256:a","imports":[]});
    let b = json!({"module":"B","source_path":"B.lean","source_sha256":"sha256:b","imports":["A"]});
    fs::write(&request, json!([a, b]).to_string()).unwrap();
    let run = |rows: &[serde_json::Value]| {
        let mut process = Command::new(env!("CARGO_BIN_EXE_trureturing-scoped-report"))
            .args([&request, &output])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        let mut stdin = process.stdin.take().unwrap();
        for row in rows {
            writeln!(stdin, "{row}").unwrap();
        }
        drop(stdin);
        process.wait().unwrap().code().unwrap()
    };
    assert_eq!(run(&[a.clone(), b.clone()]), 0);
    let good = fs::read(&output).unwrap();
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&good).unwrap()["modules"],
        json!([a, b])
    );
    let mut wrong = b.clone();
    wrong["source_sha256"] = json!("sha256:stale");
    let mut imports = b.clone();
    imports["imports"] = json!([]);
    for rows in [
        vec![a.clone()],
        vec![a.clone(), a.clone()],
        vec![b.clone(), a.clone()],
        vec![a.clone(), wrong],
        vec![a.clone(), imports],
        vec![a.clone(), b.clone(), b],
    ] {
        assert_eq!(run(&rows), 2);
        assert_eq!(fs::read(&output).unwrap(), good);
    }
}
