use std::fs;
use std::process::Command;

#[test]
fn published_rows_must_match_the_exact_report_format() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("report.json");
    let read = |bytes: &str| {
        fs::write(&path, bytes).unwrap();
        Command::new(env!("CARGO_BIN_EXE_trureturing-scoped-report"))
            .args(["--read-canonical-report", "--"])
            .arg(&path)
            .arg("scope")
            .output()
            .unwrap()
    };
    let first = format!(
        r#"{{"declarations": ["{}"], "module": "A"}}"#,
        "x".repeat(100_000)
    );
    let second = r#"{"module": "B", "note": "\uD83D\uDE00"}"#;
    let body = format!("{{\"modules\": [{first}, {second}], \"schema\": \"scope\"}}\n");
    let accepted = read(&body);
    assert!(accepted.status.success(), "{:?}", accepted.stderr);
    assert_eq!(accepted.stdout, format!("{first}\n{second}\n").as_bytes());
    for wrong in [
        body.replace(second, r#"{"note": "\uD83D\uDE00", "module": "B"}"#),
        body.replace("DE00", "de00"),
        body.replace(second, r#"{"module": "B", "module": "B"}"#),
        body.replace("scope", "stale"),
        body.trim_end().to_string(),
        body.replace("}, {", "},{"),
        body.replace("[{", "[ {"),
        body.replace(second, "null"),
        body.clone() + "\n",
    ] {
        assert_eq!(read(&wrong).status.code(), Some(2));
    }
}
