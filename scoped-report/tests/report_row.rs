use serde_json::json;
use std::io::Write;
use std::process::{Command, Stdio};

#[test]
fn the_original_declaration_bytes_determine_the_digest_in_both_modes() {
    let row = r#"{"declarations": [{"name": "\uD835\uDD18"}], "imports": [], "module": "X", "source_path": "X.lean", "source_sha256": "abc"}"#;
    let digest = "c7fdc04a30903e4a64b18813ea20bbb217faa8a0159abe6bf0c451107586c33d";
    let origin = json!({
        "module":"X", "report_sha256":digest, "producer_sources_sha256":digest,
        "inspector_executable_sha256":digest,
        "input_projection":{"schema":"stratalint-judge-input-projection-v1","module":"X","inputs":[]}
    });
    let identities =
        json!([{"module":"X","imports":[],"source_path":"X.lean","source_sha256":"abc"}]);
    let header = json!({"identities":identities,"roots":["X"],"trusted_rows":{"X":digest}});
    let message = format!(r#"{{"origin":{origin},"missing_material":false,"row":{row}}}"#);
    let compact = message.replace(row, r#"{"source_sha256":"abc","source_path":"X.lean","module":"X","imports":[],"declarations":[{"name":"\ud835\udd18"}]}"#);
    for (flag, request, reply, captured) in [
        ("--verify-report-rows", &identities, "accepted\n", false),
        ("--verify-protected-report-rows", &header, "digest\n", false),
        ("--verify-captured-rows", &identities, "accepted\n", true),
        (
            "--verify-protected-captured-rows",
            &header,
            "digest\n",
            true,
        ),
    ] {
        for (input, valid) in [
            (message.clone(), true),
            (compact.clone(), captured),
            (compact.replace("dd18", "dd19"), false),
            (
                compact.replace("\"name\":", r#""name":"ignored","\u006eame":"#),
                false,
            ),
            (message.replace("DD18", "DD19"), false),
            (
                message.replacen('{', &format!("{{\"digest\":\"{digest}\","), 1),
                false,
            ),
        ] {
            let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-scoped-report"))
                .arg(flag)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            writeln!(
                child.stdin.take().unwrap(),
                "{{\"utilities\":[]}}\n{request}\n{input}"
            )
            .unwrap();
            let result = child.wait_with_output().unwrap();
            assert_eq!(
                result.status.code(),
                Some(if valid { 0 } else { 2 }),
                "{result:?}"
            );
            assert_eq!(result.stdout, if valid { reply } else { "" }.as_bytes());
        }
    }
}
