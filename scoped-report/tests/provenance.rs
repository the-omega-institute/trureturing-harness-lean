use sha2::{Digest, Sha256};
use std::fs;
use std::io::Write;
use std::process::{Command, Stdio};

#[test]
fn verify_the_report_name_contents_inputs_and_attestation_together() {
    let dir = tempfile::tempdir().unwrap();
    let report = dir.path().join("scoped report.json");
    let sha_file = dir.path().join("scoped report.json.sha256");
    let proof = dir.path().join("scoped report.json.input.attestation");
    let original = b"{}\n";
    fs::write(&report, original).unwrap();
    let sha = format!("{:x}", Sha256::digest(original));
    let input = r#"{"module": "X", "note": "\uD83D\uDE00"}"#;
    let input_sha = Sha256::digest(format!("{input}\n"));
    let checksum = format!("{sha}  scoped report.json\r\n");
    fs::write(&sha_file, &checksum).unwrap();
    fs::write(&proof, format!("schema=stratalint-scoped-lean-report-input-attestation-v1\r\ninput_sha256={input_sha:x}\r\nreport_sha256={sha}\r\n")).unwrap();
    let evidence = format!(
        r#"{{"schema":"stratalint-scoped-lean-report-provenance-v1","report_sha256":"{sha}","inputs":{input},"current":{input},"expected":{input}}}"#
    );
    let invoke = |mode: &str, request: &str, reason: &str| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-scoped-report"))
            .args([mode, "--"])
            .arg(&report)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(request.as_bytes())
            .unwrap();
        let out = child.wait_with_output().unwrap();
        if reason.is_empty() {
            assert!(out.status.success(), "{out:?}");
            assert_eq!(out.stdout, b"accepted\n");
        } else {
            assert_eq!(out.status.code(), Some(2));
            assert!(out.stdout.is_empty());
            assert!(
                String::from_utf8_lossy(&out.stderr).contains(reason),
                "{out:?}"
            );
        }
    };
    let verify = |request: &str, reason: &str| invoke("--verify-provenance", request, reason);
    let wire = evidence.replace(input, r#"{"note":"\ud83d\ude00","module":"X"}"#);
    invoke("--verify-captured-inputs", &wire, "");
    invoke(
        "--verify-captured-inputs",
        &wire.replacen("X", "Y", 1),
        "stale scoped input",
    );
    verify(&wire, "invalid scoped input attestation");
    verify(&evidence, "");
    verify(
        &evidence.replace(&format!("\"expected\":{input}"), "\"expected\":null"),
        "",
    );
    for field in ["current", "expected", "inputs"] {
        verify(
            &evidence.replace(
                &format!("\"{field}\":{input}"),
                &format!("\"{field}\":{{}}"),
            ),
            "stale scoped input",
        );
    }
    verify(&evidence.replace(&sha, "old"), "stale scoped input");
    verify(
        &evidence.replace("provenance-v1", "provenance-v0"),
        "stale scoped input",
    );
    fs::write(&report, b"{}\n\n").unwrap();
    verify(&evidence, "scoped report SHA mismatch");
    fs::write(&report, original).unwrap();
    fs::write(&sha_file, checksum.replace("scoped report", "another")).unwrap();
    verify(&evidence, "scoped report SHA mismatch");
    fs::write(&sha_file, checksum).unwrap();
    fs::write(&proof, "incomplete").unwrap();
    verify(&evidence, "invalid scoped input attestation");
    assert_eq!(fs::read(&report).unwrap(), original);
}
