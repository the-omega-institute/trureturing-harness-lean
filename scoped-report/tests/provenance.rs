use sha2::{Digest, Sha256};
use std::fs;
use std::io::Write;
use std::process::{Command, Stdio};

#[test]
fn private_sidecars_match_the_published_bytes_and_reject_ambiguous_sources() {
    let dir = tempfile::tempdir().unwrap();
    let report = dir.path().join("report.json");
    let original = b"{}\n";
    fs::write(&report, original).unwrap();
    let sha = format!("{:x}", Sha256::digest(original));
    let capture = r#"{"module_origins":{"X":{"path":"\ud835\udd18","active":true}},"inputs":{"z":0,"a":"\ud83d\ude00"}}"#;
    let inputs = r#"{"a": "\uD83D\uDE00", "z": 0}"#;
    let origins = r#"{"X": {"active": true, "path": "\uD835\uDD18"}}"#;
    let input_sha = Sha256::digest(format!("{inputs}\n"));
    let expected = [
        ("report.json.sha256", format!("{sha}  report.json\n")),
        (
            "report.json.input.attestation",
            format!(
                "schema=stratalint-scoped-lean-report-input-attestation-v1\ninput_sha256={input_sha:x}\nreport_sha256={sha}\n"
            ),
        ),
        (
            "report.json.provenance.json",
            format!(
                "{{\"inputs\": {inputs}, \"module_origins\": {origins}, \"report_sha256\": \"{sha}\", \"schema\": \"stratalint-scoped-lean-report-provenance-v1\"}}\n"
            ),
        ),
    ];
    for (source, accepted) in [
        (capture.to_string(), true),
        (
            capture.replace("\"path\":", r#""path":null,"path":"#),
            false,
        ),
        (capture.replace("\"a\":", r#""a":null,"\u0061":"#), false),
        (
            capture.replace("\"inputs\":", r#""report_sha256":"ignored","inputs":"#),
            false,
        ),
    ] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-scoped-report"))
            .args(["--write-scoped-sidecars", "--"])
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
            .write_all(source.as_bytes())
            .unwrap();
        let result = child.wait_with_output().unwrap();
        assert_eq!(
            result.status.code(),
            Some(if accepted { 0 } else { 2 }),
            "{result:?}"
        );
        assert_eq!(
            result.stdout,
            if accepted { "written\n" } else { "" }.as_bytes()
        );
        assert_eq!(fs::read(&report).unwrap(), original);
        for (name, bytes) in &expected {
            assert_eq!(fs::read(dir.path().join(name)).unwrap(), bytes.as_bytes());
        }
    }
}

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
