use serde_json::json;
use std::io::Write;
use std::process::{Command, Stdio};

#[test]
fn utility_evidence_is_required_in_both_bundle_modes() {
    let digest = "d".repeat(64);
    let identities = json!([{
        "module":"X", "imports":[], "source_path":"X.lean", "source_sha256":digest
    }]);
    let inputs = json!({"utilities":[{
        "modulePath":"X.lean", "claimGid":"A", "claimSourcePath":"A.lean",
        "claimSourceSha256":digest, "resultGid":"X"
    }]});
    for protected in [false, true] {
        let (flag, header, expected) = if protected {
            (
                "--verify-protected-bundle",
                json!({
                    "identities":identities, "roots":["X"], "trusted_rows":{"X":digest}
                }),
                "digest\n",
            )
        } else {
            ("--verify-bundle", identities.clone(), "accepted\n")
        };
        for result in ["X", "wrong"] {
            let row = json!({
                "identity":identities[0], "digest":digest, "missing_material":false,
                "origin":{
                    "module":"X", "report_sha256":digest, "producer_sources_sha256":digest,
                    "inspector_executable_sha256":digest,
                    "input_projection":{"schema":"stratalint-judge-input-projection-v1","module":"X","inputs":[]}
                },
                "utility_refutation":{
                    "claim_gid":"A","claim_source_path":"A.lean","claim_source_sha256":digest,
                    "result_gid":result, "is_closed_negation":false
                }
            });
            let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-scoped-report"))
                .arg(flag)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            writeln!(child.stdin.take().unwrap(), "{inputs}\n{header}\n{row}").unwrap();
            let reply = child.wait_with_output().unwrap();
            if result == "X" {
                assert!(reply.status.success(), "{reply:?}");
                assert_eq!(reply.stdout, expected.as_bytes());
            } else {
                assert_eq!(reply.status.code(), Some(2));
                assert!(reply.stdout.is_empty());
                assert!(
                    String::from_utf8_lossy(&reply.stderr).contains("utility evidence mismatch")
                );
            }
        }
    }
}
