use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, Output, Stdio},
};

const REQUEST: &str = r#"{
    "host":[{"path":"Σ/𐀀","options":[false,3,null]}],"product":{"z":[],"a":{}},
    "shared_files":{"z":"last","a":"first"},"overlay_files":{"o":"overlay"},
    "plan_sources":{},"strict_files":{},"hosted_files":{},"hosted_sources":{},"audit_sources":{}
}"#;

fn invoke(root: &Path) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-omega-audit-profile"))
        .arg("compiler-context")
        .arg(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(REQUEST.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

fn digest(bytes: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn aggregate(root: &Path, pin: &[u8]) -> Value {
    fs::write(root.join("Meta/tools-release.json"), pin).unwrap();
    // The wire format sorts fields and escapes non-ASCII scalars as UTF-16.
    let product = digest(format!(
        r#"[[{{"options":[false,3,null],"path":"\u03a3/\ud800\udc00"}}],{{"a":{{}},"z":[]}},{{"Meta/tools-release.json":"{}","a":"first","z":"last"}}]"#,
        digest(pin)
    ));
    let reference = digest(format!(r#"["{product}",{{"o":"overlay"}},{{}}]"#));
    let strict = digest(format!(r#"["{reference}",{{}}]"#));
    let expected = json!({
        "product": product, "reference": reference, "strict": strict,
        "hosted": digest(format!(r#"["{strict}",{{}},{{}}]"#)),
        "both": digest(format!(r#"["{reference}",{{}}]"#))
    });
    let output = invoke(root);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(output.stdout, serde_json::to_vec(&expected).unwrap());
    expected
}

#[test]
fn pin_bytes_change_all_contexts_and_restoring_the_pin_recovers_them() {
    let dir = tempfile::Builder::new()
        .prefix("Omega context ")
        .tempdir()
        .unwrap();
    let root = dir.path();
    fs::create_dir(root.join("Meta")).unwrap();
    let pin = b"{\"version\":\"one\"}\n";
    let original = aggregate(root, pin);
    let changed = aggregate(root, b"{\"version\":\"one\"}\n\n");
    for (name, value) in original.as_object().unwrap() {
        assert_ne!(changed[name], *value, "{name}");
    }
    fs::remove_file(root.join("Meta/tools-release.json")).unwrap();
    let missing = invoke(root);
    assert_eq!(missing.status.code(), Some(1));
    assert!(missing.stdout.is_empty());
    assert!(
        missing.stderr.starts_with(
            b"Omega audit profile: compiler worker input tools/scripts/maintenance_log.py: "
        ),
        "{missing:?}"
    );

    fs::create_dir_all(root.join("tools/scripts")).unwrap();
    fs::write(root.join("tools/scripts/maintenance_log.py"), b"changed").unwrap();
    let changed = invoke(root);
    assert_eq!(changed.status.code(), Some(1));
    assert!(changed.stdout.is_empty());
    assert_eq!(changed.stderr,
        b"Omega audit profile: compiler worker input differs from its registered source: tools/scripts/maintenance_log.py\n");
    assert_eq!(aggregate(root, pin), original);
}
