use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
};

struct Run {
    root: tempfile::TempDir,
    plan: Value,
    rows: Value,
}

fn sha(data: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(data))
}

fn checkpoint(key: &str, dependencies: Value) -> String {
    sha(serde_json::to_vec(&json!(["lean-compiler-checkpoint-v3", key, dependencies])).unwrap())
}

fn identity(key: &str, module: &str, kind: &str) -> Value {
    json!({"key":key,"asset":format!("{key}.tar.gz"),"fingerprint":key,
        "members":[module],"artifact_kind":"compiler","kind":kind,"module":module})
}

impl Run {
    fn new() -> Self {
        let root = tempfile::tempdir().unwrap();
        fs::create_dir_all(root.path().join("parts/10/audits")).unwrap();
        let units = json!({
            "base": identity("base", "OmegaInit.A", "audit"),
            "a": identity("a", "D5.A", "audit"),
            "b": identity("b", "D5.B", "audit"),
            "z": identity("z", "D5.Z", "compile"),
            "p": identity("p", "D5.P", "compile"),
        });
        let mut run = Self {
            root,
            rows: units.clone(),
            plan: json!({"compiler_dag":{"units":units},
                "report_modules":["D5.B","D5.A","D5.A"],"selected":["D5.B","D5.B"]}),
        };
        let units = &mut run.plan["compiler_dag"]["units"];
        units["base"]["basis_only"] = json!(true);
        // A present null context still binds dependencies. Repeated dependencies still hash twice.
        units["b"]["context"] = Value::Null;
        units["b"]["deps"] = json!(["z", "p", "p"]);
        // No context means the row is independent even when deps are present.
        units["p"]["deps"] = json!(["irrelevant"]);
        for key in ["z", "p"] {
            let row = &mut run.rows[key];
            row["outcome"] = json!(if key == "z" { "skipped" } else { "compile" });
            row["cache_id"] = json!(key);
            row["bytes"] = json!(1);
            row["sha256"] = json!(sha(key));
        }
        run.audit(
            "base",
            r#"{"backend":"mathlib","consumerModules":[],"mathlibOnly":{},
            "declarations":[{"name":"init","module":"OmegaInit.A"}]}"#,
        );
        run.audit(
            "a",
            r#"{"backend":"mathlib","consumerModules":["D5.A","D5.A"],
            "mathlibOnly":{"D5.A":null},"declarations":[
            {"name":"same","z":{"é":"🙂","a":2},"module":"D5.A","name":"same","tag":true},
            {"module":"somewhere.else","name":"elsewhere","numbers":
              [1288281069789064.25,1e-5,1e16,-0.0,123456789012345678901234567890]}]}"#,
        );
        run.audit(
            "b",
            r#"{"backend":"bad","backend":"mathlib","consumerModules":["D5.B"],
            "mathlibOnly":{"D5.B":["β"]},"declarations":[
            {"tag":1,"module":"D5.A","z":{"a":2.0,"é":"\ud83d\ude42"},"name":"same"},
            {"module":"D5.B","name":"same","axioms":[]}]}"#,
        );
        run.rows["b"]["cache_id"] = json!(checkpoint(
            "b",
            json!([
                ["p", "p", sha("p")],
                ["p", "p", sha("p")],
                ["z", "z", sha("z")]
            ])
        ));
        run
    }

    fn audit(&mut self, key: &str, data: &str) {
        fs::write(
            self.root.path().join(format!("parts/10/audits/{key}.json")),
            data,
        )
        .unwrap();
        let row = &mut self.rows[key];
        row["bytes"] = json!(data.len());
        row["sha256"] = json!(sha(data));
        row["outcome"] = json!("audit");
        row["cache_id"] = json!(key);
    }

    fn path(&self, relative: &str) -> PathBuf {
        self.root.path().join(relative)
    }

    fn inputs(&self) {
        fs::write(self.path("plan.json"), self.plan.to_string()).unwrap();
        fs::write(self.path("parts/10/result.json"), self.rows.to_string()).unwrap();
    }

    fn invoke(&self) -> Output {
        Command::new(env!("CARGO_BIN_EXE_trureturing-omega-audit-profile"))
            .arg("collect-reports")
            .args([
                self.path("plan.json"),
                self.path("parts"),
                self.path("out/report.json"),
            ])
            .output()
            .unwrap()
    }

    fn reject(&self, message: &str) {
        fs::create_dir_all(self.path("out")).unwrap();
        fs::write(self.path("out/report.json"), b"previous\n").unwrap();
        let output = self.invoke();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert!(stderr.contains(message), "{message:?} in {stderr:?}");
        assert_eq!(
            fs::read(self.path("out/report.json")).unwrap(),
            b"previous\n"
        );
    }
}

#[test]
fn preserves_report_bytes_and_first_equal_declaration() {
    let run = Run::new();
    run.inputs();
    // Last duplicate receipt wins within this JSON object. Cross-file duplicates fail separately.
    let rows = run.rows.to_string();
    fs::write(
        run.path("parts/10/result.json"),
        format!(r#"{{"a":null,{}"#, &rows[1..]),
    )
    .unwrap();
    let output = run.invoke();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        output.stdout,
        b"Verified 5 unit receipts and 3 module reports\n"
    );
    assert!(output.stderr.is_empty());
    assert_eq!(
        fs::read_to_string(run.path("out/report.json")).unwrap(),
        concat!(
            r#"{"backend":"mathlib","consumerModules":["D5.A","D5.B"],"declarations":["#,
            r#"{"module":"somewhere.else","name":"elsewhere","numbers":[1288281069789064.2,1e-05,1e+16,-0.0,123456789012345678901234567890]},"#,
            r#"{"name":"init","module":"OmegaInit.A"},"#,
            r#"{"name":"same","z":{"\u00e9":"\ud83d\ude42","a":2},"module":"D5.A","tag":true},"#,
            r#"{"module":"D5.B","name":"same","axioms":[]}],"mathlibOnly":{"D5.B":["\u03b2"]}}"#,
            "\n"
        )
    );
}

#[test]
fn rejects_unadmitted_plans_and_receipts() {
    for (what, message) in [
        (
            "selection",
            "audit units do not cover the planned consumer closure",
        ),
        ("identity", "receipt differs from planned Omega unit p"),
        ("unknown", "duplicate or unknown Omega unit x"),
        (
            "missing",
            "missing Omega unit receipts or module audit reports",
        ),
        ("duplicate", "duplicate or unknown Omega unit p"),
        (
            "bytes-bool",
            "invalid outcome or prerequisite receipt for p",
        ),
        (
            "bytes-float",
            "invalid outcome or prerequisite receipt for p",
        ),
        ("digest", "invalid outcome or prerequisite receipt for p"),
        ("outcome", "invalid outcome or prerequisite receipt for p"),
        ("cache", "invalid outcome or prerequisite receipt for b"),
        (
            "dependency-digest",
            "invalid outcome or prerequisite receipt for b",
        ),
        (
            "dependency-cache",
            "invalid outcome or prerequisite receipt for b",
        ),
        (
            "dependency-missing",
            "compiler checkpoint lacks prerequisite receipt: missing",
        ),
        ("invalid-json", "invalid JSON"),
        ("bad-utf8", "invalid JSON"),
    ] {
        let mut run = Run::new();
        match what {
            "selection" => run.plan["selected"] = json!(["D5.Missing"]),
            "identity" => run.rows["p"]["members"] = json!(["wrong"]),
            "unknown" => run.rows["x"] = json!({}),
            "missing" => {
                run.rows.as_object_mut().unwrap().remove("p");
            }
            "bytes-bool" => run.rows["p"]["bytes"] = json!(true),
            "bytes-float" => run.rows["p"]["bytes"] = json!(1.0),
            "digest" => {
                let malformed = "0".repeat(63);
                run.rows["p"]["sha256"] = json!(malformed);
                run.rows["b"]["cache_id"] = json!(checkpoint(
                    "b",
                    json!([
                        ["p", "p", malformed],
                        ["p", "p", malformed],
                        ["z", "z", sha("z")]
                    ])
                ));
            }
            "outcome" => run.rows["p"]["outcome"] = json!("audit"),
            "cache" => run.rows["b"]["cache_id"] = json!("wrong"),
            "dependency-digest" => run.rows["z"]["sha256"] = json!(sha("another output")),
            "dependency-cache" => run.rows["z"]["cache_id"] = json!("another checkpoint"),
            "dependency-missing" => {
                run.plan["compiler_dag"]["units"]["b"]["deps"] = json!(["missing"])
            }
            _ => {}
        }
        run.inputs();
        match what {
            "duplicate" => {
                fs::create_dir_all(run.path("parts/20")).unwrap();
                fs::write(
                    run.path("parts/20/result.json"),
                    json!({"p":run.rows["p"]}).to_string(),
                )
                .unwrap();
            }
            "invalid-json" => fs::write(run.path("plan.json"), "[] [").unwrap(),
            "bad-utf8" => fs::write(run.path("plan.json"), b"{\"ignored\":\"\xff\"}").unwrap(),
            _ => {}
        }
        run.reject(message);
    }
}

#[test]
fn rejects_audit_report_digest_membership_and_conflicts() {
    let valid =
        r#"{"backend":"mathlib","consumerModules":["D5.A"],"mathlibOnly":{},"declarations":[]}"#;
    for (report, message) in [
        (valid.replace("mathlib\"", "wrong\""), "incomplete audit report for D5.A"),
        (valid.replace(r#"["D5.A"]"#, "[]"), "incomplete audit report for D5.A"),
        (valid.replace("{}", r#"{"D5.B":null}"#), "incomplete audit report for D5.A"),
        (valid.replace("[]", r#"[{"module":"D5.A","name":"x","axioms":[]},{"module":"D5.A","name":"x","axioms":["new"]}]"#),
            "inconsistent official axiom measurement"),
        ("{".to_owned(), "invalid JSON"),
    ] {
        let mut run = Run::new();
        run.audit("a", &report);
        run.inputs();
        run.reject(message);
    }
    let run = Run::new();
    run.inputs();
    fs::write(run.path("parts/10/audits/a.json"), b"bad digest").unwrap();
    run.reject("audit report digest mismatch for D5.A");
}

#[test]
fn repeated_module_requires_consistent_backend_selection() {
    let mut run = Run::new();
    run.plan["report_modules"] = json!(["D5.A"]);
    run.plan["selected"] = json!(["D5.A"]);
    run.plan["compiler_dag"]["units"]["b"]["module"] = json!("D5.A");
    let checkpoint = run.rows["b"]["cache_id"].clone();
    run.audit(
        "b",
        r#"{"backend":"mathlib","consumerModules":["D5.A"],
        "mathlibOnly":{"D5.A":["because"]},"declarations":[]}"#,
    );
    run.rows["b"]["cache_id"] = checkpoint;
    run.inputs();
    run.reject("inconsistent backend selection for D5.A");
}

#[test]
fn reads_unicode_json_encodings() {
    let run = Run::new();
    run.inputs();
    let plan: Vec<u8> = run
        .plan
        .to_string()
        .chars()
        .flat_map(|ch| u32::from(ch).to_be_bytes())
        .collect();
    let rows: Vec<u8> = [0xff, 0xfe]
        .into_iter()
        .chain(
            run.rows
                .to_string()
                .encode_utf16()
                .flat_map(u16::to_le_bytes),
        )
        .collect();
    fs::write(run.path("plan.json"), plan).unwrap();
    fs::write(run.path("parts/10/result.json"), rows).unwrap();
    assert!(run.invoke().status.success());
}

#[test]
fn no_audits_preserves_or_leaves_output_absent_and_usage_exits_two() {
    let mut run = Run::new();
    run.plan = json!({"compiler_dag":{"units":{}},"report_modules":[],"selected":[]});
    run.rows = json!({});
    run.inputs();
    let output = run.invoke();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        output.stdout,
        b"Verified 0 unit receipts and 0 module reports\n"
    );
    assert!(!run.path("out").exists());
    fs::create_dir_all(run.path("out")).unwrap();
    fs::write(run.path("out/report.json"), b"previous").unwrap();
    assert!(run.invoke().status.success());
    assert_eq!(fs::read(run.path("out/report.json")).unwrap(), b"previous");

    let usage = Command::new(env!("CARGO_BIN_EXE_trureturing-omega-audit-profile"))
        .arg("collect-reports")
        .output()
        .unwrap();
    assert_eq!(usage.status.code(), Some(2));
    assert!(String::from_utf8(usage.stderr)
        .unwrap()
        .contains("expected collect-reports PLAN PARTS OUTPUT"));
}
