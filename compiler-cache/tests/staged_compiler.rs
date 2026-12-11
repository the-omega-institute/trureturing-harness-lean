#[cfg_attr(verus_keep_ghost, verifier::external)]
fn http_fixture() -> &'static [u8] {
    include_bytes!("fixtures/staged_http.py")
}

#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::fs;
#[cfg(not(verus_keep_ghost))]
use std::path::PathBuf;
#[cfg(not(verus_keep_ghost))]
use std::process::Command;

#[cfg(not(verus_keep_ghost))]
fn response(status: u16, body: &[u8]) -> Value {
    json!([status, std::str::from_utf8(body).unwrap()])
}

#[cfg(not(verus_keep_ghost))]
struct Fixture(PathBuf);

#[cfg(not(verus_keep_ghost))]
impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[cfg(not(verus_keep_ghost))]
impl Fixture {
    fn new(case: &str) -> Self {
        let root = std::env::temp_dir().join(format!("lean-staged-{}-{case}", std::process::id()));
        fs::create_dir(&root).unwrap();
        Self(root)
    }

    fn file(&self, name: &str, data: impl AsRef<[u8]>) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, data).unwrap();
        path
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
#[ignore = "requires the assembled compiler-cache Release layout"]
fn protected_check_runs_through_publication_cli() {
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY").unwrap();
    let source = "a".repeat(40);
    let version = format!("lean-modules-{source}");
    let schema = "lean-module-shards-v1";
    let shard_sha = "b".repeat(64);
    let fingerprint = format!(
        "{:x}",
        Sha256::digest(
            br#"[["lean-module-shards-v1","compiler"],"mathlib",[["D5.Probe","input"]]]"#
        )
    );
    let plan = json!({
        "schema": schema, "source": source, "version": version, "kind": "compiler", "mathlib": "mathlib",
        "targets": {"D5.Probe": {"key": "input", "deps": [], "shard": "D5"}},
        "lanes": [["D5"]], "compiler_dag": {"coherent": true},
    });
    let catalog_url = format!(
        "https://api.github.com/repos/the-omega-institute/trureturing/releases/tags/{version}"
    );
    let asset_url = format!(
        "https://github.com/the-omega-institute/trureturing/releases/download/{version}/candidate-index.json"
    );

    for (case, matches, published_shard, status) in [
        ("absent", true, None, Some(false)),
        ("complete", true, Some("uploaded"), Some(true)),
        ("shard-absent", true, None, Some(false)),
        ("shard-conflict", true, Some("starter"), None),
        ("mismatch", false, None, None),
    ] {
        let fixture = Fixture::new(case);
        fixture.file("sitecustomize.py", http_fixture());
        let plan_path = fixture.file("plan.json", serde_json::to_vec(&plan).unwrap());
        let trace = fixture.0.join("http.log");
        let outputs = fixture.0.join("github-output");
        let mut index = plan.clone();
        index["targets"]["D5.Probe"]["shard"] = json!("split");
        index["shards"] = json!({
            "split": {"members": ["D5.Probe"], "fingerprint": fingerprint, "version": version,
                      "asset": "shard.tar.gz", "bytes": 123, "sha256": shard_sha}
        });
        index["compiler_imports_verified"] = json!(1);
        if !matches {
            index["targets"]["D5.Probe"]["deps"] = json!(["D5.Other"]);
        }
        let index = serde_json::to_vec(&index).unwrap();
        let index_digest = format!("{:x}", Sha256::digest(&index));
        let mut assets = vec![
            json!({"name": "candidate-index.json", "id": 3, "state": "uploaded",
                                     "size": index.len(), "digest": format!("sha256:{index_digest}")}),
        ];
        if let Some(state) = published_shard {
            assets.push(json!({"name": "shard.tar.gz", "id": 4, "state": state,
                               "size": 123, "digest": format!("sha256:{shard_sha}")}));
        }
        let release = json!({"id": 1, "tag_name": version, "draft": false, "assets": assets});
        let catalog = if case == "absent" {
            response(404, br#"{"status":"404"}"#)
        } else {
            response(200, &serde_json::to_vec(&release).unwrap())
        };
        let routes =
            json!({catalog_url.clone(): catalog, asset_url.clone(): response(200, &index)});
        let wire = fixture.file("routes.json", serde_json::to_vec(&routes).unwrap());
        let output = Command::new(&executable)
            .args(["check-staged-compiler", "--repository"])
            .arg(&fixture.0)
            .arg("--plan")
            .arg(plan_path)
            .env("PYTHONPATH", &fixture.0)
            .env("STAGED_HTTP_FIXTURE", wire)
            .env("STAGED_HTTP_TRACE", &trace)
            .env("GITHUB_OUTPUT", &outputs)
            .env("STRATALINT_CACHE_REPO", "the-omega-institute/trureturing")
            .env("GH_TOKEN", "fixture")
            .env_remove("LEAN_MODULE_ACTIONS_CACHE")
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(i32::from(status.is_none())),
            "{case}: {:?}",
            output
        );
        assert!(output.stdout.is_empty(), "{case}");
        let mut lines = String::new();
        if case != "absent" {
            lines.push_str(&format!("candidate_sha256={index_digest}\n"));
        }
        if let Some(complete) = status {
            lines.push_str(&format!("staged_complete={complete}\n"));
        }
        assert_eq!(fs::read_to_string(outputs).unwrap(), lines, "{case}");
        let error = match case {
            "mismatch" => "staged module inputs differ from publication plan: D5.Probe\n",
            "shard-conflict" => "compiler shard conflicts with the staged index: shard.tar.gz\n",
            _ => "",
        };
        assert_eq!(String::from_utf8(output.stderr).unwrap(), error, "{case}");
        let mut requests = format!("GET {catalog_url}\n");
        if case != "absent" {
            requests.push_str(&format!("GET {asset_url}\n"));
        }
        assert_eq!(fs::read_to_string(trace).unwrap(), requests, "{case}");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
#[ignore = "requires the assembled compiler-cache Release layout"]
fn report_index_digest_runs_through_publication_cli() {
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY").unwrap();
    let fixture = Fixture::new("report-digest");
    let expected = br#"{"a":[true,null,18446744073709551615],"z":{"a":"\n\t\u0000\u007f","b":"\u00e9\ud83d\ude00","\ue000":1,"\ud800\udc00":2}}"#;
    let expected_output = format!("sha256={:x}\n", Sha256::digest(expected));
    let unordered = "{ \"z\" : {\"𐀀\":2,\"b\":\"é😀\",\"\":1,\"a\":\"\\n\\t\\u0000\\u007f\" },\n \"a\": [ true,null,18446744073709551615 ] }\r\n";
    for (name, input) in [
        ("canonical", expected.as_slice()),
        ("unordered", unordered.as_bytes()),
    ] {
        let path = fixture.file(name, input);
        let output = Command::new(&executable)
            .arg("report-index-digest")
            .arg(path)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(0), "{name}: {output:?}");
        assert_eq!(output.stdout, expected_output.as_bytes(), "{name}");
        assert!(output.stderr.is_empty(), "{name}");
    }

    let python_values = [
        (
            "integers",
            br#"[-0,18446744073709551615,18446744073709551616,-9223372036854775809,1234567890123456789012345678901234567890]"#.as_slice(),
            br#"[0,18446744073709551615,18446744073709551616,-9223372036854775809,1234567890123456789012345678901234567890]"#.as_slice(),
        ),
        (
            "floats",
            br#"[-0.0,1E-7,1e-4,1e15,1e16,1.0000000000000001,1.7976931348623157e308,4.9406564584124654e-324,-1e-400,1e309,NaN,-Infinity]"#,
            br#"[-0.0,1e-07,0.0001,1000000000000000.0,1e+16,1.0,1.7976931348623157e+308,5e-324,-0.0,Infinity,NaN,-Infinity]"#,
        ),
        (
            "surrogates-and-duplicates",
            br#"{"\ud800":"\udfff","\ud800\udc00":0,"\ue000":1,"z":{"a":1,"\u0061":"a\/b\u0008\u000c\u000d\u000a\u0009\u001f\u007f"},"\udc00":"\ud834\u0061"}"#,
            br#"{"z":{"a":"a/b\b\f\r\n\t\u001f\u007f"},"\ud800":"\udfff","\udc00":"\ud834a","\ue000":1,"\ud800\udc00":0}"#,
        ),
    ];
    for (name, input, canonical) in python_values {
        let output = Command::new(&executable)
            .arg("report-index-digest")
            .arg(fixture.file(name, input))
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(0), "{name}: {output:?}");
        let expected = format!("sha256={:x}\n", Sha256::digest(canonical));
        assert_eq!(output.stdout, expected.as_bytes(), "{name}");
        assert!(output.stderr.is_empty(), "{name}");
    }

    for (name, input) in [
        ("missing", None),
        ("malformed", Some(b"{\"kind\":".as_slice())),
        ("trailing", Some(b"{} {}")),
        ("invalid-utf8", Some(b"\"\xff\"")),
        ("invalid-escape", Some(br#""\ud80g""#)),
        ("utf8-bom", Some(b"\xef\xbb\xbf{}")),
    ] {
        let path = match input {
            Some(data) => fixture.file(name, data),
            None => fixture.0.join(name),
        };
        let output = Command::new(&executable)
            .arg("report-index-digest")
            .arg(path)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        assert!(output.stdout.is_empty(), "{name}");
        assert!(!output.stderr.is_empty(), "{name}");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
#[ignore = "requires the assembled compiler-cache Release layout"]
fn report_index_digest_respects_python_integer_digit_limit() {
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY").unwrap();
    let fixture = Fixture::new("report-digest-digit-limit");
    for digits in [640, 641] {
        let decimal = format!("-{}", "9".repeat(digits));
        let index = fixture.file(&digits.to_string(), &decimal);
        let original = Command::new("python3")
            .args(["-c", "import json,sys; json.load(open(sys.argv[1]))"])
            .arg(&index)
            .env("PYTHONINTMAXSTRDIGITS", "640")
            .output()
            .unwrap();
        let output = Command::new(&executable)
            .arg("report-index-digest")
            .arg(index)
            .env("PYTHONINTMAXSTRDIGITS", "640")
            .output()
            .unwrap();
        if original.status.success() {
            assert!(output.status.success(), "{output:?}");
            let expected = format!("sha256={:x}\n", Sha256::digest(decimal.as_bytes()));
            assert_eq!(output.stdout, expected.as_bytes());
            assert!(output.stderr.is_empty());
        } else {
            assert_eq!(output.status.code(), Some(1), "{output:?}");
            assert!(output.stdout.is_empty());
            assert!(String::from_utf8_lossy(&output.stderr).contains("integer string conversion"));
        }
    }
}
