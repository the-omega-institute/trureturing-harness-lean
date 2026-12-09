#[cfg_attr(verus_keep_ghost, verifier::external)]
fn http_fixture() -> &'static [u8] {
    include_bytes!("fixtures/staged_http.py")
}

// The packaged replays execute these exact source bytes on each native runner.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn checkpoint_fixture() -> &'static [u8] {
    include_bytes!("checkpoint.py")
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn catalog_fixture() -> &'static [u8] {
    include_bytes!("catalog/replay.py")
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn transport_fixture() -> &'static [u8] {
    include_bytes!("catalog/transport/sitecustomize.py")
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
fn run_installed_replay(script: PathBuf) {
    let binary = std::env::var_os("STAGED_PUBLICATION_BINARY").unwrap();
    let status = Command::new("python3")
        .arg("-B")
        .arg(script)
        .arg(binary)
        .status()
        .unwrap();
    assert!(status.success(), "packaged replay failed with {status}");
}

#[cfg(not(verus_keep_ghost))]
#[test]
#[ignore = "requires the pinned Lean compiler and assembled Release"]
fn installed_checkpoint_replay() {
    let fixture = Fixture::new("checkpoint-replay");
    run_installed_replay(fixture.file("checkpoint.py", checkpoint_fixture()));
}

#[cfg(not(verus_keep_ghost))]
#[test]
#[ignore = "requires the installed Release and original catalog observations"]
fn installed_catalog_replay() {
    let fixture = Fixture::new("catalog-replay");
    fs::create_dir(fixture.0.join("transport")).unwrap();
    fixture.file("transport/sitecustomize.py", transport_fixture());
    fixture.file("original.json", include_bytes!("catalog/original.json"));
    run_installed_replay(fixture.file("replay.py", catalog_fixture()));
}
