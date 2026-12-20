#[cfg_attr(verus_keep_ghost, verifier::external)]
fn http_fixture() -> &'static [u8] {
    include_bytes!("fixtures/staged_http.py")
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn curl_fixture() -> &'static str {
    include_str!("fixtures/staged_curl.sh")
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
fn compiler_result_artifact() {
    use rawzip::{CompressionMethod, ZipArchiveWriter};
    use std::io::Write;

    fn archive(names: &[&str], data: &[u8], deflate: bool) -> Vec<u8> {
        let mut bytes = Vec::new();
        let mut zip = ZipArchiveWriter::new(&mut bytes);
        for &name in names {
            let method = if deflate {
                CompressionMethod::DEFLATE
            } else {
                CompressionMethod::STORE
            };
            let (mut entry, config) = zip
                .new_file(name)
                .compression_method(method)
                .start()
                .unwrap();
            let descriptor = if deflate {
                let encoder =
                    flate2::write::DeflateEncoder::new(&mut entry, flate2::Compression::default());
                let mut writer = config.wrap(encoder);
                writer.write_all(data).unwrap();
                let (encoder, descriptor) = writer.finish().unwrap();
                encoder.finish().unwrap();
                descriptor
            } else {
                let mut writer = config.wrap(&mut entry);
                writer.write_all(data).unwrap();
                writer.finish().unwrap().1
            };
            entry.finish(descriptor).unwrap();
        }
        zip.finish().unwrap();
        bytes
    }

    let d = Fixture::new("result-artifact");
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into());
    let run = |rows: Value, contents: Option<&[u8]>, expected: Option<Value>| {
        let request = json!({"identifier":91,"attempt":2,"batch":1,"artifacts":rows});
        let mut command = Command::new(&executable);
        command
            .env_clear()
            .arg("compiler-result-artifact")
            .arg(d.file("request", request.to_string()));
        if let Some(bytes) = contents {
            command.arg(d.file("archive", bytes));
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.success(),
            expected.is_some(),
            "{request}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        if let Some(expected) = expected {
            assert_eq!(
                serde_json::from_slice::<Value>(&output.stdout).unwrap(),
                expected
            );
        } else {
            assert!(output.stdout.is_empty());
        }
    };
    let row = |data: &[u8]| {
        json!({"id":133,"name":"compiler-result-2-1","expired":false,
        "digest":format!("sha256:{:x}",Sha256::digest(data))})
    };
    let json = br#"{"lanes":[0]}"#;
    let member = ["result.json"];
    let other = json!({"name":"compiler-result-1-1"});
    run(json!([other]), None, Some(Value::Null));
    for deflate in [true, false] {
        let bytes = archive(&member, json, deflate);
        let mut artifact = row(&bytes);
        run(json!([other, artifact]), None, Some(json!(133)));
        run(json!([artifact]), Some(&bytes), Some(json!({"lanes":[0]})));
        artifact["workflow_run"] = json!({"id":91});
        run(json!([artifact]), Some(&bytes), Some(json!({"lanes":[0]})));
        run(json!([artifact, artifact]), None, None);
        for (name, value) in [
            ("expired", json!(true)),
            ("workflow_run", json!({"id":92})),
            ("id", json!(0)),
        ] {
            let mut invalid = artifact.clone();
            invalid[name] = value;
            run(json!([invalid]), None, None);
        }
        run(json!([artifact]), Some(b"different bytes"), None);
        if !deflate {
            // Keep the outer digest valid while breaking the local header or the member CRC.
            for needle in [b"result.json".as_slice(), b"0".as_slice()] {
                let mut damaged = bytes.clone();
                let index = if needle == b"0" {
                    bytes.windows(json.len()).position(|w| w == json).unwrap() + json.len() - 3
                } else {
                    bytes
                        .windows(needle.len())
                        .position(|w| w == needle)
                        .unwrap()
                };
                assert_eq!(damaged[index], needle[0]);
                damaged[index] += 1;
                run(json!([row(&damaged)]), Some(&damaged), None);
            }
        }
    }
    for bytes in [
        archive(&["other"], json, false),
        archive(&["result.json", "extra"], json, false),
        archive(&["result.json", "result.json"], json, false),
        archive(&member, b"invalid json", true),
        b"invalid zip".to_vec(),
    ] {
        run(json!([row(&bytes)]), Some(&bytes), None);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn pending_compiler_schedule() {
    let d = Fixture::new("schedule");
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into());
    let run = |data: &Value, success| {
        let output = Command::new(&executable)
            .env_clear()
            .arg("check-compiler-schedule")
            .arg(d.file("schedule", data.to_string()))
            .output()
            .unwrap();
        assert_eq!(
            output.status.success(),
            success,
            "{data}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stdout.is_empty());
    };
    let a = "a".repeat(64);
    let b = "b".repeat(64);
    let unit = json!({"key":"cached","asset":"output","members":["A"],"deps":[],
                      "artifact_kind":"compiler","fingerprint":a});
    let mut row = unit.clone();
    row["sha256"] = json!("c".repeat(64));
    row["bytes"] = json!(14);
    row["version"] = json!("actions-cache");
    let req = json!({"units":{(a.clone()):unit,(b.clone()):{"deps":[a]}},
                     "receipts":{(a.clone()):row},"lane_count":3,
                     "pending":{"units":[b],"lanes":[2,0],"lane_units":{"0":[],"2":[a,b]}}});
    run(&req, true);
    let mut resume = req.clone();
    resume["pending"]["units"] = json!([a, b]);
    run(&resume, true);
    resume["receipts"] = json!({});
    run(&resume, true);
    run(
        &json!({"units":{},"receipts":{},"lane_count":0,
                "pending":{"units":[],"lanes":[],"lane_units":{}}}),
        true,
    );

    for (path, value) in [
        ("/pending/units", json!([b, b])),
        ("/pending/units", json!(["d".repeat(64)])),
        ("/pending/units", json!([true])),
        ("/pending/units", json!(null)),
        ("/pending/lanes", json!([2, 0, 2])),
        ("/pending/lanes", json!([2, false])),
        ("/pending/lanes", json!([2, 0.0])),
        ("/pending/lanes", json!([-1, 0])),
        ("/lane_count", json!(2)),
        ("/pending/lane_units", json!({"2":[a]})),
        ("/pending/lane_units", json!({"0":[],"2":[],"1":[]})),
        ("/pending/lane_units", json!({"0":[],"02":[]})),
        ("/pending/lane_units/2", json!([a, a])),
        ("/pending/lane_units/2", json!(["d".repeat(64)])),
        ("/pending/lane_units/2", json!([null])),
        ("/receipts", json!({})),
    ] {
        let mut bad = req.clone();
        *bad.pointer_mut(path).unwrap() = value;
        run(&bad, false);
    }
    let mut bad = req.clone();
    bad["units"][&b]["deps"] = json!([a, a]);
    run(&bad, false);
    bad = req.clone();
    bad["receipts"][&a]["sha256"] = json!("broken");
    run(&bad, false);
    bad = req.clone();
    bad["units"]["X"] = json!({"deps":[]});
    bad["pending"]["units"] = json!(["X", b]);
    run(&bad, false);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compiler_dispatch() {
    let d = Fixture::new("compiler-dispatch");
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into());
    let call = |name: &str, req: &Value| {
        let mut command = Command::new(&executable);
        command
            .env_clear()
            .arg(name)
            .arg(d.file("request", req.to_string()));
        if name == "encode-compiler-dispatch" {
            command.arg(d.file("receipts", "{}"));
        }
        let output = command.output().unwrap();
        if output.status.success() {
            Some(serde_json::from_slice::<Value>(&output.stdout).unwrap())
        } else {
            assert_eq!(output.status.code(), Some(1));
            assert!(output.stdout.is_empty());
            None
        }
    };

    let source = "a".repeat(40);
    let a = "a".repeat(64);
    let b = "b".repeat(64);
    let c = "c".repeat(64);
    let d_key = "d".repeat(64);
    let mut pin =
        json!({"kind":"compiler","source":source,"version":format!("lean-modules-{source}")});
    assert_eq!(call("check-compiler-release", &pin).unwrap(), source);
    pin["version"] = json!("lean-modules-other");
    assert!(call("check-compiler-release", &pin).is_none());

    let mut req = json!({"matrix":false,"maximum":21,"active":19,"sent":19,"serial":23,"unit_size":1000,"shard_size":4001,
        "graph":{"units":{},"received":[],"waiting":[],"lanes":{"0":[],"1":[]}}});
    let plan = |req: &Value| call("plan-compiler-dispatch", req).unwrap();
    let wave = plan(&req);
    assert_eq!(
        wave,
        json!({"serial":24,"sent":20,"groups":[["shards",[0,1]]],"again":false,"wait":false})
    );
    req["active"] = json!(21);
    assert_eq!(plan(&req)["groups"], json!([]));
    req["matrix"] = json!(true);
    req["active"] = json!(20);
    req["shard_size"] = json!(1);
    assert_eq!(plan(&req)["groups"], json!([["shards", [0]]]));
    req["active"] = json!(0);
    req["graph"]["lanes"] = json!({});
    assert!(call("plan-compiler-dispatch", &req).is_none());

    let mut req = json!({"parent_run":"1","parent_attempt":"2","source":source,"batch":3,"phase":"units","assignment":[a]});
    let encode = |req: &Value| call("encode-compiler-dispatch", req);
    let inline = encode(&req).unwrap();
    assert!(inline["digest"].is_null());
    assert_eq!(
        inline["payload"]["inputs"]["assignment"],
        json!([a]).to_string()
    );
    assert!(inline["payload"]["inputs"]["receipts"].is_string());
    req["inline_limit"] = json!(1);
    let digest = format!("{:x}", Sha256::digest(b"{}"));
    let external = encode(&req).unwrap();
    assert_eq!(external["digest"], digest);
    assert_eq!(external["payload"]["inputs"]["receipt_digest"], digest);
    req["phase"] = json!("matrix");
    req["assignment"] = json!([{"phase":"units","batch":3}]);
    assert_eq!(
        encode(&req).unwrap()["payload"]["inputs"]["bundle"],
        format!("sha256:{digest}")
    );
    req["dispatch_limit"] = json!(20);
    assert!(encode(&req).is_none());
    req["dispatch_limit"] = json!(65535);
    req["assignment"] = json!([{"phase":"units","batch":3},{"phase":"shards","batch":3}]);
    assert!(encode(&req).is_none());

    let mut state = json!({"matrix":true,"required":[a,b,c,d_key],"received":[a,b],"running":[d_key],
        "waiting":[],"lanes":[],"finished":[3],"affected":[a],"fresh":[],"pending":[2],
        "attempts":{},"failed":[[91,3,"units",[c],"failure"],[91,4,"shards",[1,2],"cancelled"]]});
    let recover = |state: &Value| call("recover-compiler-dispatch", state).unwrap();
    let result = recover(&state);
    assert_eq!(result["waiting"], json!([a, c]));
    assert_eq!(result["received"], json!([b]));
    assert_eq!(result["lanes"], json!([2]));
    assert_eq!(result["finished"], json!([1, 3]));
    assert_eq!(result["counts"], json!([1, 1]));
    assert!(result["error"].is_null());
    state["attempts"] = json!({format!("units/{c}"):[87,89]});
    assert!(
        recover(&state)["error"]
            .as_str()
            .unwrap()
            .contains("[87, 89, 91]")
    );
    state["fresh"] = json!([a, c]);
    state["matrix"] = json!(false);
    let result = recover(&state);
    assert_eq!(result["waiting"], json!([b]));
    assert!(result["error"].is_null());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compiler_job_outcomes() {
    let d = Fixture::new("compiler-jobs");
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into());
    let call = |command: &str, data: Value| {
        let output = Command::new(&executable)
            .env_clear()
            .arg(command)
            .arg(d.file("request", data.to_string()))
            .output()
            .unwrap();
        if output.status.success() {
            Some(serde_json::from_slice::<Value>(&output.stdout).unwrap())
        } else {
            assert_eq!(output.status.code(), Some(1));
            assert!(output.stdout.is_empty());
            None
        }
    };
    let dispatch =
        json!({"workflow_id":74,"title":"Compiler release 1/1/2 matrix","repo":"owner/project"});
    let mut row = json!({"id":91,"workflow_id":74,"display_title":dispatch["title"],
        "actor":{"login":"github-actions[bot]"},"event":"workflow_dispatch","head_branch":"dev",
        "repository":{"full_name":"owner/project"},"head_repository":{"full_name":"owner/project"},
        "status":"in_progress"});
    let mut rows = vec![row.clone()];
    for key in [
        "workflow_id",
        "display_title",
        "actor",
        "event",
        "head_branch",
        "repository",
        "head_repository",
    ] {
        let mut bad = row.clone();
        bad[key] = Value::Null;
        rows.push(bad);
    }
    assert_eq!(
        call(
            "select-compiler-runs",
            json!({"dispatch":dispatch,"rows":rows})
        ),
        Some(json!([91]))
    );
    let resolve = |poll: u64, rows: Value| {
        call(
            "resolve-compiler-dispatch",
            json!({"dispatch":dispatch,"poll":poll,"rows":rows}),
        )
    };
    for (n, delay) in [1, 4, 10, 20, 40].into_iter().enumerate() {
        let listing = if n == 0 { json!([]) } else { json!(&rows[1..]) };
        assert_eq!(
            resolve(n as u64, listing),
            Some(json!({"poll":n+1,"delay":delay}))
        );
    }
    for poll in 1..=5 {
        assert_eq!(resolve(poll, json!(rows)), Some(json!({"identifier":91})));
    }
    let missing = resolve(5, json!([])).unwrap();
    assert_eq!(
        missing,
        json!({"error":"cannot identify the child run for Compiler release 1/1/2 matrix"})
    );
    assert!(resolve(0, json!(rows)).is_none());
    assert!(resolve(6, json!([])).is_none());
    assert!(resolve(1, json!([row, row])).is_none());
    let mut other = row.clone();
    other["id"] = json!(92);
    assert!(resolve(5, json!([row, other])).is_none());
    for bad in [json!(null), json!(0), json!(-1), json!(true), json!("92")] {
        other["id"] = bad;
        assert!(resolve(2, json!([other])).is_none());
    }
    let poll = |req: Value| call("compiler-job-results", req);
    let mut request =
        json!({"identifier":91,"matrix":true,"batches":[2,3],"dispatch":dispatch,"row":null});
    assert_eq!(poll(request.clone()), Some(json!({"fetch":"run"})));
    request["row"] = row.clone();
    assert_eq!(poll(request.clone()), Some(json!({"fetch":"jobs"})));
    let job =
        json!({"name":"compiler batch 2","run_id":91,"status":"completed","conclusion":"success"});
    request["jobs"] = json!([{"name":"other"},job,{"name":"compiler batch 3","run_id":91,"status":"in_progress"}]);
    assert_eq!(
        poll(request.clone()),
        Some(json!({"results":[[2,"success"]]}))
    );
    row["status"] = json!("completed");
    row["conclusion"] = json!("failure");
    request["row"] = row.clone();
    assert_eq!(
        poll(request.clone()),
        Some(json!({"results":[[2,"success"],[3,"missing completed job in failure matrix"]]}))
    );
    for (field, bad) in [
        ("run_id", json!(92)),
        ("run_attempt", json!(2)),
        ("conclusion", Value::Null),
    ] {
        let mut changed = request.clone();
        changed["jobs"][1][field] = bad;
        assert!(poll(changed).is_none());
    }
    request["jobs"] = json!([job, job]);
    assert!(poll(request.clone()).is_none());
    request["jobs"] = json!([]);
    for (field, bad) in [
        ("id", json!(92)),
        ("run_attempt", json!(2)),
        ("actor", Value::Null),
    ] {
        let mut changed = request.clone();
        changed["exact"] = json!(true);
        changed["row"][field] = bad;
        assert!(poll(changed).is_none());
    }
    request["matrix"] = json!(false);
    request["batches"] = json!([2]);
    assert_eq!(
        poll(request.clone()),
        Some(json!({"results":[[2,"failure"]]}))
    );
    request["row"]["display_title"] = Value::Null;
    assert_eq!(poll(request.clone()), Some(json!({"fetch":"run"})));
    request["exact"] = json!(true);
    assert!(poll(request.clone()).is_none());
    request["row"]["status"] = json!("queued");
    assert_eq!(poll(request), Some(json!({"results":[]})));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn assigned_compiler_results() {
    let d = Fixture::new("assigned-results");
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into());
    let a = "a".repeat(64);
    let b = "b".repeat(64);
    let unit = |k: &str| {
        json!({"key":k,"asset":"out","members":["A"],
                          "artifact_kind":"compiler","fingerprint":k})
    };
    let row = |k: &str| {
        let mut value = unit(k);
        value["sha256"] = json!("d".repeat(64));
        value["bytes"] = json!(18);
        value["version"] = json!("actions-cache");
        value
    };
    let check = |phase: &str, assignment: Value, receipts: Value, ok: bool| {
        let req = json!({"phase":phase,"assignment":assignment,"receipts":receipts,
                         "units":{(a.clone()):unit(&a),(b.clone()):unit(&b)}});
        let output = Command::new(&executable)
            .env_clear()
            .arg("check-compiler-batch")
            .arg(d.file("request", req.to_string()))
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(if ok { 0 } else { 1 }),
            "{req}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stdout.is_empty());
    };
    let both = json!({(a.clone()):row(&a),(b.clone()):row(&b)});
    let one = json!({(a.clone()):row(&a)});
    check("units", json!([b, a]), both.clone(), true);
    check("units", json!([a]), one.clone(), true);
    check("units", json!([b]), one.clone(), false);
    check("units", json!([a, b]), one.clone(), false);
    check("units", json!([a, a]), both.clone(), false);
    check("units", json!([a]), both, false);
    check("units", json!([a]), json!({(a.clone()):row(&b)}), false);
    check("units", json!([]), json!({}), false);
    check("other", json!([a]), one, false);
    check("shards", json!([0, 2]), json!({"lanes":[0,2]}), true);
    for lanes in [
        json!([]),
        json!([1, 1]),
        json!([false]),
        json!([-1]),
        json!([1.0]),
    ] {
        check("shards", lanes.clone(), json!({"lanes":lanes}), false);
    }
    for result in [
        json!({"lanes":[2,0]}),
        json!({"lanes":[false,2]}),
        json!({"lanes":[0]}),
        json!({"lanes":[0,2],"other":true}),
        json!([]),
        json!({}),
    ] {
        check("shards", json!([0, 2]), result, false);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn partial_compiler_receipts() {
    let d = Fixture::new("partial-receipts");
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into());
    let run = |data: &Value| {
        Command::new(&executable)
            .env_clear()
            .arg("check-compiler-results")
            .arg(d.file("request", data.to_string()))
            .output()
            .unwrap()
    };
    let k = "a".repeat(64);
    let unit = json!({"key":"joined","asset":"output","members":["A","B"],"deps":["parent"],
                      "artifact_kind":"compiler","fingerprint":k});
    let mut row = unit.clone();
    row["sha256"] = json!("c".repeat(64));
    row["bytes"] = json!(14);
    row["version"] = json!("actions-cache");
    let req = json!({"units":{(k.clone()):unit},"receipts":{(k.clone()):row}});
    for request in [&req, &json!({"units":{},"receipts":{}})] {
        let result = run(request);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert!(result.stdout.is_empty());
    }
    for (field, value) in [
        ("key", json!("other")),
        ("members", json!(["B", "A"])),
        ("fingerprint", json!("b".repeat(64))),
        ("asset", json!("other")),
        ("artifact_kind", json!("report")),
        ("bytes", json!(true)),
        ("bytes", json!(0)),
        ("sha256", json!("C".repeat(64))),
        ("version", json!("")),
    ] {
        let mut bad = req.clone();
        bad["receipts"][&k][field] = value;
        assert!(!run(&bad).status.success(), "{field}");
    }
    for bad in [
        json!({"units":{}, "receipts":req["receipts"]}),
        json!({"units":req["units"], "receipts":[]}),
    ] {
        assert!(!run(&bad).status.success());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compiler_receipt_scopes() {
    let d = Fixture::new("receipt-scopes");
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into());
    let run = |data: &Value| {
        Command::new(&executable)
            .env_clear()
            .arg("compiler-receipt-scopes")
            .arg(d.file("request", data.to_string()))
            .output()
            .unwrap()
    };
    let req = json!({
        "units":{"a":{"members":["A"],"deps":[]},"b":{"members":["B"],"deps":["a"]},
                 "c":{"members":["C"],"deps":["a"]},"d":{"members":["D"],"deps":["b","c"]}},
        "lanes":[["left"],["right"]],"shards":{"left":{"members":["Seed","B"]},"right":{"members":["C"]}},
        "received":["a","b","c","other"],
        "groups":[["units",["d"]],["shards",[0]],["units",["a"]],["shards",[1,0]]]
    });
    let output = run(&req);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        serde_json::from_slice::<Value>(&output.stdout).unwrap(),
        json!([["a", "b", "c"], ["a", "b"], ["a"], ["a", "b", "c"]])
    );
    let mut partial = req.clone();
    partial["received"] = json!(["a", "c"]);
    assert_eq!(
        serde_json::from_slice::<Value>(&run(&partial).stdout).unwrap(),
        json!([["a", "c"], ["a"], ["a"], ["a", "c"]])
    );
    for group in [
        json!(["shards", [2]]),
        json!(["units", ["missing"]]),
        json!(["units", ["a", "a"]]),
        json!(["shards", [0, 0]]),
        json!(["other", ["a"]]),
    ] {
        let mut bad = req.clone();
        bad["groups"][1] = group;
        let output = run(&bad);
        assert!(!output.status.success() && output.stdout.is_empty());
    }
    for (key, field, value) in [
        ("b", "deps", json!(["missing"])),
        ("c", "members", json!(["B"])),
    ] {
        let mut bad = req.clone();
        bad["units"][key][field] = value;
        assert!(!run(&bad).status.success());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn ready_compiler_batches() {
    let d = Fixture::new("ready-batches");
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into());
    let run = |data: &Value| {
        Command::new(&executable)
            .env_clear()
            .arg("ready-compiler-batches")
            .arg(d.file("request", data.to_string()))
            .output()
            .unwrap()
    };
    let select = |data: &Value| {
        let output = run(data);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        serde_json::from_slice::<Value>(&output.stdout).unwrap()
    };
    let mut req = json!({
        "units":{"a":{"rank":4,"deps":[]},"b":{"rank":1,"deps":["a"]},
                 "c":{"rank":2,"deps":["a"]},"d":{"rank":0,"deps":["b","c"]}},
        "waiting":["d","c","b","a"],"received":[],"lanes":{"9":["d"],"3":[]},
        "mode":"dispatch","unit_size":8,"shard_size":1,"slots":2,"limit":256
    });
    assert_eq!(
        select(&req),
        json!([["shards", [3]], ["units", ["a", "c", "b", "d"]]])
    );
    req["lanes"] = json!({"4":["a"]});
    assert_eq!(select(&req), json!([["units", ["a"]]]));
    req["lanes"] = json!({});
    req["mode"] = json!("omega");
    req["slots"] = json!(1);
    assert_eq!(
        select(&req),
        json!([["units", ["a"]], ["units", ["c", "b", "d"]]])
    );
    req["waiting"] = json!(["b", "c", "d"]);
    assert!(!run(&req).status.success());
    req["mode"] = json!("dispatch");
    assert_eq!(select(&req), json!([]));
    req["received"] = json!(["a"]);
    req["unit_size"] = json!(1);
    assert_eq!(select(&req), json!([["units", ["c"]]]));
    req["slots"] = json!(2);
    assert_eq!(select(&req), json!([["units", ["c"]], ["units", ["b"]]]));
    for (key, value) in [
        ("waiting", json!(["b", "b"])),
        ("waiting", json!(["a"])),
        ("slots", json!(0)),
        ("limit", json!(257)),
        ("unit_size", json!(0)),
        ("shard_size", json!(0)),
    ] {
        let mut bad = req.clone();
        bad[key] = value;
        let output = run(&bad);
        assert!(!output.status.success() && output.stdout.is_empty());
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compose_compiler_matrix() {
    let d = Fixture::new("compose-matrix");
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into());
    let path = d.0.join("bundle");
    let a = "a".repeat(64);
    let b = "b".repeat(64);
    let row = json!({"version":"\u{3b1}","bytes":10});
    let units = json!([8,"units",[a],{&b:row}]);
    let shards = json!([3,"shards",[0],{&b:row}]);
    let run = |data: &Value| {
        Command::new(&executable)
            .env_clear()
            .arg("compose-compiler-matrix")
            .arg(d.file("groups", data.to_string()))
            .arg(&path)
            .output()
            .unwrap()
    };
    for invalid in [
        json!([]),
        json!([units, units]),
        json!([units,[9,"units",[a],{&b:{"bytes":9}}]]),
        json!([[0, "units", [a], {}]]),
        json!([[1, "other", [0], {}]]),
        json!([[1, "shards", [], {}]]),
        json!([[1, "units", [a, a], {}]]),
        json!([[1, "units", [0], {}]]),
        json!([[1, "shards", [-1], {}]]),
    ] {
        let out = run(&invalid);
        assert!(
            !out.status.success() && out.stdout.is_empty() && !path.exists(),
            "{out:?}"
        );
    }
    let mut group = (1..=257)
        .map(|i| json!([i,"shards",[i],{&b:row}]))
        .collect::<Vec<_>>();
    assert!(!run(&json!(group)).status.success() && !path.exists());
    group.pop();
    assert!(run(&json!(group)).status.success());
    let data = fs::read_to_string(&path).unwrap();
    assert_eq!(data.matches(r"\u03b1").count(), 1);
    assert_eq!(
        serde_json::from_str::<Value>(&data).unwrap()["batches"]
            .as_object()
            .unwrap()
            .len(),
        256
    );
    fs::remove_file(&path).unwrap();
    let out = run(&json!([units, shards]));
    assert!(out.status.success(), "{out:?}");
    let jobs = String::from_utf8(out.stdout).unwrap();
    assert_eq!(
        jobs.trim(),
        r#"[{"batch":8,"phase":"units"},{"batch":3,"phase":"shards"}]"#
    );
    let source = "a".repeat(40);
    let plan = d.file(
        "plan",
        json!({"source":source,"kind":"compiler","compiler_dag":{"units":{&a:{}}},"lanes":[[]]})
            .to_string(),
    );
    for (id, phase, assignment) in [("8", "units", json!([a])), ("3", "shards", json!([0]))] {
        let receipts = d.0.join(id);
        let selected = Command::new(&executable)
            .env_clear()
            .env("COMPILER_SOURCE", &source)
            .env("COMPILER_BATCH", id)
            .env("COMPILER_BATCH_PHASE", phase)
            .env("COMPILER_ASSIGNMENT", jobs.trim())
            .arg("select-compiler-matrix")
            .arg(&plan)
            .arg(&path)
            .arg(&receipts)
            .output()
            .unwrap();
        assert!(selected.status.success(), "{selected:?}");
        assert_eq!(
            serde_json::from_slice::<Value>(&selected.stdout).unwrap(),
            json!({"phase":phase,"assignment":assignment})
        );
        assert_eq!(
            serde_json::from_slice::<Value>(&fs::read(receipts).unwrap()).unwrap(),
            json!({&b:row})
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn select_compiler_matrix() {
    let dir = Fixture::new("compiler-matrix");
    let source = "a".repeat(40);
    let (a, b, c) = ("a".repeat(64), "b".repeat(64), "c".repeat(64));
    let jobs = json!([{"batch":5,"phase":"units"},{"batch":7,"phase":"shards"}]);
    let plan = dir.file("plan",json!({"kind":"compiler","source":source,"compiler_dag":{"units":{&a:{},&b:{}}},"lanes":[[],[]]}).to_string());
    let bundle = json!({"batches":{
        "5":{"phase":"units","assignment":[b,a],"receipts":[c]},
        "7":{"phase":"shards","assignment":[1,0],"receipts":[]}},
        "receipts":{&c:{"version":"verified"},&a:{"version":"unrelated"}}});
    let path = dir.0.join("receipts");
    let run = |batch: &str,
               phase: &str,
               list: &Value,
               data: &Value,
               extra: (&str, &str),
               expected: Option<Value>| {
        let executable = std::env::var_os("STAGED_PUBLICATION_BINARY")
            .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into());
        let out = Command::new(executable)
            .env_clear()
            .env("COMPILER_SOURCE", &source)
            .env("COMPILER_BATCH", batch)
            .env("COMPILER_BATCH_PHASE", phase)
            .env("COMPILER_ASSIGNMENT", list.to_string())
            .env(extra.0, extra.1)
            .arg("select-compiler-matrix")
            .arg(&plan)
            .arg(dir.file("bundle", data.to_string()))
            .arg(&path)
            .output()
            .unwrap();
        if let Some(receipts) = expected {
            assert!(out.status.success(), "{out:?}");
            assert_eq!(
                serde_json::from_slice::<Value>(&out.stdout).unwrap(),
                json!({"phase":phase,"assignment":data["batches"][batch]["assignment"]})
            );
            assert_eq!(
                serde_json::from_slice::<Value>(&fs::read(&path).unwrap()).unwrap(),
                receipts
            );
            fs::remove_file(&path).unwrap();
        } else {
            assert!(
                !out.status.success() && out.stdout.is_empty() && !path.exists(),
                "{out:?}"
            );
        }
    };
    let empty = ("COMPILER_RECEIPTS", "");
    run(
        "5",
        "units",
        &jobs,
        &bundle,
        empty,
        Some(json!({&c:{"version":"verified"}})),
    );
    run("7", "shards", &jobs, &bundle, empty, Some(json!({})));
    for (batch, phase) in [("05", "units"), ("5", "shards"), ("8", "units")] {
        run(batch, phase, &jobs, &bundle, empty, None);
    }
    for extra in [
        ("COMPILER_SOURCE", "wrong"),
        ("COMPILER_RECEIPTS", "other"),
        ("COMPILER_RECEIPT_DIGEST", "other"),
    ] {
        run("5", "units", &jobs, &bundle, extra, None);
    }
    for list in [
        json!([jobs[0], jobs[0]]),
        json!([jobs[0]]),
        json!(Vec::from_iter(
            (1..=257).map(|batch| json!({"batch":batch,"phase":"units"}))
        )),
    ] {
        run("5", "units", &list, &bundle, empty, None);
    }
    for (field, value) in [
        ("receipts", json!([c, c])),
        ("receipts", json!([b])),
        ("assignment", json!([])),
        ("assignment", json!([a, a])),
        ("assignment", json!([c])),
        ("phase", json!("shards")),
    ] {
        let mut bad = bundle.clone();
        bad["batches"]["5"][field] = value;
        run("5", "units", &jobs, &bad, empty, None);
    }
    let mut bad = bundle;
    bad["batches"]["7"]["assignment"] = json!([2]);
    run("7", "shards", &jobs, &bad, empty, None);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn assemble_resolved_module_index() {
    let dir = Fixture::new("assemble");
    let source = "a".repeat(40);
    let base = format!("lean-modules-{source}");
    let schema = "lean-module-shards-v1";
    let run = |plan: &Value, partials: &Value, expected: Option<&Value>| {
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .arg("assemble-module-index")
            .arg(dir.file("plan.json", plan.to_string()))
            .arg(dir.file("partials.json", partials.to_string()))
            .output()
            .unwrap();
        if let Some(index) = expected {
            assert!(out.status.success(), "{out:?}");
            assert_eq!(
                out.stdout,
                index.to_string().replace('\u{03b1}', "\\u03b1").as_bytes()
            );
        } else {
            assert_eq!(out.status.code(), Some(1), "{out:?}");
            assert!(out.stdout.is_empty(), "{out:?}");
            assert!(!out.stderr.is_empty());
        }
    };
    for kind in ["compiler", "report"] {
        let report = kind == "report";
        let version = if report {
            format!("{base}-report")
        } else {
            base.clone()
        };
        let inputs = json!([[schema, kind], "mathlib", [["A", "alpha"]]]);
        let hash = format!("{:x}", Sha256::digest(inputs.to_string().as_bytes()));
        let shard = json!({"members":["A"],"key":"physical","fingerprint":hash,"assembly":"unit"});
        let mut issued = shard.clone();
        issued["asset"] = json!("\u{03b1}");
        let partials = json!({"one":issued});
        let mut index = json!({"schema":schema,"version":version,"source":source,"mathlib":"mathlib",
            "kind":kind,"targets":{"A":{"key":"alpha","shard":"one"}}});
        if report {
            index["compiler_version"] = json!(base);
            index["combined_report_version"] = Value::Null;
        }
        let mut plan = index.clone();
        plan["shards"] = json!({"one":shard});
        plan["inherited"] = json!({});
        index["shards"] = partials.clone();
        run(&plan, &partials, Some(&index));
        plan["compiler_dag"] = json!({"coherent":!report,"environment":{"os":"macos"}});
        if !report {
            index["compiler_environment"] = json!({"os":"macos"});
            index["compiler_imports_verified"] = json!(1);
        }
        run(&plan, &partials, Some(&index));
        let mut inherited = plan.clone();
        inherited["inherited"] = partials.clone();
        let mut alternate = partials.clone();
        alternate["one"]["asset"] = json!("alternate");
        run(&inherited, &alternate, Some(&index));
        inherited["inherited"]["one"]["fingerprint"] = json!("foreign");
        run(&inherited, &partials, Some(&index));
        for field in ["fingerprint", "assembly", "members", "key"] {
            let mut bad = partials.clone();
            bad["one"][field] = json!("wrong");
            if field == "key" && !report {
                let mut other = index.clone();
                other["shards"] = bad.clone();
                run(&plan, &bad, Some(&other));
            } else {
                run(&plan, &bad, None);
            }
        }
        run(&plan, &json!({}), None);
        let mut bad = plan.clone();
        bad["targets"]["A"]["key"] = json!("changed");
        run(&bad, &partials, None);
        bad = plan.clone();
        bad["source"] = json!("b".repeat(40));
        run(&bad, &partials, None);
        plan["historical_index"] = json!(true);
        run(&plan, &partials, None);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn reuse_immutable_index_after_repartition() {
    let dir = Fixture::new("reuse");
    let source = "a".repeat(40);
    let tag = format!("lean-modules-{source}");
    let schema = "lean-module-shards-v1";
    for kind in ["compiler", "report", "historical"] {
        let historical = kind == "historical";
        let report = kind == "report";
        let domain = if historical {
            json!(schema)
        } else {
            json!([schema, kind])
        };
        let version = if report {
            format!("{tag}-report")
        } else {
            tag.clone()
        };
        let inputs = json!([domain, "mathlib", [["A", "alpha"], ["B", "beta"]]]);
        let address = format!("{:x}", Sha256::digest(serde_json::to_vec(&inputs).unwrap()));
        let mut plan = json!({"schema":schema,"source":source,"version":version,"mathlib":"mathlib",
            "kind":if report {"report"} else {"compiler"}, "historical_index":historical,
            "targets":{"A":{"key":"alpha","shard":"one"},"B":{"key":"beta","shard":"two"}}});
        if report {
            plan["compiler_version"] = json!(tag);
        } else if !historical {
            plan["compiler_dag"] = json!({"coherent":true});
        }
        let mut index = plan.clone();
        index.as_object_mut().unwrap().remove("historical_index");
        index.as_object_mut().unwrap().remove("compiler_dag");
        if historical {
            index.as_object_mut().unwrap().remove("kind");
        } else if !report {
            index["compiler_imports_verified"] = json!(1);
        }
        for name in ["A", "B"] {
            index["targets"][name]["shard"] = json!("both");
        }
        index["shards"] = json!({"both":{"members":["A","B"],"fingerprint":address}});
        let test = |plan: &Value, index: &Value, ok: bool| {
            let bytes = serde_json::to_vec_pretty(index).unwrap();
            let output = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
                .env_clear()
                .arg("reuse-module-index")
                .arg(dir.file("plan.json", plan.to_string()))
                .arg(dir.file("index.json", &bytes))
                .output()
                .unwrap();
            assert_eq!(
                output.status.code(),
                Some(if ok { 0 } else { 1 }),
                "{kind} {output:?}"
            );
            if ok {
                assert_eq!(output.stdout, bytes);
            } else {
                assert!(output.stdout.is_empty());
                assert!(!output.stderr.is_empty());
            }
        };
        test(&plan, &index, true);
        for (path, replacement) in [
            ("/version", json!("other")),
            ("/source", json!("other")),
            ("/targets/A/key", json!("substitute")),
            ("/shards", json!({})),
            ("/shards/both/members", json!(["B", "A"])),
            ("/shards/both/fingerprint", json!("other")),
        ] {
            let mut bad = index.clone();
            *bad.pointer_mut(path).unwrap() = replacement;
            test(&plan, &bad, false);
        }
        let mut bad = index.clone();
        bad["kind"] = json!("invalid");
        test(&plan, &bad, false);
        if report {
            bad = index.clone();
            bad["compiler_version"] = json!("other");
            test(&plan, &bad, false);
        } else if !historical {
            bad = index.clone();
            bad.as_object_mut()
                .unwrap()
                .remove("compiler_imports_verified");
            test(&plan, &bad, false);
        }
        let mut invalid_plan = plan.clone();
        invalid_plan.as_object_mut().unwrap().remove("mathlib");
        bad = index.clone();
        bad.as_object_mut().unwrap().remove("mathlib");
        let empty_revision = json!([domain, null, [["A", "alpha"], ["B", "beta"]]]);
        bad["shards"]["both"]["fingerprint"] = json!(format!(
            "{:x}",
            Sha256::digest(serde_json::to_vec(&empty_revision).unwrap())
        ));
        test(&invalid_plan, &bad, false);
        invalid_plan = plan.clone();
        invalid_plan["source"] = json!("different");
        bad = index.clone();
        bad["source"] = invalid_plan["source"].clone();
        test(&invalid_plan, &bad, false);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recover_release_receipts() {
    use std::os::unix::fs::PermissionsExt;
    for (case, kind, success) in [
        ("current", "compiler", true),
        ("absent", "compiler", true),
        ("duplicate", "report", true),
        ("starter", "report", true),
        ("zero", "compiler", true),
        ("bad-digest", "compiler", true),
        ("legacy", "compiler", true),
        ("assembly", "compiler", true),
        ("conflict", "compiler", false),
        ("gzip", "compiler", true),
        ("short", "compiler", true),
        ("bad-label", "report", true),
        ("overflow", "report", true),
        ("owned", "report", true),
        ("wrong-source", "report", false),
        ("two-owned", "report", false),
        ("unowned", "report", false),
        ("pages", "compiler", true),
        ("draft", "report", false),
    ] {
        let dir = Fixture::new(&format!("receipts-{case}"));
        let source = "a".repeat(40);
        let suffix = if kind == "report" { "-report" } else { "" };
        let tag = format!("lean-modules-{source}{suffix}");
        let older = format!("lean-modules-{}{suffix}", "b".repeat(40));
        let part = format!("{tag}-part-2");
        let base = format!("lean-modules-{}{suffix}", "c".repeat(40));
        let fp = "a".repeat(64);
        let digest = "b".repeat(64);
        let mut row = json!({"asset":"new.tar.gz","key":"new","fingerprint":fp,"members":["X"]});
        if case == "assembly" {
            row["assembly"] = json!("current");
        }
        let shared = matches!(case, "owned" | "wrong-source" | "unowned" | "pages");
        let plan = json!({"schema":"lean-module-shards-v1","kind":kind,"version":tag,"source":source,"base_version":base,"mathlib":"math","source_only":!shared,"shards":{"x":row}});
        dir.file("plan", plan.to_string());
        let mut asset = json!({"id":6,"name":"new.tar.gz","state":"uploaded","digest":format!("sha256:{digest}"),"size":180,"label":fp});
        if matches!(case, "legacy" | "assembly") {
            asset["name"] = json!("math-x.tar.gz");
        }
        if case == "bad-label" {
            asset["label"] = json!("other");
        }
        match case {
            "starter" => asset["state"] = json!("starter"),
            "zero" => asset["size"] = json!(0),
            "bad-digest" => asset["digest"] = json!("sha256:xyz"),
            _ => (),
        }
        if matches!(case, "gzip" | "short") {
            asset["label"] = Value::Null;
        }
        let release = |name: &str, files: Vec<Value>| json!({"tag_name":name,"draft":case=="draft","assets":files});
        let empty = matches!(case, "pages" | "overflow" | "unowned");
        dir.file(
            "current",
            release(&tag, if empty { vec![] } else { vec![asset.clone()] }).to_string(),
        );
        if matches!(case, "owned" | "wrong-source") {
            asset["digest"] = json!(format!("sha256:{}", "d".repeat(64)));
        }
        dir.file("old", release(&older, vec![asset.clone()]).to_string());
        if !matches!(case, "overflow" | "duplicate") {
            asset["digest"] = json!(format!("sha256:{}", "d".repeat(64)));
        }
        dir.file("part", release(&part, vec![asset.clone()]).to_string());
        dir.file(
            "extra",
            release(&format!("{older}-part-2"), vec![asset]).to_string(),
        );
        let has_part = matches!(case, "overflow" | "two-owned" | "conflict" | "duplicate");
        let mut refs = vec![json!({"ref":format!("refs/tags/{tag}-part-10000000")})];
        if has_part {
            refs.push(json!({"ref":format!("refs/tags/{part}")}));
        }
        dir.file("refs", json!(refs).to_string());
        let page = |names: Vec<&str>, next: bool| json!({"data":{"repository":{"refs":{"nodes":names.into_iter().map(|n|json!({"name":n})).collect::<Vec<_>>(),"pageInfo":{"hasNextPage":next,"endCursor":"more"}}}}});
        dir.file("first", page(vec![&tag], true).to_string());
        let extra_tag = format!("{older}-part-2");
        let stale_tag = format!("{tag}-part-3");
        dir.file(
            "second",
            page(
                if case == "unowned" {
                    vec![&older, &extra_tag, &base]
                } else {
                    vec![&older, &base, &stale_tag]
                },
                false,
            )
            .to_string(),
        );
        let object = if case == "wrong-source" {
            "0".repeat(40)
        } else {
            source.clone()
        };
        dir.file(
            "commit",
            json!({"object":{"type":"commit","sha":object}}).to_string(),
        );
        let mut bytes = vec![0x1f, 0x8b, 8, 8, 0, 0, 0, 0, 0, 0];
        bytes.extend(fp.bytes());
        if case != "short" {
            bytes.push(0);
        }
        dir.file("gzip", bytes);
        let gh = dir.file(
            "gh",
            r#"#!/bin/sh
set -eu
case "$*" in
 *graphql*cursor=more*) cat second ;;
 *graphql*) test "$SHARED" = true; cat first ;;
 *git/matching-refs/tags/"$TAG"-part-*) cat refs ;;
 *git/ref/tags/"$TAG") cat commit ;;
 *releases/tags/"$TAG") if [ "$CASE" = absent ]; then echo "gh: Not Found (HTTP 404)" >&2; exit 1; fi; cat current ;;
 *releases/tags/"$TAG"-part-2) cat part ;;
 *releases/tags/"$OLDER") cat old ;;
 *releases/tags/"$OLDER"-part-2) cat extra ;;
 *releases/assets/6*"Range: bytes=0-74"*) cat gzip ;;
 *) echo "unexpected request: $*" >&2; exit 71 ;;
esac
"#,
        );
        fs::set_permissions(gh, fs::Permissions::from_mode(0o755)).unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .current_dir(&dir.0)
            .args(["recover-module-receipts", "plan"])
            .env("CASE", case)
            .env("TAG", &tag)
            .env("OLDER", &older)
            .env("SHARED", shared.to_string())
            .env("PATH", format!("{}:/usr/bin:/bin", dir.0.display()))
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.success(), success, "{case}: {err}");
        if !success {
            assert!(
                result.stdout.is_empty() && !err.contains("unexpected request"),
                "{case}: {err}"
            );
            continue;
        }
        let actual: Value = serde_json::from_slice(&result.stdout).unwrap();
        if matches!(
            case,
            "assembly" | "bad-label" | "short" | "starter" | "zero" | "bad-digest" | "absent"
        ) {
            assert_eq!(actual, json!({}), "{case}");
            continue;
        }
        let mut expected = row;
        if case == "legacy" {
            expected["key"] = json!("math-x");
            expected["asset"] = json!("math-x.tar.gz");
        }
        expected["sha256"] = json!(digest);
        expected["bytes"] = json!(180);
        expected["version"] = json!(match case {
            "overflow" => part,
            "pages" => older,
            _ => tag,
        });
        assert_eq!(actual, json!({"x":expected}), "{case}");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn read_published_module_baseline() {
    use std::os::unix::fs::PermissionsExt;
    let d = Fixture::new("published-baseline");
    let git = d.file(
        "git",
        r#"#!/bin/sh
set -eu
case "$1" in
    -c)
        if [ "$CASE" = no-history ]; then exit 0; fi
        printf '%s\trefs/tags/%s\n' "$SOURCE" "$TAG"
        printf '%s\trefs/tags/%s\n' "$NEW" "$NEW_TAG"
        if [ "$CASE" = peeled ]; then printf '%s\trefs/tags/%s^{}\n' "$SOURCE" "$TAG"; fi ;;
    rev-list) printf '%s\n%s\n' "$NEW" "$SOURCE" ;;
    init|fetch) ;;
    *) exit 29 ;;
esac
"#,
    );
    let gh = d.file(
        "gh",
        r#"#!/bin/sh
set -eu
[ "$1" = api ]
[ "$#" = 3 ] || [ "$4" = -H ]
case "$3" in
    */branches/dev) printf '{"protected":true,"commit":{"sha":"%s"}}' "$NEW" ;;
    */git/ref/tags/"$TAG") cat "$FIX/ref" ;;
    */git/ref/heads/lean-modules-published*)
        printf '{"ref":"refs/%s","object":{"type":"commit","sha":"%s"}}' "${3#*/git/ref/}" "$NEW" ;;
    */releases/tags/"$NEW_TAG") cat "$FIX/candidate" ;;
    */releases/tags/"$TAG")
        if [ "$CASE" = transport ]; then exit 8; fi
        if [ "$CASE" = absent ]; then echo "(HTTP 404)" >&2; exit 1; fi
        cat "$FIX/catalog" ;;
    */releases/assets/12)
        if [ "$CASE" = corrupt ]; then echo bad; else cat "$FIX/data"; fi ;;
    *) exit 31 ;;
esac
"#,
    );
    for file in [gh, git] {
        fs::set_permissions(file, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let source = "a".repeat(40);
    let new = "b".repeat(40);
    for kind in ["compiler", "report"] {
        let suffix = if kind == "report" { "-report" } else { "" };
        let tag = format!("lean-modules-{source}{suffix}");
        let next = format!("lean-modules-{new}{suffix}");
        d.file("candidate",json!({"tag_name":next,"draft":false,"prerelease":false,"assets":[{"name":"candidate-index.json","state":"uploaded"}]}).to_string());
        for (case, exit) in [
            ("current", 0),
            ("fixed", 0),
            ("promotion", 0),
            ("candidate", 2),
            ("no-history", 2),
            ("moved", 2),
            ("absent", 2),
            ("transport", 1),
            ("conflict", 1),
            ("wrong-ref", 1),
            ("identity", 1),
            ("corrupt", 1),
            ("peeled", 1),
        ] {
            let bytes = format!(
                "{}\n",
                json!({"schema":"lean-module-shards-v1","version":tag,"source":if case=="identity"{&new}else{&source},"kind":kind})
            );
            d.file("data", &bytes);
            let hash = format!("sha256:{:x}", Sha256::digest(bytes.as_bytes()));
            let mut rows = vec![
                json!({"name":if case=="candidate"{"candidate-index.json"}else{"index.json"},"id":12,"state":"uploaded","digest":hash,"size":bytes.len(),"label":if matches!(case,"promotion"|"moved"|"conflict"){String::new()}else{format!("verified-{kind}-index")}}),
            ];
            if matches!(case, "promotion" | "conflict") {
                let record = json!({"index_digest":hash,"version":tag});
                let proof = format!("sha256:{:x}", Sha256::digest(record.to_string().as_bytes()));
                rows.push(json!({"name":"published.json","state":"uploaded","digest":if case=="conflict"{&hash}else{&proof}}));
            }
            d.file(
                "catalog",
                json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":rows}).to_string(),
            );
            d.file("ref",json!({"ref":format!("refs/tags/{tag}"),"object":{"type":"commit","sha":if case=="wrong-ref"{&new}else{&source}}}).to_string());
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
            cmd.env_clear()
                .current_dir(&d.0)
                .args(["read-published-index", kind])
                .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
                .env("FIX", &d.0)
                .env("SOURCE", &source)
                .env("TAG", &tag)
                .env("NEW", &new)
                .env("NEW_TAG", &next)
                .env("CASE", case);
            if !matches!(case, "current" | "no-history" | "peeled") {
                cmd.arg(&tag);
            }
            let out = cmd.output().unwrap();
            assert_eq!(
                out.status.code(),
                Some(exit),
                "{kind} {case}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            if exit == 0 {
                assert_eq!(out.stdout, bytes.as_bytes())
            } else {
                assert!(out.stdout.is_empty())
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recover_immutable_publication_layout() {
    use std::os::unix::fs::PermissionsExt;
    let d = Fixture::new("layout");
    let gh = d.file("gh", r#"#!/bin/sh
set -eu
[ "$1" = api ] && [ "$2" = --allow-escape-sequences ] || exit 8
case "$3" in
    */releases/tags/"$TAG")
        if [ "$CASE" = first ]; then echo "(HTTP 404)" >&2; exit 1; fi
        if [ "$CASE" = local ]; then exit 7; fi
        cat "$FIX/current" ;;
    */releases/tags/"$OLD")
        if [ "$CASE" = missing ]; then echo "(HTTP 404)" >&2; exit 1; fi
        cat "$FIX/original" ;;
    */git/ref/tags/*)
        tag=${3##*/}
        sha=${tag#lean-modules-}
        if [ "$CASE" = ref ]; then sha=bad; fi
        printf '{"ref":"refs/tags/%s","object":{"type":"commit","sha":"%s"}}' "$tag" "${sha%-report}" ;;
    */releases/assets/*) cat "$FIX/${3##*/}" ;;
    *) exit 9 ;;
esac
"#);
    fs::set_permissions(gh, fs::Permissions::from_mode(0o755)).unwrap();
    let source = "a".repeat(40);
    let prior = "b".repeat(40);
    let advanced = "c".repeat(40);
    let hash = |v: &Value| format!("{:x}", Sha256::digest(v.to_string().as_bytes()));
    let asset = |name: &str, id: u64, v: &Value| {
        d.file(&id.to_string(), v.to_string());
        json!({"name":name,"id":id,"state":"uploaded","size":v.to_string().len(),"digest":format!("sha256:{}",hash(v))})
    };
    for kind in ["compiler", "report"] {
        let suffix = if kind == "report" { "-report" } else { "" };
        let version = |s: &str| format!("lean-modules-{s}{suffix}");
        let tag = version(&source);
        let old = version(&prior);
        let index = |s: &str| json!({"schema":"lean-module-shards-v1","source":s,"version":version(s),"kind":kind,"targets":{"A":{"key":"k","shard":"S"}},"shards":{"S":{"members":["A"]}}});
        let fp = hash(&json!([
            ["lean-module-shards-v1", kind],
            "math",
            [["A", "k"]]
        ]));
        for case in [
            "candidate",
            "final",
            "original",
            "empty",
            "local",
            "historical",
            "cold",
            "first",
            "bad-input",
            "corrupt",
            "kind",
            "version",
            "mathlib",
            "fingerprint",
            "duplicate",
            "unknown",
            "absent",
            "missing",
            "ref",
            "wrong-index",
            "bad-capacity",
        ] {
            if kind == "report" && matches!(case, "historical" | "bad-input") {
                continue;
            }
            let mut req = json!({"source":source,"kind":kind,"mathlib":"math","mathlib_version":"m1","capacity":40,
                "base":index(&advanced),"targets":{"A":{"key":"k"}}});
            let mut layout = json!({"kind":kind,"version":tag,"mathlib_version":"m1","base_version":old,"capacity":21,"legacy":{"targets":{}},"partials":{"S":{}},"groups":{"S":["A"]},"fingerprint":fp});
            let mut candidate = index(&source);
            match case {
                "local" => req["base"] = candidate.clone(),
                "first" => {
                    req.as_object_mut().unwrap().remove("base");
                }
                "historical" | "bad-input" => {
                    candidate.as_object_mut().unwrap().remove("kind");
                    candidate["targets"]["A"]["compiler_input"] =
                        json!(if case == "bad-input" { "changed" } else { "k" });
                }
                "wrong-index" => candidate["source"] = json!(prior),
                "empty" => layout["base_version"] = Value::Null,
                "kind" => layout["kind"] = json!("other"),
                "version" => layout["version"] = json!(old),
                "mathlib" => layout["mathlib_version"] = json!("m2"),
                "bad-capacity" => layout["capacity"] = json!(0),
                "fingerprint" => layout["fingerprint"] = json!("bad"),
                "duplicate" => layout["groups"]["S"] = json!(["A", "A"]),
                "unknown" => layout["groups"]["S"] = json!(["B"]),
                "absent" => layout["groups"] = json!({}),
                _ => {}
            }
            let mut rows = vec![asset("publication-layout.json", 10, &layout)];
            if case == "cold" {
                rows[0]["state"] = json!("starter");
                rows[0]["size"] = json!(0);
            }
            if matches!(
                case,
                "candidate" | "corrupt" | "historical" | "bad-input" | "wrong-index"
            ) {
                rows.push(asset("candidate-index.json", 11, &candidate));
                if case == "corrupt" {
                    d.file("11", "bad");
                }
            }
            if matches!(case, "final" | "candidate" | "corrupt") {
                let mut final_index = index(&source);
                final_index["final"] = json!(true);
                rows.push(asset("index.json", 12, &final_index));
            }
            let catalog = |t: &str, assets: Vec<Value>| {
                json!({"tag_name":t,"draft":false,"prerelease":false,"assets":assets}).to_string()
            };
            d.file("current", catalog(&tag, rows));
            d.file(
                "original",
                catalog(&old, vec![asset("index.json", 13, &index(&prior))]),
            );
            let output = d.file("output", "");
            let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
                .env_clear()
                .env("FIX", &d.0)
                .env("TAG", &tag)
                .env("OLD", &old)
                .env("CASE", case)
                .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
                .env("GITHUB_OUTPUT", &output)
                .arg("recover-publication-layout")
                .arg(d.file("request", req.to_string()))
                .output()
                .unwrap();
            let receipt = fs::read_to_string(output).unwrap();
            let ok = matches!(
                case,
                "candidate"
                    | "final"
                    | "original"
                    | "empty"
                    | "local"
                    | "historical"
                    | "cold"
                    | "first"
            );
            assert_eq!(result.status.success(), ok, "{kind} {case} {result:?}");
            if !ok {
                assert!(result.stdout.is_empty() && receipt.is_empty());
                continue;
            }
            let value: Value = serde_json::from_slice(&result.stdout).unwrap();
            if matches!(case, "candidate" | "final" | "historical") {
                assert_eq!(
                    receipt,
                    format!("candidate_sha256={}\n", hash(&value["base"]))
                );
                assert_eq!(value["base"]["final"] == true, case == "final");
            } else {
                assert!(receipt.is_empty());
            }
            match case {
                "first" => {
                    assert!(value["base"].is_null() && value["layout"].is_null());
                    assert_eq!(value["finished"], false);
                }
                "original" | "empty" => {
                    assert_eq!(
                        value["base"],
                        if case == "original" {
                            index(&prior)
                        } else {
                            Value::Null
                        }
                    );
                    assert_eq!(value["layout"], layout);
                    assert_eq!(value["capacity"], 21);
                    assert_eq!(value["legacy"], layout["legacy"]);
                }
                "cold" => {
                    assert_eq!(value["base"], index(&advanced));
                    assert_eq!(value["capacity"], 40);
                    assert!(value["layout"].is_null());
                }
                "historical" => assert_eq!(value["historical_index"], true),
                _ => {
                    assert_eq!(value["finished"], true);
                    assert!(value["layout"].is_null());
                }
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compiler_source_graph() {
    use std::os::unix::fs::PermissionsExt;
    let d = Fixture::new("compiler-graph");
    let init = Command::new("git")
        .args(["init", "-q"])
        .current_dir(&d.0)
        .status()
        .unwrap();
    assert!(init.success());
    for folder in [
        "src",
        "D5",
        "Reg",
        "tools/lean-inspector",
        "tools/lean-inspector-reg",
        "tools/lean-inspector-interface",
    ] {
        fs::create_dir_all(d.0.join(folder)).unwrap();
    }
    d.file("lakefile.toml", "name='host'");
    d.file(
        "Reg/lakefile.toml",
        "name='reg'\nbuildDir='../.lake/build/reg'",
    );
    d.file("tools/lean-inspector-reg/lakefile.toml","name='regInspector'\nbuildDir='../../.lake/build/regInspector'\n[[lean_lib]]\nname='Bound'");
    d.file(
        "tools/lean-inspector-interface/lakefile.toml",
        "name='interface'\nbuildDir='../../.lake/build/interface'",
    );
    d.file("tools/lean-inspector/Bound.lean", "");
    d.file("src/Leaf.lean", "");
    d.file("D5/Root.lean", "import Leaf");
    d.file("Reg/Two.lean", "");
    let parser=d.file("lean",r#"#!/bin/sh
set -eu
[ "$*" = "--deps-json --stdin" ]
printf '{"imports":['
n=0
while IFS= read -r file; do
    [ "$n" = 0 ] || printf ','
    n=$((n+1))
    case "$file" in
      D5/Root.lean) printf '{"errors":[],"result":{"imports":[{"module":"Leaf"},{"module":"Init"}]}}' ;;
      D5/Error.lean) printf '{"errors":["parse"]}' ;;
      *) printf '{"errors":[],"result":{"imports":[]}}' ;;
    esac
done
echo "$n" >> batches
printf ']}'
"#);
    fs::set_permissions(&parser, fs::Permissions::from_mode(0o755)).unwrap();
    let run = |args: &[&str], ok: bool| {
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
            .env("HOME", &d.0)
            .current_dir(&d.0)
            .arg("compiler-source-graph")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(
            result.status.success(),
            ok,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if ok {
            serde_json::from_slice::<Value>(&result.stdout).unwrap()
        } else {
            assert!(result.stdout.is_empty());
            Value::Null
        }
    };
    let single = run(&["D5.Root"], true);
    assert_eq!(single["graph"], json!({"D5.Root":["Leaf"],"Leaf":[]}));
    assert_eq!(single["external"]["D5.Root"], json!(["Init"]));
    assert_eq!(single["modules"]["Bound"]["package"], "regInspector");
    assert_eq!(single["release_roots"], json!(["D5.Root", "Reg.Two"]));
    assert!(
        Command::new("git")
            .args(["add", "--", "src/Leaf.lean"])
            .current_dir(&d.0)
            .status()
            .unwrap()
            .success()
    );
    fs::remove_file(d.0.join("src/Leaf.lean")).unwrap();
    run(&["D5.Root"], false);
    d.file("src/Leaf.lean", "");
    let source = "tools/lean-inspector/Bound.lean";
    let mut archive = tar::Builder::new(flate2::write::GzEncoder::new(
        Vec::new(),
        flate2::Compression::fast(),
    ));
    archive
        .append_path_with_name(d.0.join(source), source)
        .unwrap();
    let bytes = archive.into_inner().unwrap().finish().unwrap();
    let sha = format!("{:x}", Sha256::digest(&bytes));
    fs::create_dir_all(d.0.join("build/tools-releases")).unwrap();
    fs::create_dir(d.0.join("Meta")).unwrap();
    let pin = d.file("Meta/tools-release.json", json!({"sha256":sha}).to_string());
    let tarball = format!("build/tools-releases/{sha}.tar.gz");
    d.file(&tarball, bytes);
    assert_eq!(run(&["D5.Root"], true), single);
    d.file(source, "import Init");
    run(&["D5.Root"], false);
    d.file(source, "");
    d.file(&tarball, "damaged");
    run(&["D5.Root"], false);
    fs::remove_file(pin).unwrap();
    run(&["Missing"], false);
    let ambiguous = d.file("src/Bound.lean", "");
    run(&[], false);
    fs::remove_file(ambiguous).unwrap();
    let error = d.file("D5/Error.lean", "");
    run(&[], false);
    fs::remove_file(error).unwrap();
    for i in 0..511 {
        d.file(&format!("D5/M{i}.lean"), "");
    }
    let batches = d.file("batches", "");
    assert_eq!(run(&[], true)["graph"].as_object().unwrap().len(), 514);
    assert_eq!(fs::read_to_string(batches).unwrap(), "512\n1\n1\n");
    d.file(
        "lean",
        "#!/bin/sh\ncat >/dev/null\necho '{\"imports\":[]}'\n",
    );
    run(&[], false);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn standalone_reg_graph_and_keys() {
    use std::os::unix::fs::PermissionsExt;
    let d = Fixture::new("standalone-reg");
    assert!(
        Command::new("git")
            .args(["init", "-q"])
            .current_dir(&d.0)
            .status()
            .unwrap()
            .success()
    );
    for folder in [
        ".config/mise/conf.d",
        "Reg",
        "tools/lean-inspector-reg",
        "tools/lean-inspector-interface",
        "bound/src",
        "bound/config",
    ] {
        fs::create_dir_all(d.0.join(folder)).unwrap();
    }
    d.file(".config/mise/conf.d/reg-interface.toml", "");
    d.file("lakefile.toml", "name='trureturing'");
    d.file(
        "Reg/lakefile.toml",
        "name='reg'\nbuildDir='../.lake/build/reg'",
    );
    d.file(
        "tools/lean-inspector-reg/lakefile.toml",
        "name='regInspector'\nbuildDir='../../.lake/build/regInspector'",
    );
    d.file("lean-toolchain", "leanprover/lean4:v4.35.0");
    d.file(
        "lake-manifest.json",
        json!({"packages":[{"name":"mathlib","rev":"a".repeat(40)}]}).to_string(),
    );
    d.file("tools/lean-inspector-interface/Contract.lean", "-- legacy");
    d.file("bound/src/Contract.lean", "-- selected");
    d.file("bound/config/lakefile.lean", "-- package");
    let binding = json!({"revision":"a".repeat(40),"source_dir":"bound/src","config_dir":"bound/config",
        "build":"lean-inspector/reg-interface","sources":["bound/src/Contract.lean"]});
    d.file("binding", binding.to_string());
    let executable = |name: &str, text: &str| {
        let file = d.file(name, text);
        fs::set_permissions(&file, fs::Permissions::from_mode(0o755)).unwrap();
        file
    };
    executable(
        "lean",
        r#"#!/bin/sh
set -eu
read -r source
[ "$source" = 'bound/src/Contract.lean' ]
printf '%s' '{"imports":[{"errors":[],"result":{"imports":[]}}]}'
"#,
    );
    let reader = executable(
        "inventory",
        r#"#!/bin/sh
set -eu
[ "$1" = "$(pwd -P)" ]
echo inventory >> visits
cat binding
"#,
    );
    executable(
        "mise",
        r#"#!/bin/sh
set -eu
[ "$MISE_OVERRIDE_CONFIG_FILENAMES" = reg-interface.toml ]
[ "$MISE_CEILING_PATHS" = "$(pwd -P)/.config/mise" ]
[ "$*" = "-C $(pwd -P)/.config/mise/conf.d which trureturing-interface-inventory --tool http:trureturing-interface-inventory" ]
echo mise >> visits
printf '%s/inventory\n' "$(pwd -P)"
"#,
    );
    let run = |operation: &str, explicit: bool, ok: bool| {
        let visits = d.file("visits", "");
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
        cmd.env_clear()
            .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
            .env("HOME", &d.0)
            .current_dir(&d.0)
            .args([operation, "Contract"]);
        if explicit {
            cmd.env("TRURETURING_INTERFACE_INVENTORY", &reader);
        }
        let result = cmd.output().unwrap();
        assert_eq!(
            result.status.success(),
            ok,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if !ok {
            assert!(result.stdout.is_empty());
            return Value::Null;
        }
        assert_eq!(
            fs::read_to_string(visits).unwrap(),
            if explicit {
                "inventory\n"
            } else {
                "mise\ninventory\n"
            }
        );
        let data: Value = serde_json::from_slice(&result.stdout).unwrap();
        assert_eq!(
            data["modules"]["Contract"]["source"],
            "bound/src/Contract.lean"
        );
        assert_eq!(
            data["modules"]["Contract"]["package"],
            "leanInspectorInterface"
        );
        assert_eq!(data["modules"]["Contract"]["build"], binding["build"]);
        data
    };
    run("compiler-source-graph", false, true);
    let first = run("compiler-source-keys", true, true);
    d.file("bound/config/lakefile.lean", "-- changed");
    assert_ne!(
        first["targets"],
        run("compiler-source-keys", false, true)["targets"]
    );
    for sources in [
        json!([]),
        json!(["bound/src/Contract.lean", "bound/src/Contract.lean"]),
        json!(["tools/lean-inspector-interface/Contract.lean"]),
        json!(["bound/src/../src/Contract.lean"]),
        json!(["bound/src/Missing.lean"]),
    ] {
        let mut bad = binding.clone();
        bad["sources"] = sources;
        d.file("binding", bad.to_string());
        run("compiler-source-graph", true, false);
    }
    d.file("binding", binding.to_string());
    executable("inventory", "#!/bin/sh\ncat binding\nexit 1\n");
    run("compiler-source-keys", true, false);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compiler_source_keys() {
    check_source_keys(false);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn legacy_checkpoint_keys() {
    check_source_keys(true);
}

#[cfg(not(verus_keep_ghost))]
fn source_key_fixture(d: &Fixture) {
    use std::os::unix::fs::PermissionsExt;
    assert!(
        Command::new("git")
            .args(["init", "-q"])
            .current_dir(&d.0)
            .status()
            .unwrap()
            .success()
    );
    for (dir, name) in [
        ("Reg", "reg"),
        ("tools/lean-inspector-interface", "leanInspectorInterface"),
        ("tools/lean-inspector-reg", "regInspector"),
    ] {
        fs::create_dir_all(d.0.join(dir)).unwrap();
        d.file(
            &format!("{dir}/lakefile.toml"),
            format!(
                "name='{name}'\nbuildDir='{}{}.lake/build/{name}'",
                "../",
                if dir == "Reg" { "" } else { "../" }
            ),
        );
    }
    for folder in ["D5", "src", "Meta"] {
        fs::create_dir(d.0.join(folder)).unwrap();
    }
    d.file("lakefile.toml", "name='trureturing'");
    d.file("lean-toolchain", "leanprover/lean4:v4.35.0");
    let mathlib = json!({"name":"mathlib","rev":"a".repeat(40)});
    d.file(
        "lake-manifest.json",
        json!({"packages":[mathlib]}).to_string(),
    );
    d.file("D5/Root.lean", "import Leaf");
    d.file("D5/Other.lean", "");
    d.file("src/Leaf.lean", "");
    let parser = d.file(
        "lean",
        r#"#!/bin/sh
set -eu
printf '{"imports":['
sep=''
while IFS= read -r file; do
  printf '%s' "$sep"
  sep=,
  case "$file" in
    D5/Root.lean) dep=Leaf ;;
    src/Leaf.lean)
      if [ -e cycle ]; then dep=D5.Root
      elif [ -e tools/lean-inspector-interface/LeanInformationAuditInterface/Contract/Catalog.lean ]; then
        dep=LeanInformationAuditInterface.Contract.Catalog
      else dep=Mathlib.Data
      fi ;;
    *) dep=Init ;;
  esac
  printf '{"errors":[],"result":{"imports":[{"module":"%s"}]}}' "$dep"
done
printf ']}'
"#,
    );
    fs::set_permissions(parser, fs::Permissions::from_mode(0o755)).unwrap();
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn select_published_compiler() {
    use std::os::unix::fs::PermissionsExt;
    let d = Fixture::new("published-selection");
    source_key_fixture(&d);
    let source = "b".repeat(40);
    let version = format!("lean-modules-{source}");
    let gh = d.file(
        "gh",
        r#"#!/bin/sh
set -eu
case "$3" in
  */git/ref/tags/"$TAG") cat ref ;;
  */git/ref/heads/lean-modules-published) echo '(HTTP 404)' >&2; exit 1 ;;
  */releases/tags/"$TAG") cat catalog ;;
  */releases/assets/12) cat data ;;
  */releases/assets/13) cat plan ;;
  *) exit 66 ;;
esac
"#,
    );
    fs::set_permissions(gh, fs::Permissions::from_mode(0o755)).unwrap();
    d.file(
        "ref",
        json!({"ref":format!("refs/tags/{version}"),"object":{"type":"commit","sha":source}})
            .to_string(),
    );
    d.file("roots", "D5.Root\nD5.Root\n");
    let run = |args: &[&str]| {
        Command::new(
            std::env::var_os("STAGED_PUBLICATION_BINARY")
                .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into()),
        )
        .env_clear()
        .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
        .env("HOME", &d.0)
        .env("TAG", &version)
        .current_dir(&d.0)
        .args(args)
        .output()
        .unwrap()
    };
    let keys = run(&["compiler-source-keys"]);
    assert!(
        keys.status.success(),
        "{}",
        String::from_utf8_lossy(&keys.stderr)
    );
    let current: Value = serde_json::from_slice(&keys.stdout).unwrap();
    let asset = |id: u32, name: &str, data: &Value| {
        let bytes = data.to_string();
        d.file(if id == 12 { "data" } else { "plan" }, &bytes);
        json!({"id":id,"name":name,"state":"uploaded","size":bytes.len(),
            "digest":format!("sha256:{:x}",Sha256::digest(bytes.as_bytes()))})
    };
    for case in [
        "pure",
        "combined",
        "opt-in",
        "wrong-source",
        "other-mathlib",
        "malformed",
        "missing-target",
        "old",
        "verified",
        "mismatch",
        "missing",
        "damaged",
        "unpublished",
        "duplicate",
        "absent",
        "wrong-owner",
        "bad-size",
        "conflict",
    ] {
        let mut index = json!({"schema":"lean-module-shards-v1","version":version,"source":source,
            "mathlib":"a".repeat(40),"kind":"compiler","targets":current["targets"],
            "shards":{"one":{"version":version,"asset":"one.tar.gz","sha256":"c".repeat(64),"bytes":32,
                "members":["D5.Other","D5.Root","Leaf"]}}});
        for row in index["targets"].as_object_mut().unwrap().values_mut() {
            row["shard"] = json!("one");
        }
        index["targets"]["D5.Root"]["key"] = json!("d".repeat(64));
        match case {
            "combined" => {
                index.as_object_mut().unwrap().remove("kind");
                index["targets"]["D5.Root"]["compiler_input"] =
                    current["targets"]["D5.Root"]["key"].clone();
                index["targets"]["Leaf"]["compiler_input"] = json!("e".repeat(64));
            }
            "duplicate" => index["shards"]["one"]["members"] = json!(["Leaf", "Leaf"]),
            "malformed" => index["shards"]["one"]["members"] = json!(["D5.Root", "Leaf", null]),
            "missing-target" => {
                index["targets"].as_object_mut().unwrap().remove("D5.Root");
                index["shards"]["one"]["members"] = json!(["D5.Other", "Leaf"]);
            }
            "other-mathlib" => index["mathlib"] = json!("e".repeat(40)),
            "absent" => index["shards"]["one"]["members"] = json!(["D5.Root"]),
            "wrong-owner" => index["shards"]["one"]["version"] = json!("actions-cache"),
            "bad-size" => index["shards"]["one"]["bytes"] = json!(0),
            "conflict" => index["shards"]["two"] = index["shards"]["one"].clone(),
            "verified" => index["compiler_imports_verified"] = json!(1),
            _ => {}
        }
        let mut plan = json!({"schema":index["schema"],"version":version,"source":source,"kind":"compiler",
            "mathlib":index["mathlib"],"compiler_dag":{"environment":current["environment"]}});
        if case == "mismatch" {
            plan["compiler_dag"]["environment"][2] = json!("other");
        }
        if case == "wrong-source" {
            plan["source"] = json!("e".repeat(40));
        }
        let mut data = asset(12, "index.json", &index);
        if case != "unpublished" {
            data["label"] = json!("verified-compiler-index");
        }
        let mut assets = vec![data];
        if case != "missing" {
            let mut saved = asset(
                13,
                if matches!(case, "old" | "verified") {
                    "compiler-plan-v1.json"
                } else {
                    "compiler-plan-v2.json"
                },
                &plan,
            );
            if case == "damaged" {
                saved["digest"] = json!("wrong");
            }
            assets.push(saved);
        }
        d.file(
            "catalog",
            json!({"tag_name":version,"draft":false,"prerelease":false,"assets":assets})
                .to_string(),
        );
        let mut args = vec!["select-published-compiler", &version, "roots"];
        if !matches!(case, "pure" | "combined") {
            args.push("--lake-seed");
        }
        let out = run(&args);
        let error = String::from_utf8_lossy(&out.stderr);
        if matches!(
            case,
            "duplicate"
                | "absent"
                | "wrong-owner"
                | "bad-size"
                | "conflict"
                | "unpublished"
                | "malformed"
        ) {
            assert_eq!(
                out.status.code(),
                Some(if case == "unpublished" { 2 } else { 1 }),
                "{case} {error}"
            );
            assert!(out.stdout.is_empty());
            continue;
        }
        assert!(out.status.success(), "{case} {error}");
        let selection: Value = serde_json::from_slice(&out.stdout).unwrap();
        let exact = if case == "combined" {
            "D5.Root"
        } else {
            "Leaf"
        };
        assert_eq!(selection["exact"], json!([exact]), "{case}");
        let seed = matches!(case, "opt-in" | "old");
        assert_eq!(
            selection["seeds"],
            if seed { json!(["D5.Root"]) } else { json!([]) },
            "{case}"
        );
        assert_eq!(
            selection["selected"],
            if seed {
                json!({"one":["D5.Root","Leaf"]})
            } else {
                json!({"one":[exact]})
            },
            "{case}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn restore_published_compiler() {
    use std::os::unix::fs::{PermissionsExt, symlink};
    for case in [
        "mixed",
        "mixed-wrong-key",
        "mixed-no-inputs",
        "mixed-paired",
        "mixed-missing",
        "paired",
        "registered",
        "hosted",
        "exact",
        "seed",
        "bitcode",
        "corrupt",
        "conflict",
        "unsafe",
        "changed",
        "miss",
        "report",
        "bad-registration",
        "projection",
        "bad-source",
        "bad-report",
    ] {
        let d = Fixture::new("restore-published");
        source_key_fixture(&d);
        fs::create_dir_all(d.0.join("D5/S0/Foo")).unwrap();
        fs::rename(d.0.join("D5/Other.lean"), d.0.join("D5/S0/Foo/Other.lean")).unwrap();
        let mixed = case.starts_with("mixed");
        let registry = matches!(case, "registered" | "hosted");
        let paired = mixed
            || registry
            || matches!(case, "paired" | "projection" | "bad-source" | "bad-report");
        if matches!(case, "report" | "bad-registration") || paired {
            let empty = json!({"include":[],"exclude":[]});
            let manifest = "lean-report-inputs.json";
            d.file(manifest,json!({
                "schema_version":1,"config_inputs":empty,"inspector_sources":empty,
                "report_modules":{"include":[{"pattern":"D5/**/*.lean","optional":false}],"exclude":[]},
                "producer_scopes":{"scribe-content":empty,"lean-report":{"include":[
                {"pattern":manifest,"optional":false},{"pattern":"tools/scripts/report/lean-report-selection.py","optional":false}],"exclude":[]}}}).to_string());
            d.file("D5/Root.lean","/- GID: D5/Root\n   generality: G\n   mirror-B: b\n   mirror-E: e\n   anchors: []\n   utility: kind=checker; basis=consumer=D5/S0/Foo/Other.u\n   digest: bound -/\nimport Leaf\n");
            if case == "bad-registration" {
                d.file(manifest, "{}");
            }
        }
        let gh = d.file(
            "gh",
            r#"#!/bin/sh
set -eu
case "$3" in
  */git/ref/tags/"$TAG") cat ref ;;
  */releases/tags/"$TAG") cat catalog ;;
  */releases/assets/12) cat data ;;
  */releases/assets/13) cat plan ;;
  */releases/assets/14)
    if [ "$CASE" = changed ]; then echo changed >> src/Leaf.lean; fi
    cat archive ;;
  */git/ref/tags/"$TAG"-report) cat report-ref ;;
  */releases/tags/"$TAG"-report)
    case "$CASE" in
      mixed-paired) cat report-catalog ;;
      mixed*) echo 'gh: Not Found (HTTP 404)' >&2; exit 1 ;;
      *) cat report-catalog ;;
    esac ;;
  */releases/assets/15) cat report-index ;;
  */releases/assets/16) cat report-data ;;
  *) exit 66 ;;
esac
"#,
        );
        fs::set_permissions(gh, fs::Permissions::from_mode(0o755)).unwrap();
        let source = "b".repeat(40);
        let version = format!("lean-modules-{source}");
        let run = |args: &[&str]| {
            let mut command = Command::new(
                std::env::var_os("STAGED_PUBLICATION_BINARY").unwrap_or_else(|| {
                    env!("CARGO_BIN_EXE_trureturing-compiler-publication").into()
                }),
            );
            command
                .current_dir(&d.0)
                .env_clear()
                .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
                .env("HOME", &d.0)
                .env("CASE", case)
                .env("TAG", &version);
            if case == "hosted" && args[0] == "restore-published-compiler" {
                command
                    .env(
                        "TRURETURING_CACHE_RUNTIME_HOST",
                        d.0.canonicalize().unwrap(),
                    )
                    .env(
                        "TRURETURING_CACHE_RUNTIME_FILES",
                        fs::read_to_string(d.0.join("runtime-files.txt")).unwrap(),
                    );
            }
            command.args(args).output().unwrap()
        };
        let keys = run(&["compiler-source-keys"]);
        assert!(keys.status.success(), "{keys:?}");
        let current: Value = serde_json::from_slice(&keys.stdout).unwrap();
        let mut manifest = json!({});
        for name in ["Leaf", "D5.Root", "D5.S0.Foo.Other"] {
            let stem = name.replace('.', "/");
            let mut paths = vec![format!("lib/lean/{stem}.trace")];
            let mut files = vec![
                format!("lib/lean/{stem}.olean"),
                format!("lib/lean/{stem}.ilean"),
                format!("ir/{stem}.c"),
            ];
            if name == "D5.Root" && case == "bitcode" {
                files.push(format!("ir/{stem}.bc"));
            }
            for file in files {
                paths.push(format!("{file}.hash"));
                paths.push(file);
            }
            manifest[name] = json!({"build":".","paths":paths});
            if mixed && name == "D5.S0.Foo.Other" && case != "mixed-missing" {
                manifest[name]["report"] = json!(true);
                for ext in ["zip", "zip.hash", "zip.trace"] {
                    manifest[name]["paths"]
                        .as_array_mut()
                        .unwrap()
                        .push(json!(format!("lean-inspector/modules/{name}.{ext}")));
                }
            }
        }
        let bytes =
            compiler_test_archive(&manifest, br#"{"outputs":{"o":["a"],"i":"i","c":"c"}}"#, "");
        let sha = format!("{:x}", Sha256::digest(&bytes));
        let mut targets = current["targets"].clone();
        for row in targets.as_object_mut().unwrap().values_mut() {
            row["shard"] = json!("one");
        }
        targets["D5.Root"]["key"] = json!("d".repeat(64));
        if case == "miss" {
            targets["Leaf"]["key"] = json!("e".repeat(64));
        }
        let mut index = json!({"schema":"lean-module-shards-v1","kind":"compiler","version":version,
            "source":source,"mathlib":"a".repeat(40),"targets":targets,"shards":{"one":{
            "version":version,"key":"one","asset":"one.tar.gz","sha256":sha,"bytes":bytes.len(),
            "artifact_kind":"compiler","members":["D5.S0.Foo.Other","D5.Root","Leaf"]}}});
        if paired {
            let other = "D5.S0.Foo.Other";
            d.file("scope",json!({"targets":current["targets"],"requested":["D5.Root"],"scope_roots":["D5.Root"],"restore_only":true}).to_string());
            let observed = run(&["checkout-report-targets", "scope"]);
            assert!(observed.status.success(), "{observed:?}");
            let projected: Value = serde_json::from_slice(&observed.stdout).unwrap();
            let mut target = projected["targets"][other].clone();
            target["shard"] = json!("one");
            if mixed {
                index.as_object_mut().unwrap().remove("kind");
                index["shards"]["one"]
                    .as_object_mut()
                    .unwrap()
                    .remove("artifact_kind");
                index["targets"][other] = target.clone();
                if case == "mixed-wrong-key" {
                    index["targets"][other]["key"] = json!("f".repeat(64));
                }
                if case == "mixed-no-inputs" {
                    index["targets"][other]
                        .as_object_mut()
                        .unwrap()
                        .remove("report_inputs");
                }
            }
            if case == "projection" {
                target["key"] = json!("f".repeat(64));
            }
            let fingerprint = format!(
                "{:x}",
                Sha256::digest(
                    json!([
                        ["lean-module-shards-v1", "report"],
                        index["mathlib"],
                        [[other, target["key"]]]
                    ])
                    .to_string()
                    .as_bytes()
                )
            );
            let tag = format!("{version}-report");
            let digest = format!("{:x}", Sha256::digest(b"report"));
            let report=json!({"schema":index["schema"],"source":source,"mathlib":index["mathlib"],"version":tag,"kind":"report",
                "compiler_version":version,"targets":{(other):target},"shards":{"one":{
                    "key":"one-report","asset":"one-report","version":tag,"members":[other],"fingerprint":fingerprint,
                    "artifact_kind":"report","bytes":6,"sha256":digest}}}).to_string();
            d.file("report-index", &report);
            d.file(
                "report-ref",
                json!({"ref":format!("refs/tags/{tag}"),"object":{"type":"commit","sha":source}})
                    .to_string(),
            );
            d.file(
                "report-data",
                if case == "bad-report" {
                    "damage"
                } else {
                    "report"
                },
            );
            d.file("report-catalog",json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":[
                {"id":15,"name":"index.json","label":"verified-report-index","state":"uploaded","size":report.len(),"digest":format!("sha256:{:x}",Sha256::digest(report.as_bytes()))},
                {"id":16,"name":"one-report","state":"uploaded","size":6,"digest":format!("sha256:{digest}")}
            ]}).to_string());
            let runtime=d.file("judge",r#"#!/bin/sh
set -eu
test "$1" = report-archive-checks
while IFS= read -r line; do
  echo "$line" >> .lake/calls
  case "$line" in
    *'"report-shard"'*) echo '{"members":{"D5.S0.Foo.Other":["lean-inspector/modules/D5.S0.Foo.Other.zip"]},"proofs":{}}' ;;
    *'"report-projection-shard"'*) echo '{"members":{},"proofs":{}}' ;;
    *'"report-traces"'*) echo '[{"D5.S0.Foo.Other":"hash"},{},[]]' ;;
    *'"report-source"'*'/lean-inspector/modules/D5.S0.Foo.Other.zip"'*) if [ "$CASE" = bad-source ]; then echo false; else echo true; fi ;;
    *'"report-hash-stream"'*) echo '[]' ;;
    *'"report-install"'*) echo '["D5.S0.Foo.Other"]' ;;
    *'"report-projections"'*) echo true ;;
    *) exit 68 ;;
  esac
done
"#);
            fs::set_permissions(runtime, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let plan = json!({"schema":index["schema"],"kind":"compiler","version":version,"source":source,
            "mathlib":index["mathlib"],"compiler_dag":{"environment":current["environment"]}});
        let mut assets = vec![];
        for (id, name, file, data) in [
            (12, "index.json", "data", index.to_string().into_bytes()),
            (
                13,
                "compiler-plan-v2.json",
                "plan",
                plan.to_string().into_bytes(),
            ),
            (14, "one.tar.gz", "archive", bytes),
        ] {
            assets.push(json!({"id":id,"name":name,"state":"uploaded","size":data.len(),
                "label":if id==12 {"verified-compiler-index"}else{""},"digest":format!("sha256:{:x}",Sha256::digest(&data))}));
            d.file(file, data);
        }
        d.file(
            "catalog",
            json!({"tag_name":version,"draft":false,"prerelease":false,"assets":assets})
                .to_string(),
        );
        d.file(
            "ref",
            json!({"ref":format!("refs/tags/{version}"),"object":{"type":"commit","sha":source}})
                .to_string(),
        );
        d.file("roots", "D5.Root\n");
        d.file(".gitignore", ".lake/\n");
        if registry {
            // The consumer imports the registration API. Its report key also needs the
            // registry implementation, which Git cannot see in the installed workspace.
            fs::create_dir_all(d.0.join("Meta/checkpoint-workspace")).unwrap();
            d.file(
                "Meta/checkpoint-workspace/mise.toml",
                "# registered workspace",
            );
            fs::create_dir_all(
                d.0.join("tools/lean-inspector-interface/LeanInformationAuditInterface/Contract"),
            )
            .unwrap();
            d.file("tools/lean-inspector-interface/LeanInformationAuditInterface/Contract/Catalog.lean", "");
            d.file(".gitignore", ".lake/\n/tools/lean-inspector/\n");
            fs::create_dir_all(d.0.join("tools/lean-inspector/LeanInformationAudit")).unwrap();
            d.file("tools/lean-inspector/lakefile.lean", "");
            let registry = "tools/lean-inspector/LeanInformationAudit/TemplateEnrollment.lean";
            d.file(registry, "");
            d.file("runtime-files.txt", registry);
            d.file("workspace-runtime", "");
            let mise = d.file(
                "mise",
                r#"#!/bin/sh
case "$*" in
  *report-archive-checks) exec ./judge report-archive-checks ;;
  *register-workspace)
    test "$CASE" = registered || exit 1
    if test -f .lake/pending-inputs; then
      mv .lake/pending-inputs lean-report-inputs.json
    fi ;;
  *which*) echo "$PWD/workspace-runtime" ;;
  *) exit 77 ;;
esac
"#,
            );
            fs::set_permissions(mise, fs::Permissions::from_mode(0o755)).unwrap();
            if case == "registered" {
                d.file(
                    ".gitignore",
                    ".lake/\n/tools/lean-inspector/\n/lean-report-inputs.json\n/.config/\n",
                );
                let lake = d.file(
                    "lake",
                    "#!/bin/sh\ntest \"$*\" = '-d Reg env true' || exit 2\nexit 1\n",
                );
                fs::set_permissions(lake, fs::Permissions::from_mode(0o755)).unwrap();
            }
        }
        if case == "corrupt" {
            d.file("archive", b"broken");
        }
        for args in [
            vec!["add", "."],
            vec![
                "-c",
                "user.name=Test",
                "-c",
                "user.email=test@example.org",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "-qm",
                "fixture",
            ],
        ] {
            assert!(
                Command::new("git")
                    .current_dir(&d.0)
                    .args(args)
                    .status()
                    .unwrap()
                    .success()
            );
        }
        let lake = d.0.join(".lake");
        let lib = lake.join("build/lib/lean");
        if case == "unsafe" {
            symlink(&d.0, &lake).unwrap();
        } else {
            fs::create_dir_all(&lib).unwrap();
        }
        if case == "conflict" {
            fs::write(lib.join("Leaf.olean"), "keep").unwrap();
        }
        if case == "registered" {
            let fetch = |extra: &[&str], success: bool| {
                let out = run(&[&["fetch-local-compiler", &version][..], extra].concat());
                assert_eq!(out.status.success(), success, "{out:?}");
                let line = std::str::from_utf8(&out.stdout).unwrap().trim();
                serde_json::from_str::<Value>(line.strip_prefix("LEAN_CACHE_FETCH ").unwrap())
                    .unwrap()
            };
            fs::rename(
                d.0.join("lean-report-inputs.json"),
                lake.join("pending-inputs"),
            )
            .unwrap();
            let scoped = fetch(&["keep", "D5.Root"], true);
            assert_eq!(scoped["status"], "scoped");
            assert_eq!(scoped["reports_restored"], 1);
            assert_eq!(scoped["compiler_restored"], 2);
            assert!(lib.join("Leaf.olean").is_file());
            assert_eq!(fetch(&["keep"], true)["status"], "skipped");
            fs::write(lib.join("private.olean"), "keep").unwrap();
            fs::create_dir_all(d.0.join(".config/mise/conf.d")).unwrap();
            let pin = d.file(
                ".config/mise/conf.d/reg-interface.toml",
                "# pinned Reg interface",
            );
            let failure = fetch(&["refresh"], false);
            assert_eq!(
                failure["reason"],
                "failed to prepare the pinned Reg interface"
            );
            assert_eq!(fs::read(lib.join("private.olean")).unwrap(), b"keep");
            fs::remove_file(pin).unwrap();
            let archive = fs::read(d.0.join("archive")).unwrap();
            d.file("archive", b"broken");
            assert_eq!(fetch(&["refresh"], false)["status"], "miss");
            assert_eq!(fs::read(lib.join("private.olean")).unwrap(), b"keep");
            d.file("archive", archive);
            assert_eq!(fetch(&["refresh"], true)["status"], "unpacked");
            assert!(!lib.join("private.olean").exists());
            assert!(lib.join("Leaf.olean").is_file());
            fs::remove_dir_all(lake.join("build")).unwrap();
            fs::remove_file(lake.join("calls")).unwrap();
        }
        let mut args = vec!["restore-published-compiler", &version, "roots"];
        if paired {
            args.extend(["--reports", "./judge"]);
        }
        if matches!(case, "seed" | "bitcode") {
            args.push("--lake-seed");
        }
        let out = run(&args);
        let ok = !matches!(case, "changed" | "corrupt" | "unsafe");
        assert_eq!(
            out.status.success(),
            ok,
            "{case} {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            lib.join("D5/S0/Foo/Other.olean").exists(),
            case == "report" || paired,
            "{case} {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(lib.join("D5/Root.olean").exists(), case == "seed");
        if !ok {
            assert!(out.stdout.is_empty() && !lib.join("Leaf.olean").exists());
            continue;
        }
        let result: Value = serde_json::from_slice(&out.stdout).unwrap();
        let hit = !matches!(case, "conflict" | "miss");
        if paired {
            let calls = fs::read_to_string(lake.join("calls")).unwrap_or_default();
            assert_eq!(
                calls.matches("report-install").count(),
                usize::from(registry || matches!(case, "paired" | "mixed" | "mixed-paired")),
                "{case} {result} {calls}"
            );
            if mixed {
                assert_eq!(calls.contains("report-shard"), case == "mixed-paired");
                assert_eq!(
                    calls.contains("report-source"),
                    matches!(case, "mixed" | "mixed-paired")
                );
            }
            assert_eq!(
                calls.contains("report-projections"),
                case == "projection",
                "{case} {result} {calls}"
            );
            assert_eq!(
                result["report_error"].is_string(),
                case.starts_with("bad-") || case == "mixed-missing",
                "{case} {result}"
            );
            if registry || matches!(case, "paired" | "mixed" | "mixed-paired") {
                assert_eq!(result["reports"], json!(["D5.S0.Foo.Other"]));
            }
            if case == "bad-report" {
                assert!(calls.is_empty());
            }
        }
        assert_eq!(
            result["restored"],
            if case == "report" || paired {
                json!(["D5.S0.Foo.Other", "Leaf"])
            } else if hit {
                json!(["Leaf"])
            } else {
                json!([])
            },
            "{case}"
        );
        assert_eq!(
            result["seeded"],
            if case == "seed" {
                json!(["D5.Root"])
            } else {
                json!([])
            },
            "{case}"
        );
        assert_eq!(lib.join("Leaf.trace").exists(), hit);
        if case == "conflict" {
            assert_eq!(fs::read(lib.join("Leaf.olean")).unwrap(), b"keep");
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn check_source_keys(legacy: bool) {
    let d = Fixture::new(if legacy {
        "legacy-keys"
    } else {
        "compiler-keys"
    });
    source_key_fixture(&d);
    let mathlib = json!({"name":"mathlib","rev":"a".repeat(40)});
    let run = |key: &str, value: &str, ok: bool| {
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
            .env("HOME", &d.0)
            .env(key, value)
            .current_dir(&d.0)
            .arg(if legacy {
                "legacy-checkpoint-keys"
            } else {
                "compiler-source-keys"
            })
            .output()
            .unwrap();
        assert_eq!(
            out.status.success(),
            ok,
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        if ok {
            serde_json::from_slice::<Value>(&out.stdout).unwrap()["targets"].clone()
        } else {
            assert!(out.stdout.is_empty());
            Value::Null
        }
    };
    let manifest = "lean-report-inputs.json";
    if legacy {
        fs::create_dir_all(d.0.join("tools/lean-inspector")).unwrap();
        d.file("tools/lean-inspector/lakefile.lean", "-- inspector");
        run("ELAN_TOOLCHAIN", "", false);
        let empty = json!({"include":[],"exclude":[]});
        let mut config = json!({
            "schema_version":1,"config_inputs":{"include":[{"pattern":"lean-toolchain","optional":false}],"exclude":[]},
            "inspector_sources":empty,"report_modules":empty,
            "producer_scopes":{"scribe-content":empty,"lean-report":{"include":[
                {"pattern":manifest,"optional":false},{"pattern":"tools/scripts/report/lean-report-selection.py","optional":false}],"exclude":[]}}
        });
        d.file(manifest, config.to_string());
        run("ELAN_TOOLCHAIN", "", false);
        config["report_execution"] = json!({"tools":["lean","lake"],"platform":["system","machine"],
            "environment":["LEAN_OPTS","LEAN_PATH","LEAN_SRC_PATH","ELAN_TOOLCHAIN","LEAN_SYSROOT"],"toolchain":"lean-toolchain"});
        d.file(manifest, config.to_string());
        run("ELAN_TOOLCHAIN", "", false);
        fs::create_dir_all(d.0.join("tools/scripts/report")).unwrap();
        d.file("tools/scripts/report/lean-report-selection.py", "");
    }
    let ordinary = || run("ELAN_TOOLCHAIN", "", true);
    let original = ordinary();
    assert_eq!(original["D5.Root"]["deps"], json!(["Leaf"]));
    assert_eq!(original["Leaf"]["key"].as_str().unwrap().len(), 64);
    d.file("src/Leaf.lean", "-- changed");
    let changed = ordinary();
    for n in ["D5.Root", "Leaf"] {
        assert_ne!(original[n], changed[n]);
    }
    assert_eq!(original["D5.Other"], changed["D5.Other"]);
    d.file("src/Leaf.lean", "");
    let alternate = run("ELAN_TOOLCHAIN", "fixture", true);
    for n in ["D5.Root", "Leaf", "D5.Other"] {
        assert_ne!(original[n], alternate[n]);
    }
    run("LEAN_OPTS", "-Dfoo=true", false);
    if legacy {
        let lock = d.file("Reg/lake-manifest.json", r#"{"packages":[]}"#);
        let locked = ordinary();
        for n in ["D5.Root", "Leaf", "D5.Other"] {
            assert_ne!(original[n], locked[n]);
        }
        fs::remove_file(lock).unwrap();
        d.file(
            "lakefile.toml",
            "name='trureturing'\n[[require]]\nname='local'",
        );
        assert_ne!(original["Leaf"], ordinary()["Leaf"]);
        d.file(
            "lakefile.toml",
            "name='trureturing'\n[[lean_lib]]\nname='D5'\nmoreLeanArgs=['-j2']",
        );
        let scoped = ordinary();
        assert_eq!(original["Leaf"], scoped["Leaf"]);
        assert_ne!(original["D5.Root"], scoped["D5.Root"]);
        d.file("cycle", "");
        run("ELAN_TOOLCHAIN", "", false);
        return;
    }
    let omega = json!({"name":"omegamath","type":"git","url":"https://github.com/the-omega-institute/omegamath.git","rev":"b".repeat(40)});
    d.file(
        "lake-manifest.json",
        json!({"packages":[omega,mathlib]}).to_string(),
    );
    fs::create_dir(d.0.join("src/D5Checks")).unwrap();
    d.file("src/D5Checks/host_lake.py", "");
    for (pin, matches) in [("b", true), ("c", false)] {
        d.file(
            "Meta/omegamath-release.json",
            json!({"repository":"the-omega-institute/omegamath","source":pin.repeat(40)})
                .to_string(),
        );
        let observed = ordinary();
        assert_eq!(observed["Leaf"] == original["Leaf"], matches);
        assert_eq!(observed["D5.Root"] == original["D5.Root"], matches);
        assert_eq!(observed["D5.Other"], original["D5.Other"]);
    }
    d.file(
        "lake-manifest.json",
        json!({"packages":[mathlib,{"name":"sample","type":"git","rev":"example"}]}).to_string(),
    );
    let resolved = ordinary();
    assert_ne!(original["Leaf"], resolved["Leaf"]);
    assert_eq!(original["D5.Other"], resolved["D5.Other"]);
    d.file(
        "lakefile.toml",
        "name='trureturing'\n[[lean_lib]]\nname='D5'\nmoreLeanArgs=['-j2']",
    );
    let configured = ordinary();
    assert_ne!(resolved["D5.Other"], configured["D5.Other"]);
    assert_eq!(resolved["Leaf"], configured["Leaf"]);
    let cycle = d.file("cycle", "");
    run("ELAN_TOOLCHAIN", "", false);
    fs::remove_file(cycle).unwrap();
    d.file(
        "lake-manifest.json",
        json!({"packages":[mathlib,mathlib]}).to_string(),
    );
    run("ELAN_TOOLCHAIN", "", false);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn checkout_report_targets() {
    let d = Fixture::new("checkout-report-targets");
    let run = |request: &Value, ok: bool| {
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .arg("checkout-report-targets")
            .arg(d.file("request", request.to_string()))
            .current_dir(&d.0)
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{out:?}");
        if !ok {
            assert!(out.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice(&out.stdout).unwrap()
    };
    let root = "D5.S0.Foo.Root";
    let other = "D5.S0.Foo.Other";
    let targets = json!({(root):{"key":"first","deps":[]},(other):{"key":"second","deps":[]}});
    let mut req = json!({"targets":targets});
    assert_eq!(run(&req, true)["targets"], targets);
    assert!(
        Command::new("git")
            .current_dir(&d.0)
            .args(["init", "-q"])
            .status()
            .unwrap()
            .success()
    );
    let manifest = "lean-report-inputs.json";
    let empty = json!({"include":[],"exclude":[]});
    d.file(manifest,json!({
        "schema_version":1,"config_inputs":empty,"inspector_sources":empty,
        "report_modules":{"include":[{"pattern":"D5/**/*.lean","optional":false}],"exclude":[]},
        "producer_scopes":{"scribe-content":empty,"lean-report":{"include":[
        {"pattern":manifest,"optional":false},{"pattern":"tools/scripts/report/lean-report-selection.py","optional":false}],"exclude":[]}}}).to_string());
    fs::create_dir_all(d.0.join("D5/S0/Foo")).unwrap();
    let path = "D5/S0/Foo/Root.lean";
    let header = "/- GID: D5/S0/Foo/Root\n   generality: G\n   mirror-B: b\n   mirror-E: e\n   anchors: []\n   utility: kind=checker; basis=";
    d.file(
        path,
        format!("{header}consumer=D5/S0/Foo/Other.u\n   digest: bound -/\n"),
    );
    d.file("D5/S0/Foo/Other.lean", "");
    let all = run(&req, true);
    assert_eq!(all["targets"][root]["compiler_input"], "first");
    assert_eq!(all["targets"][other]["report_inputs"], json!([other]));
    assert!(all["targets"][root]["key"].is_string());
    req["requested"] = json!([root]);
    let one = run(&req, true);
    assert_eq!(one["targets"][root], all["targets"][root]);
    assert_eq!(one["targets"][other]["key"], Value::Null);
    req["scope_roots"] = json!([]);
    let expanded = run(&req, true);
    assert_eq!(expanded["targets"], all["targets"]);
    assert_eq!(expanded["scope_roots"], json!([other]));
    for field in [
        "utilities",
        "reported",
        "scope_inputs",
        "selected",
        "utility_error",
    ] {
        let mut bad = req.clone();
        bad[field] = json!({});
        run(&bad, false);
    }
    d.file(path,format!("{header}refutes=task:D5-T0001; result=D5/S0/Foo/Root.r; claim=D5/S0/Foo/Absent.c\n   digest: bound -/\n"));
    run(&req, false);
    req["restore_only"] = json!(true);
    let restored = run(&req, true);
    assert_eq!(restored["selected"], json!({}));
    assert_eq!(restored["targets"][root]["compiler_input"], "first");
    assert_eq!(restored["targets"][root]["key"], Value::Null);
    req["requested"] = json!([]);
    req["restore_only"] = json!(false);
    assert_eq!(run(&req, true)["selected"], json!({}));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn capture_report_workspace() {
    let d = Fixture::new("report-workspace");
    let git = |args: &[&str]| {
        assert!(
            Command::new("git")
                .current_dir(&d.0)
                .args(args)
                .status()
                .unwrap()
                .success()
        );
    };
    let run = |args: &[&str], ok: bool| {
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .current_dir(&d.0)
            .arg("report-utility-workspace")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{out:?}");
        if !ok {
            assert!(out.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice(&out.stdout).unwrap()
    };
    let header = |fields: &str| {
        format!(
            "/- GID: D5/S0/Foo/Test\n   generality: G\n   mirror-B: b\n   mirror-E: e\n   anchors: []\n   utility: kind=checker; basis={fields}\n   digest: value -/\n"
        )
    };
    git(&["init", "-q"]);
    fs::create_dir_all(d.0.join("D5/S0/Foo")).unwrap();
    fs::create_dir(d.0.join("Reg")).unwrap();
    let subdir = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
        .current_dir(d.0.join("D5"))
        .arg("report-utility-workspace")
        .output()
        .unwrap();
    assert!(!subdir.status.success() && subdir.stdout.is_empty());
    let root = "D5/S0/Foo/Root.lean";
    let claim = "D5/S0/Foo/Claim.lean";
    d.file(root, "import D5.Wrong");
    d.file(claim, "old bytes");
    d.file(".gitignore", "D5/Ignore.lean\n");
    git(&["add", "D5"]);
    d.file(claim, "new bytes\r\n");
    d.file("D5/Ignore.lean", [255]);
    d.file(root,header("consumer=D5/S0/Foo/Input.x")+"module\n/- /- import D5.Fake -/ -/\npublic meta import all Reg.\u{ab}Proof\u{bb}\nimport Mathlib\ndef z := \"import D5.Missing\"\n");
    d.file(
        "D5/S0/Foo/Input.lean",
        header("consumer=D5/S0/Foo/Absent.x"),
    );
    d.file("Reg/Proof.lean", "import D5.S0.Foo.Child\n");
    d.file(
        "D5/S0/Foo/Child.lean",
        header("refutes=task:D5-T0001; result=D5/S0/Foo/Other.x; claim=D5/S0/Foo/Claim.c")
            + "import D5.S0.Foo.Root\n",
    );
    let all = run(&[], true);
    assert_eq!(
        all["utilities"]["D5/S0/Foo/Child.lean"]["claimSourceSha256"],
        format!("sha256:{:x}", Sha256::digest(b"new bytes\r\n"))
    );
    let args = ["--targets", "D5.S0.Foo.Root D5.S0.Foo.Root"];
    let scoped = run(&args, true);
    assert_eq!(
        scoped["modules"],
        json!([
            "D5.S0.Foo.Child",
            "D5.S0.Foo.Claim",
            "D5.S0.Foo.Input",
            "D5.S0.Foo.Root",
            "Reg.Proof"
        ])
    );
    assert_eq!(scoped["utilities"], all["utilities"]);
    for bad in [
        "",
        "Reg.Missing",
        "D5.S0.Foo.Input",
        "D5.S0.Foo.Child",
        "Mathlib",
        "../",
    ] {
        run(&["--targets", bad], false);
    }
    for invalid in [
        "import Reg.Bad",
        "import Trureturing",
        "import",
        "/- open",
        "import D5.\u{ab}Broken",
    ] {
        d.file(root, invalid);
        run(&args, false);
    }
    d.file(root, "import Reg.Proof");
    fs::remove_file(d.0.join(claim)).unwrap();
    run(&args, false);
    run(&[], false);
    std::os::unix::fs::symlink("Root.lean", d.0.join(claim)).unwrap();
    run(&args, false);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn read_utility_declarations() {
    let d = Fixture::new("utility-declarations");
    let run = |files: &Value, ok: bool| {
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .arg("report-utility-inputs")
            .arg(d.file("request", files.to_string()))
            .output()
            .unwrap();
        assert_eq!(result.status.success(), ok, "{result:?}");
        if !ok {
            assert!(result.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice(&result.stdout).unwrap()
    };
    let path = "D5/S0/Bucket/Proof.lean";
    let claim = "D5/S0/Bucket/Claim.lean";
    let header = |s: &str| {
        format!(
            "/- GID: D5/S0/Bucket/Proof\n   generality: G\n   mirror-B: b\n   mirror-E: e\n   anchors: []\n   utility: {s}\n   digest: bound -/\n"
        )
    };
    let fields = "kind=checker; basis=refutes=task:D5-T0055; premises=D5/S0/Bucket/Claim.x,D5/S0/Bucket/Claim.y; result=D5/S0/Bucket/Proof.r; claim=D5/S0/Bucket/Claim.c";
    let full = header(fields);
    let result = run(
        &json!({(path):full,(claim):"a\r\n","Reg/Ignore.lean":full}),
        true,
    );
    assert_eq!(
        result["scope_inputs"],
        json!({(path):["D5.S0.Bucket.Claim","D5.S0.Bucket.Proof"]})
    );
    assert_eq!(
        result["utilities"][path]["claimSourceSha256"],
        format!("sha256:{:x}", Sha256::digest(b"a\r\n"))
    );
    assert_eq!(result["utilities"][path]["claimSelector"], "c");
    assert_eq!(result["utilities"][path]["resultSelector"], "r");
    run(&json!({(path):full}), false);
    for invalid in [
        "none",
        "kind=checker; basis=terminal=task:D5-T005",
        "kind=checker; basis=consumer=D5/S3/Foo/Foo/Bar.x",
        "kind=checker; basis=refutes=task:D5-T0055; claim=D5/S1/Foo/Bar.c; result=D5/S1/Foo/Bar.r",
        "kind=checker; basis=consumer=D5/S3/Foo/Bar.1x",
        "kind=checker; basis=consumer=D5/S3/Foo/Bar.x; claim=D5/S3/Foo/Bar.z; claim=D5/S3/Foo/Bar.y",
    ] {
        assert_eq!(
            run(&json!({(path):header(invalid)}), true),
            json!({"utilities":{},"scope_inputs":{}})
        );
    }
    let encoded = header(
        "kind=certified-instance; basis=consumer=D5/S4/One/Two/Three/Test.\u{3b1}; instance=D5/X_Assumptions/Test.i",
    );
    assert_eq!(
        run(&json!({(path):encoded}), true)["scope_inputs"][path],
        json!(["D5.S4.One.Two.Three.Test", "D5.X_Assumptions.Test"])
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn select_registered_report_modules() {
    use std::os::unix::fs::symlink;
    let d = Fixture::new("report-files");
    let run = |ok: bool| {
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .current_dir(&d.0)
            .arg("select-report-modules")
            .output()
            .unwrap();
        assert_eq!(result.status.success(), ok, "{result:?}");
        if !ok {
            assert!(result.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice(&result.stdout).unwrap()
    };
    assert_eq!(run(true), Value::Null);
    let manifest = "lean-report-inputs.json";
    let empty = json!({"include":[],"exclude":[]});
    let data = json!({
        "schema_version":1,"config_inputs":empty,"inspector_sources":empty,
        "report_modules":{"include":[{"pattern":"D5/**/*.lean","optional":false},
           {"pattern":"absent.lean","optional":true}],"exclude":["D5/skip/**"]},
        "producer_scopes":{"scribe-content":empty,"lean-report":{"include":[
        {"pattern":manifest,"optional":false},{"pattern":"tools/scripts/report/lean-report-selection.py","optional":false}],"exclude":[]}}});
    d.file(manifest, data.to_string());
    run(false);
    for dir in ["D5/sub", "D5/skip"] {
        fs::create_dir_all(d.0.join(dir)).unwrap();
    }
    d.file("D5/sub/Leaf.lean", "");
    d.file("D5/Top.lean", "");
    d.file("D5/skip/Ignored.lean", "");
    let modules = json!({"D5.Top":"D5/Top.lean","D5.sub.Leaf":"D5/sub/Leaf.lean"});
    assert_eq!(run(true), modules);
    let duplicate = d.file("D5/sub.Leaf.lean", "");
    run(false);
    fs::remove_file(duplicate).unwrap();
    let link = d.0.join("D5/symlink.lean");
    symlink("Top.lean", &link).unwrap();
    run(false);
    fs::remove_file(link).unwrap();
    symlink("D5", d.0.join("alias")).unwrap();
    for pattern in [
        "alias/**/*.lean",
        "/tmp/*.lean",
        "../D5/*.lean",
        "D5/skip/*.lean",
        "D5/?.lean",
    ] {
        let mut bad = data.clone();
        bad["report_modules"]["include"][0]["pattern"] = json!(pattern);
        d.file(manifest, bad.to_string());
        run(false);
    }
    d.file(
        manifest,
        data.to_string().replacen("{", "{\"schema_version\":1,", 1),
    );
    run(false);
    d.file(manifest, data.to_string());
    assert_eq!(run(true), modules);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn report_scope_and_restore_only() {
    let d = Fixture::new("report-scope");
    let run = |v: &Value, ok: bool| {
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .arg("report-target-scope")
            .arg(d.file("input", v.to_string()))
            .output()
            .unwrap();
        assert_eq!(result.status.success(), ok, "{result:?}");
        if !ok {
            assert!(result.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice(&result.stdout).unwrap()
    };
    let input = json!({"targets":{"A":{"deps":["B"],"key":"a"},"B":{"deps":[],"key":"b"},
        "C":{"deps":[],"key":"c"},"D":{"deps":[],"key":"d"},"E":{"deps":[],"key":"e"}},
        "reported":{"A":"A.lean","B":"B.lean","C":"C.lean","E":"E.lean"},
        "requested":["A","absent"],"scope_roots":["A","absent"]});
    let setup = run(&input, true);
    assert_eq!(setup["subset"], json!(["A", "B"]));
    assert_eq!(setup["roots"], json!(["A"]));
    assert!(setup.get("targets").is_none());
    let mut resolved = input.clone();
    resolved["utilities"] = json!({"A.lean":{"claimModule":"D"}});
    resolved["scope_inputs"] = json!({"A.lean":["C"],"B.lean":["E"]});
    let full = run(&resolved, true);
    assert_eq!(full["wanted"], json!(["A", "B", "C"]));
    assert_eq!(full["supporting"], json!(["D"]));
    assert_eq!(full["subset"], setup["subset"]);
    assert_eq!(full["targets"]["A"]["report_inputs"], json!(["A", "D"]));
    assert_eq!(
        full["targets"]["E"],
        json!({"key":null,"deps":[],"compiler_input":"e","report_inputs":[]})
    );
    assert_eq!(full["targets"]["D"], input["targets"]["D"]);
    for requested in [json!([]), Value::Null] {
        let mut req = resolved.clone();
        req["requested"] = requested.clone();
        let result = run(&req, true);
        assert_eq!(
            result["selected"].as_object().unwrap().len(),
            if requested.is_null() { 4 } else { 0 }
        );
        assert!(result["subset"].is_null());
    }
    let mut bad = resolved.clone();
    bad["utilities"]["A.lean"]["claimModule"] = json!("absent");
    run(&bad, false);
    bad["restore_only"] = json!(true);
    let filtered = run(&bad, true);
    assert!(filtered["targets"]["A"]["key"].is_null());
    assert!(filtered["targets"]["B"]["key"].is_string());
    bad["utility_error"] = json!(true);
    let fallback = run(&bad, true);
    assert_eq!(fallback["selected"], json!({}));
    assert_eq!(fallback["wanted"], json!(["A", "B"]));
    bad["restore_only"] = json!(false);
    run(&bad, false);
    let mut absent = input.clone();
    absent["reported"] = Value::Null;
    assert_eq!(run(&absent, true)["targets"], input["targets"]);
    absent["reported"] = json!({"missing":"missing.lean"});
    run(&absent, false);
    for length in [63998, 63999, 64000] {
        let name = "\u{3b1}".repeat(length);
        let req = json!({"targets":{(name.clone()):{"key":"long","deps":[]}},
            "reported":{(name.clone()):"long.lean"},"requested":[name]});
        assert_eq!(run(&req, true)["subset"].is_array(), length < 63999);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn project_report_targets() {
    let d = Fixture::new("report-targets");
    let registry = "LeanInformationAudit.TemplateEnrollment";
    let contract = "LeanInformationAuditInterface.Contract.Registration";
    let input = json!({"targets":{
        "M":{"key":"k","deps":["N"]},"N":{"key":"b","deps":[contract]},
        (contract):{"key":"c","deps":[]},(registry):{"key":"r","deps":[]},
        "A":{"key":"a","deps":[]}},
        "selected":{"A":"A.lean","M":"M.lean"},
        "utilities":{"M.lean":{"claimModule":"A","modulePath":"M.lean"}}});
    let run = |v: &Value, ok: bool| {
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .arg("project-report-targets")
            .arg(d.file("input", v.to_string()))
            .output()
            .unwrap();
        assert_eq!(result.status.success(), ok, "{result:?}");
        if !ok {
            assert!(result.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice(&result.stdout).unwrap()
    };
    let result = run(&input, true);
    assert_eq!(
        result["targets"]["M"]["report_inputs"],
        json!(["A", registry, "M"])
    );
    assert_eq!(result["targets"]["M"]["deps"], json!(["N"]));
    assert_eq!(result["targets"]["M"]["compiler_input"], "k");
    assert_eq!(result["targets"]["A"]["report_inputs"], json!(["A"]));
    assert_eq!(result["targets"].as_object().unwrap().len(), 2);
    assert_eq!(result["empty_projections"]["M"]["deps"], json!(["A", "M"]));
    let expected = json!([
        "report-v1",
        "M",
        "stratalint-raw-lean-report-v4",
        input["utilities"]["M.lean"],
        [["A", "a"], [registry, "r"], ["M", "k"]]
    ]);
    assert_eq!(
        result["targets"]["M"]["key"],
        format!("{:x}", Sha256::digest(expected.to_string()))
    );
    let mut same = input.clone();
    same["utilities"]["M.lean"]["claimModule"] = json!("M");
    assert_eq!(
        run(&same, true)["targets"]["M"]["report_inputs"],
        json!([registry, "M"])
    );
    same["utilities"]["M.lean"]["claimModule"] = json!(registry);
    assert_eq!(run(&same, true)["empty_projections"], json!({}));
    let mut missing = input.clone();
    missing["targets"].as_object_mut().unwrap().remove(registry);
    run(&missing, false);
    for (path, value) in [
        ("/targets/N/deps", json!(["M"])),
        ("/targets/N/deps", json!(["missing"])),
        ("/utilities/M.lean/claimModule", json!("missing")),
        ("/selected", json!({"Unknown":"path"})),
    ] {
        let mut bad = input.clone();
        *bad.pointer_mut(path).unwrap() = value;
        run(&bad, false);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn observe_report_plan() {
    use std::os::unix::fs::PermissionsExt;
    let d = Fixture::new("observe-report-plan");
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .args(args)
            .current_dir(&d.0)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        String::from_utf8(out.stdout).unwrap().trim().to_string()
    };
    git(&["init", "-q"]);
    git(&[
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.org",
        "-c",
        "commit.gpgsign=false",
        "commit",
        "--allow-empty",
        "-qm",
        "test",
    ]);
    let source = git(&["rev-parse", "HEAD"]);
    let gh=d.file("gh",r#"#!/bin/sh
set -eu
[ "$1" = api ]
case "$3" in
    */git/ref/tags/*) printf '{"ref":"refs/tags/%s","object":{"type":"commit","sha":"%s"}}' "${3##*/}" "$SOURCE" ;;
    */releases/tags/*-report) cat report ;;
    */git/matching-refs/tags/*-report-part-)
        [ "$CASE" = recover ] || [ "$CASE" = cold ] || exit 17
        printf '[]' ;;
    */releases/tags/*)
        if [ "$CASE" = absent ]; then echo "(HTTP 404)" >&2; exit 1; fi
        if [ "$CASE" = transport ]; then exit 7; fi
        cat compiler ;;
    */releases/assets/*)
        if [ "$CASE" = corrupt ]; then echo corrupt; else cat "${3##*/}"; fi ;;
    *) exit 9 ;;
esac
"#);
    fs::set_permissions(gh, fs::Permissions::from_mode(0o755)).unwrap();
    let tag = format!("lean-modules-{source}");
    for (kind, id, suffix) in [("report", 2, "-report"), ("compiler", 1, "")] {
        let version = format!("{tag}{suffix}");
        let bytes = json!({"schema":"lean-module-shards-v1","source":source,"version":version,
            "kind":kind,"mathlib":"m","targets":{},"shards":{}})
        .to_string();
        d.file(&id.to_string(), &bytes);
        d.file(kind,json!({"tag_name":version,"draft":false,"prerelease":false,
            "assets":[{"id":id,"name":"index.json","state":"uploaded","size":bytes.len(),
            "digest":format!("sha256:{:x}",Sha256::digest(bytes.as_bytes())),"label":format!("verified-{kind}-index")}]}).to_string());
    }
    for case in ["empty", "absent", "transport", "corrupt", "injected"] {
        let mut request = json!({"targets":{},"base_version":format!("{tag}-report"),"workers":2,"capacity":20,"mathlib":"m","mathlib_version":"v1"});
        if case == "injected" {
            request["confirmed"] = json!({});
        }
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .current_dir(&d.0)
            .arg("observe-report-plan")
            .arg(d.file("input", request.to_string()))
            .env_clear()
            .env("SOURCE", &source)
            .env("CASE", case)
            .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
            .output()
            .unwrap();
        assert_eq!(out.status.success(), case == "empty", "{case} {out:?}");
        if case == "empty" {
            let result: Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(result["plan"]["lanes"], json!([]));
            assert_eq!(result["plan"]["compiler_version"], tag);
            assert_eq!(result["layout"], Value::Null);
        } else {
            assert!(out.stdout.is_empty());
        }
    }
    let empty = json!({"include":[],"exclude":[]});
    d.file("lean-report-inputs.json",json!({
        "schema_version":1,"config_inputs":empty,"inspector_sources":empty,
        "report_modules":{"include":[{"pattern":"Trureturing.lean","optional":false}],"exclude":[]},
        "producer_scopes":{"scribe-content":empty,"lean-report":{"include":[
        {"pattern":"lean-report-inputs.json","optional":false},{"pattern":"tools/scripts/report/lean-report-selection.py","optional":false}],"exclude":[]}}}).to_string());
    d.file("Trureturing.lean", "");
    let targets = json!({"Trureturing":{"key":"c","deps":[]}});
    let input = json!({"targets":targets,"base_version":format!("{tag}-report"),"capacity":20,"workers":1,"mathlib":"m","mathlib_version":"v1"});
    let run = |case: &str| {
        Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .current_dir(&d.0)
            .arg("observe-report-plan")
            .arg(d.file("input", input.to_string()))
            .env_clear()
            .env("SOURCE", &source)
            .env("CASE", case)
            .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
            .output()
            .unwrap()
    };
    let catalog = |kind: &str, id: u8, index: &Value, asset: Option<Value>| {
        let bytes = index.to_string();
        d.file(&id.to_string(), &bytes);
        let mut entries = vec![
            json!({"id":id,"name":"index.json","state":"uploaded","size":bytes.len(),
            "digest":format!("sha256:{:x}",Sha256::digest(bytes.as_bytes())),"label":format!("verified-{kind}-index")}),
        ];
        entries.extend(asset);
        d.file(
            kind,
            json!({"tag_name":index["version"],"draft":false,"prerelease":false,"assets":entries})
                .to_string(),
        );
    };
    catalog(
        "compiler",
        1,
        &json!({"schema":"lean-module-shards-v1","source":source,"version":tag,"kind":"compiler","mathlib":"m",
       "targets":{"Trureturing":{"key":"c","shard":"A"}},"shards":{"A":{"members":["Trureturing"],"key":"k"}}}),
        None,
    );
    let mut index = json!({"schema":"lean-module-shards-v1","source":source,"version":format!("{tag}-report"),
        "kind":"report","mathlib":"m","targets":targets,"shards":{}});
    catalog("report", 2, &index, None);
    let cold = run("cold");
    assert!(cold.status.success(), "{cold:?}");
    let plan = serde_json::from_slice::<Value>(&cold.stdout).unwrap()["plan"].clone();
    assert_eq!(plan["lanes"], json!([["A"]]));
    let digest = "a".repeat(64);
    let mut row = plan["shards"]["A"].clone();
    row["bytes"] = json!(80);
    row["sha256"] = json!(digest);
    row["version"] = index["version"].clone();
    let asset = json!({"name":row["asset"],"state":"uploaded","size":80,"digest":format!("sha256:{digest}"),"label":row["fingerprint"]});
    for case in ["recover", "confirmed", "owner"] {
        if case == "confirmed" {
            index["shards"]["A"] = row.clone();
        }
        if case == "owner" {
            index["shards"]["A"]["version"] = json!("../invalid");
        }
        catalog("report", 2, &index, Some(asset.clone()));
        let out = run(case);
        assert_eq!(out.status.success(), case != "owner", "{case} {out:?}");
        if case != "owner" {
            let result: Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(result["plan"]["lanes"], json!([]));
            assert_eq!(result["plan"]["inherited"]["A"], row);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publish_report_plan() {
    use std::os::unix::fs::PermissionsExt;
    let d = Fixture::new("publish-report-plan");
    assert!(
        Command::new("git")
            .args(["init", "-q"])
            .current_dir(&d.0)
            .status()
            .unwrap()
            .success()
    );
    let repo = "the-omega-institute/trureturing";
    let source = "a".repeat(40);
    let old = "b".repeat(40);
    let tag = format!("lean-modules-{source}-report");
    let base = format!("lean-modules-{old}-report");
    let git = d.file(
        "git",
        r#"#!/bin/sh
set -eu
if [ "$1" = rev-parse ] && [ "$2" = --verify ]; then
    if [ "$CASE" = moved ] && [ -e observed ]; then echo "$OLD"; else echo "$SOURCE"; fi
else
    PATH=/usr/bin:/bin exec git "$@"
fi
"#,
    );
    let gh=d.file("gh",r#"#!/bin/sh
set -eu
if [ "$1" = release ]; then
    [ "$2" = upload ] && [ "$3" = "$TAG" ] && [ "$5" = "$REPO" ] || exit 8
    [ "$#" = 6 ] && [ "${6##*/}" = publication-layout.json ] || exit 8
    echo upload >> writes
    cmp "$6" expected || exit 9
    if [ "$CASE" = interrupted ]; then exit 10; fi
    cp stored current
    if [ "$CASE" = conflict ]; then cp different current; exit 11; fi
    if [ "$CASE" = race ]; then exit 12; fi
    exit 0
fi
[ "$1" = api ]
if [ "$2" = graphql ]; then
    echo '{"data":{"repository":{"refs":{"nodes":[],"pageInfo":{"hasNextPage":false}}}}}'
    exit 0
fi
case "$3" in
    */git/matching-refs/tags/*-report-part-) echo '[]' ;;
    */git/ref/tags/*)
        sha="$SOURCE"
        if [ "${3##*/}" = "$BASE" ] || { [ "$CASE" = wrong-tag ] && [ "${3##*/}" = "$TAG" ]; }; then sha="$OLD"; fi
        printf '{"ref":"refs/tags/%s","object":{"type":"commit","sha":"%s"}}' "${3##*/}" "$sha" ;;
    */releases/tags/"$BASE") cat baseline ;;
    */releases/tags/"$TAG")
        touch observed
        if [ ! -e current ]; then echo '(HTTP 404)' >&2; exit 1; fi
        cat current ;;
    */releases/tags/*) cat compiler ;;
    */releases/assets/3)
        if [ "$CASE" = corrupt ]; then echo corrupt; else cat expected; fi ;;
    */releases/assets/4)
        [ "$5" = DELETE ]
        echo delete >> writes
        cp blank current ;;
    */releases/assets/*) cat "${3##*/}" ;;
    */releases)
        [ "$5" = POST ]
        echo create >> writes
        cp blank current
        cat current ;;
    *) exit 13 ;;
esac
"#);
    for path in [gh, git] {
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let empty = json!({"include":[],"exclude":[]});
    d.file("lean-report-inputs.json",json!({
        "schema_version":1,"config_inputs":empty,"inspector_sources":empty,
        "report_modules":{"include":[{"pattern":"Trureturing.lean","optional":false}],"exclude":[]},
        "producer_scopes":{"scribe-content":empty,"lean-report":{"include":[
        {"pattern":"lean-report-inputs.json","optional":false},{"pattern":"tools/scripts/report/lean-report-selection.py","optional":false}],"exclude":[]}}}).to_string());
    d.file("Trureturing.lean", "");
    for (name, kind, id, version, sha) in [
        (
            "compiler",
            "compiler",
            1,
            format!("lean-modules-{source}"),
            &source,
        ),
        ("baseline", "report", 2, base.clone(), &old),
    ] {
        let mut index = json!({"kind":kind,"schema":"lean-module-shards-v1","version":version,"source":sha,
            "mathlib":"m","targets":{},"shards":{}});
        if kind == "compiler" {
            index["targets"] = json!({"Trureturing":{"key":"c","shard":"A"}});
            index["shards"] = json!({"A":{"members":["Trureturing"],"key":"k"}});
        }
        let bytes = index.to_string();
        d.file(&id.to_string(), &bytes);
        d.file(name,json!({"tag_name":version,"draft":false,"prerelease":false,"assets":[
            {"id":id,"name":"index.json","state":"uploaded","size":bytes.len(),
             "digest":format!("sha256:{:x}",Sha256::digest(bytes.as_bytes())),"label":format!("verified-{kind}-index")}]}).to_string());
    }
    let input = json!({"mathlib":"m","mathlib_version":"v\u{3b1}","capacity":32,"workers":1,
        "targets":{"Trureturing":{"key":"c","deps":[]}},"base_version":base});
    let run = |case: &str, cmd: &str, req: &Value| {
        let owner = if case == "foreign" {
            "other/repo"
        } else {
            repo
        };
        Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .current_dir(&d.0)
            .arg(cmd)
            .arg(d.file("request", req.to_string()))
            .env_clear()
            .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
            .env("SOURCE", &source)
            .env("OLD", &old)
            .env("BASE", &base)
            .env("TAG", &tag)
            .env("CASE", case)
            .env("REPO", repo)
            .env("GITHUB_REPOSITORY", owner)
            .env("GITHUB_REF", "refs/heads/dev")
            .env(
                "GITHUB_REF_PROTECTED",
                if case == "unprotected" {
                    "false"
                } else {
                    "true"
                },
            )
            .env(
                "GITHUB_EVENT_NAME",
                if case == "push" {
                    "push"
                } else {
                    "workflow_run"
                },
            )
            .env(
                "GITHUB_WORKFLOW_REF",
                format!("{owner}/.github/workflows/report-release-publish.yml@refs/heads/dev"),
            )
            .env("STRATALINT_CACHE_WRITES", "true")
            .output()
            .unwrap()
    };
    let observed = run("read", "observe-report-plan", &input);
    assert!(observed.status.success(), "{observed:?}");
    let result: Value = serde_json::from_slice(&observed.stdout).unwrap();
    assert_eq!(result["layout"]["version"], tag);
    assert_eq!(result["layout"]["groups"], json!({"A":["Trureturing"]}));
    assert_eq!(result["plan"]["lanes"], json!([["A"]]));
    let bytes = result["layout"].to_string().replace('\u{3b1}', "\\u03b1");
    d.file("expected", &bytes);
    let catalog = |assets: Value| {
        json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":assets}).to_string()
    };
    d.file("blank", catalog(json!([])));
    let mut asset = json!({"name":"publication-layout.json","id":3,"size":bytes.len(),"state":"uploaded",
        "digest":format!("sha256:{:x}",Sha256::digest(bytes.as_bytes()))});
    d.file("stored", catalog(json!([asset])));
    asset["digest"] = json!(format!("sha256:{}", "f".repeat(64)));
    d.file("different", catalog(json!([asset])));
    let current = d.0.join("current");
    let cmd = "publish-report-plan";
    for (case, writes, success) in [
        ("create", "create\nupload\n", true),
        ("replay", "", true),
        ("unprotected", "", false),
        ("foreign", "", false),
        ("push", "", false),
        ("wrong-tag", "", false),
        ("moved", "", false),
        ("injected", "", false),
        ("interrupted", "upload\n", false),
        ("resume", "upload\n", true),
        ("race", "upload\n", true),
        ("conflict", "upload\n", false),
        ("starter", "delete\nupload\n", true),
        ("corrupt", "upload\n", false),
        ("recover", "", true),
    ] {
        let mut request = input.clone();
        if !matches!(case, "create" | "replay" | "resume" | "recover") {
            fs::copy(d.0.join("blank"), &current).unwrap();
        }
        if case == "starter" {
            d.file(
                "current",
                catalog(
                    json!([{"name":"publication-layout.json","state":"starter","size":0,"id":4}]),
                ),
            );
        }
        if case == "injected" {
            request["layout"] = result["layout"].clone();
        }
        if case == "replay" {
            request["capacity"] = json!(64);
        }
        if d.0.join("observed").exists() {
            fs::remove_file(d.0.join("observed")).unwrap();
        }
        let log = d.file("writes", "");
        let out = run(case, cmd, &request);
        assert_eq!(out.status.success(), success, "{case} {out:?}");
        assert_eq!(fs::read_to_string(log).unwrap(), writes, "{case}");
        if success {
            assert_eq!(
                serde_json::from_slice::<Value>(&out.stdout).unwrap(),
                result["plan"],
                "{case}"
            );
        } else {
            assert!(out.stdout.is_empty());
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn plan_checkout_source(d: &Fixture, pending: bool) -> (String, String, String, PathBuf) {
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .args(args)
            .current_dir(&d.0)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        String::from_utf8(out.stdout).unwrap().trim().to_owned()
    };
    git(&["init", "-q"]);
    for (dir, name) in [
        ("Reg", "reg"),
        ("tools/lean-inspector-interface", "leanInspectorInterface"),
        ("tools/lean-inspector-reg", "regInspector"),
    ] {
        fs::create_dir_all(d.0.join(dir)).unwrap();
        let prefix = if dir == "Reg" { "../" } else { "../../" };
        d.file(
            &format!("{dir}/lakefile.toml"),
            format!("name='{name}'\nbuildDir='{prefix}.lake/build/{name}'"),
        );
    }
    for dir in ["D5", "src", "Meta"] {
        fs::create_dir(d.0.join(dir)).unwrap();
    }
    let rev = "1".repeat(40);
    d.file(
        "lake-manifest.json",
        json!({"packages":[{"name":"mathlib","rev":rev,"inputRev":"v4.35.0"}]}).to_string(),
    );
    d.file("lakefile.toml", "name='trureturing'");
    d.file("lean-toolchain", "leanprover/lean4:v4.35.0");
    let root = d.file("Trureturing.lean", "");
    if pending {
        let empty = json!({"include":[],"exclude":[]});
        d.file("lean-report-inputs.json",json!({
                "schema_version":1,"config_inputs":empty,"inspector_sources":empty,
                "report_modules":{"include":[{"pattern":"Trureturing.lean","optional":false}],"exclude":[]},
                "producer_scopes":{"scribe-content":empty,"lean-report":{"include":[
                {"pattern":"lean-report-inputs.json","optional":false},{"pattern":"tools/scripts/report/lean-report-selection.py","optional":false}],"exclude":[]}}}).to_string());
    }
    git(&["add", "."]);
    git(&[
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.org",
        "-c",
        "commit.gpgsign=false",
        "commit",
        "-qm",
        "source",
    ]);
    let source = git(&["rev-parse", "HEAD"]);
    let tag = format!("lean-modules-{source}");

    (source, tag, rev, root)
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compiler_request_checkout() {
    let d = Fixture::new("request-checkout");
    let request = |kind: &str, event: &str, enabled: bool| {
        let workflow = if kind == "compiler" {
            "cache"
        } else {
            "report"
        };
        let out=Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .current_dir(&d.0).env_clear().args(["module-request","module-plan"])
            .env("RUNNER_TEMP",&d.0)
            .env("INPUT_KIND",kind)
            .env("GITHUB_REF","refs/heads/dev")
            .env("GITHUB_REF_PROTECTED","true")
            .env("STRATALINT_CACHE_WRITES",if enabled{"true"}else{"false"})
            .env("GITHUB_REPOSITORY","the-omega-institute/trureturing")
            .env("GITHUB_EVENT_NAME",event)
            .env("GITHUB_WORKFLOW_REF",format!("the-omega-institute/trureturing/.github/workflows/{workflow}-release-publish.yml@refs/heads/dev"))
            .output().unwrap();
        assert_eq!(out.status.success(), enabled, "{out:?}");
        if enabled {
            serde_json::from_slice::<Value>(&out.stdout).unwrap()
        } else {
            assert!(out.stdout.is_empty());
            Value::Null
        }
    };
    let old = request("compiler", "push", true);
    assert!(old.get("checkout").is_none());
    fs::create_dir_all(d.0.join("src/D5Checks")).unwrap();
    d.file("src/D5Checks/host_lake.py", "");
    let live = request("compiler", "push", true);
    assert_eq!(live["checkout"], true);
    assert_eq!(live["args"], old["args"]);
    request("compiler", "push", false);
    assert!(
        request("report", "workflow_run", true)
            .get("checkout")
            .is_none()
    );
    fs::create_dir_all(d.0.join("src/OmegaChecks")).unwrap();
    d.file("src/OmegaChecks/strict_lake.py", "");
    assert_eq!(request("compiler", "push", true), old);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn plan_compiler_checkout() {
    for mode in ["unavailable", "empty", "hit"] {
        compiler_checkout_with_history(mode);
    }
}

#[cfg(not(verus_keep_ghost))]
fn check_plan_registration(d: &Fixture, op: &str, command: &impl Fn(&str) -> Command) {
    use std::os::unix::fs::PermissionsExt;
    fs::create_dir_all(d.0.join("Meta/checkpoint-workspace")).unwrap();
    d.file(
        "Meta/checkpoint-workspace/mise.toml",
        "# exact source profile",
    );
    d.file("workspace-runtime", "");
    let mise = d.file("mise", r#"#!/bin/sh
set -eu
test "$MISE_CEILING_PATHS" = "$PWD/Meta"
test "$MISE_OVERRIDE_CONFIG_FILENAMES" = mise.toml
test -z "${TRURETURING_CACHE_RUNTIME_FILES-}${TRURETURING_CACHE_RUNTIME_HOST-}${TRURETURING_CACHE_RUNTIME_PACKAGE-}"
case "$*" in
    "-C $PWD/Meta/checkpoint-workspace exec http:trureturing-compiled-judge-runtime -- trureturing-compiled-judge-runtime --host-root $PWD register-workspace")
        echo registered >> registrations
        test "${FAIL_REGISTER-}" != 1 ;;
    "-q -C $PWD/Meta/checkpoint-workspace which --tool http:trureturing-compiled-judge-runtime trureturing-compiled-judge-runtime")
        echo "$PWD/workspace-runtime" ;;
    *) exit 77 ;;
esac
"#);
    fs::set_permissions(mise, fs::Permissions::from_mode(0o755)).unwrap();
    let run = |fail: bool| {
        command(op)
            .env("FAIL_REGISTER", if fail { "1" } else { "0" })
            .env(
                "TRURETURING_CACHE_RUNTIME_HOST",
                d.0.canonicalize().unwrap(),
            )
            .env(
                "TRURETURING_CACHE_RUNTIME_FILES",
                "tools/lean-inspector/Poison.lean",
            )
            .env("TRURETURING_CACHE_RUNTIME_PACKAGE", "/untrusted")
            .output()
            .unwrap()
    };
    let registered = d.0.join("registrations");
    let archive = d.file("Meta/tools-release.json", "invalid historical pin");
    assert!(!run(false).status.success());
    assert!(!registered.exists());
    fs::remove_file(archive).unwrap();
    std::os::unix::fs::symlink("absent", d.0.join("Meta/tools-release.json")).unwrap();
    assert!(!run(false).status.success());
    assert!(!registered.exists());
    fs::remove_file(d.0.join("Meta/tools-release.json")).unwrap();
    let failed = run(true);
    assert!(!failed.status.success());
    assert_eq!(fs::read_to_string(&registered).unwrap(), "registered\n");
    assert!(
        String::from_utf8_lossy(&failed.stderr).contains("cannot register the source Inspector")
    );
    let manifest = d.file("runtime-files.txt", "");
    assert!(!run(false).status.success());
    fs::write(&manifest, "tools/lean-inspector/Missing.lean\n").unwrap();
    assert!(!run(false).status.success());
    assert_eq!(fs::read_to_string(&registered).unwrap().lines().count(), 3);
    fs::create_dir_all(d.0.join("tools/lean-inspector")).unwrap();
    d.file(".gitignore", "/tools/lean-inspector/\n");
    d.file("tools/lean-inspector/Registered.lean", "");
    fs::write(manifest, "tools/lean-inspector/Registered.lean\n").unwrap();
}

#[cfg(not(verus_keep_ghost))]
fn compiler_checkout_with_history(mode: &str) {
    use sha2::{Digest, Sha256};
    use std::os::unix::fs::PermissionsExt;
    let d = Fixture::new("compiler-checkout");
    let (mut source, mut tag, _, root) = plan_checkout_source(&d, false);
    if mode != "unavailable" {
        let empty = json!({"include":[],"exclude":[]});
        d.file("lean-report-inputs.json",json!({"schema_version":1,
            "inspector_sources":empty,"config_inputs":{"include":[{"pattern":"lean-toolchain","optional":false}],"exclude":[]},
            "report_modules":{"include":[{"pattern":"Trureturing.lean","optional":false}],"exclude":[]},
            "producer_scopes":{"scribe-content":empty,"lean-report":{"include":[
                {"pattern":"lean-report-inputs.json","optional":false},{"pattern":"tools/scripts/report/lean-report-selection.py","optional":false}],"exclude":[]}},
            "report_execution":{"tools":["lake","lean"],"platform":["system","machine"],
                "environment":["LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","ELAN_TOOLCHAIN","LEAN_OPTS"],"toolchain":"lean-toolchain"}
        }).to_string());
        fs::create_dir_all(d.0.join("tools/scripts/report")).unwrap();
        d.file("tools/scripts/report/lean-report-selection.py", "");
        fs::create_dir_all(d.0.join("tools/lean-inspector")).unwrap();
        d.file("tools/lean-inspector/lakefile.lean", "-- inspector");
        let git = |args: &[&str]| {
            let out = Command::new("git")
                .args(args)
                .current_dir(&d.0)
                .output()
                .unwrap();
            assert!(out.status.success(), "{out:?}");
            String::from_utf8(out.stdout).unwrap().trim().to_owned()
        };
        git(&["add", "."]);
        git(&[
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.org",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            "registered",
        ]);
        source = git(&["rev-parse", "HEAD"]);
        tag = format!("lean-modules-{source}");
    }
    let shell = |name: &str, body: &str| {
        let path = d.file(name, format!("#!/bin/sh\nset -eu\n{body}\n"));
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    };
    shell(
        "git",
        r#"case "$*" in *ls-remote*) exit 0 ;; esac
PATH=/usr/bin:/bin exec git "$@""#,
    );
    shell(
        "lean",
        r#"cat >/dev/null
echo '{"imports":[{"errors":[],"result":{"imports":[]}}]}'"#,
    );
    shell(
        "node",
        r#"case "$2" in
 compiler-cache-list) echo '[]' > "$4" ;;
 compiler-cache-put) [ "$3" = catalog ]; [ -z "${INTERRUPT:-}" ] || exit 9; cp "$7" catalog; echo catalog >> writes ;;
 *) exit 9 ;;
esac"#,
    );
    shell(
        "gh",
        r#"if [ "$1" = release ]; then
    [ "$2" = upload ] && [ "$3" = "$TAG" ]
    name="${6##*/}"
    echo "$name" >> writes
    cp "$6" "$name"
    exit 0
fi
if [ "$2" = graphql ]; then
    case "$*" in
        *lean-checkpoint-v1-*) if [ -e receipts ]; then cat receipts; exit 0; fi ;;
    esac
    echo '{"data":{"repository":{"refs":{"nodes":[],"pageInfo":{"hasNextPage":false}}}}}'
    exit 0
fi
case "$3" in
 */releases/tags/lean-cache-objects-v1) cat bucket ;;
 */releases/assets/41) cat receipt ;;
 */actions/runs/42/attempts/1) echo '{"repository":{"full_name":"the-omega-institute/trureturing"},"event":"schedule","head_branch":"dev","path":".github/workflows/cache-release-publish.yml"}' ;;
 */git/matching-refs/tags/*) echo '[]' ;;
 */git/ref/tags/*) printf '{"ref":"refs/tags/%s","object":{"type":"commit","sha":"%s"}}' "$TAG" "$SOURCE" ;;
 */releases/tags/"$TAG")
    printf '{"tag_name":"%s","draft":false,"prerelease":false,"assets":[' "$TAG"
    id=0
    for name in publication-layout.json compiler-plan-v2.json; do
        [ -f "$name" ] || continue
        if [ "$id" != 0 ]; then printf ','; fi
        id=$((id+1))
        sha=$(shasum -a 256 "$name")
        printf '{"name":"%s","id":%d,"size":%d,"state":"uploaded","digest":"sha256:%s"}' "$name" "$id" "$(wc -c < "$name")" "${sha%% *}"
    done
    echo ']}' ;;
 */releases/assets/1) cat publication-layout.json ;;
 */releases/assets/2) cat compiler-plan-v2.json ;;
 *) exit 9 ;;
esac"#,
    );
    let repo = "the-omega-institute/trureturing";
    let command = |op: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
        cmd.current_dir(&d.0)
            .arg(op)
            .env_clear()
            .env("HOME", &d.0)
            .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
            .env("TAG", &tag)
            .env("SOURCE", &source)
            .env("GITHUB_REPOSITORY", repo)
            .env("GITHUB_REF", "refs/heads/dev")
            .env("GITHUB_REF_PROTECTED", "true")
            .env("GITHUB_EVENT_NAME", "workflow_dispatch")
            .env(
                "GITHUB_WORKFLOW_REF",
                format!("{repo}/.github/workflows/cache-release-publish.yml@refs/heads/dev"),
            )
            .env("INPUT_KIND", "compiler")
            .env("STRATALINT_CACHE_WRITES", "true")
            .env("RUNNER_TEMP", &d.0)
            .env("GITHUB_OUTPUT", d.0.join("outputs"));
        cmd
    };
    let op = "plan-compiler-checkout";
    if mode == "unavailable" {
        check_plan_registration(&d, op, &command);
    }
    let mut expected = json!({"source":source,"targets":{},"volumes":{}});
    if mode == "hit" {
        let out = command("legacy-checkpoint-keys").output().unwrap();
        assert!(out.status.success(), "{out:?}");
        let observed: Value = serde_json::from_slice(&out.stdout).unwrap();
        let key = &observed["targets"]["Trureturing"]["key"];
        let domain = observed["domain"].as_str().unwrap();
        let volume = "8".repeat(64);
        expected["targets"]["Trureturing"] = json!({"key":key,"deps":[],"sha256":"5".repeat(64),"volume":volume,
            "paths":["Trureturing.olean"],"offset":0,"bytes":1234});
        expected["volumes"][&volume] = json!(1234);
        let mut receipt = expected.clone();
        receipt["producer"] = json!({"run":"42","attempt":"1"});
        let bytes = receipt.to_string();
        let digest = format!("{:x}", Sha256::digest(bytes.as_bytes()));
        d.file("receipt", &bytes);
        d.file("bucket",json!({"id":44,"tag_name":"lean-cache-objects-v1","draft":false,
            "assets":[{"id":41,"name":format!("checkpoint-{digest}"),"digest":format!("sha256:{digest}"),"size":bytes.len(),"state":"uploaded"},
                {"id":42,"name":volume,"digest":format!("sha256:{volume}"),"size":1234,"state":"uploaded"}]}).to_string());
        d.file("receipts",json!({"data":{"repository":{"refs":{"pageInfo":{"hasNextPage":false},
            "nodes":[{"name":format!("lean-checkpoint-v1-{domain}-{digest}"),"target":{"target":{"oid":source},"message":json!([key]).to_string()}}]}}}}).to_string());
    }
    for (key, value) in [
        ("GITHUB_REF_PROTECTED", "false"),
        ("LEAN_COMPILER_WORKERS", "0"),
        ("SHARD_MIB", "2048"),
        ("INPUT_KIND", "report"),
    ] {
        let result = command(op).env(key, value).output().unwrap();
        assert!(!result.status.success() && result.stdout.is_empty());
    }
    fs::write(&root, "changed").unwrap();
    assert!(!command(op).output().unwrap().status.success());
    fs::write(root, "").unwrap();
    let interrupted = command(op).env("INTERRUPT", "1").output().unwrap();
    assert!(!interrupted.status.success() && interrupted.stdout.is_empty());
    assert!(!d.0.join("outputs").exists());
    assert!(!fs::read_dir(&d.0).unwrap().any(|e| {
        e.unwrap()
            .file_name()
            .to_string_lossy()
            .ends_with(".partial")
    }));
    assert!(!d.0.join("writes").exists() && !d.0.join("module-plan.json").exists());
    let out = command(op).output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let read = |name: &str| fs::read_to_string(d.0.join(name)).unwrap();
    let data = read("module-plan.json");
    assert_eq!(data, format!("{}\n", read("compiler-plan-v2.json")));
    let plan: Value = serde_json::from_str(&data).unwrap();
    assert_eq!(plan["source"], source);
    assert_eq!(plan["compiler_dag"]["names"], json!(["Trureturing"]));
    let layout: Value = serde_json::from_str(&read("publication-layout.json")).unwrap();
    if mode == "unavailable" {
        assert!(plan["legacy"].is_null() && layout["legacy"].is_null());
    } else {
        assert_eq!(plan["legacy"], expected);
        assert_eq!(layout["legacy"], expected);
    }
    assert!(plan["compiler_dag"]["catalog"].is_null());
    assert_eq!(
        read("writes"),
        "catalog\npublication-layout.json\ncompiler-plan-v2.json\n"
    );
    assert_eq!(read("outputs"), "matrix={\"lane\": []}\nhas_work=true\n");
    let registrations = fs::read(d.0.join("registrations")).ok();
    if mode == "unavailable" {
        assert!(registrations.as_ref().unwrap().len() > "registered\n".len() * 3);
    }
    let replay = command("replay-compiler-plan").output().unwrap();
    assert_eq!(registrations, fs::read(d.0.join("registrations")).ok());
    assert!(replay.status.success(), "{replay:?}");
    assert_eq!(replay.stdout, read("compiler-plan-v2.json").as_bytes());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn plan_report_checkout() {
    use std::os::unix::fs::PermissionsExt;
    for pending in [true, false] {
        let d = Fixture::new(if pending {
            "pending-checkout"
        } else {
            "complete-checkout"
        });
        let (source, tag, rev, root) = plan_checkout_source(&d, pending);
        let shell = |name: &str, body: &str| {
            let file = d.file(name, format!("#!/bin/sh\nset -eu\n{body}\n"));
            fs::set_permissions(file, fs::Permissions::from_mode(0o755)).unwrap();
        };
        shell(
            "git",
            r#"case "$*" in *ls-remote*) exit 0 ;; esac
PATH=/usr/bin:/bin exec git "$@""#,
        );
        shell(
            "lean",
            r#"cat >/dev/null
echo '{"imports":[{"errors":[],"result":{"imports":[]}}]}'"#,
        );
        shell(
            "gh",
            r#"if [ "$1" = release ]; then
    [ "$2" = upload ] && [ "$3" = "$TAG-report" ] && [ "${6##*/}" = publication-layout.json ] || exit 8
    cmp "$6" expected
    echo upload >> writes
    cp stored current
    exit 0
fi
[ "$1" = api ]
if [ "$2" = graphql ]; then
    echo '{"data":{"repository":{"refs":{"nodes":[],"pageInfo":{"hasNextPage":false}}}}}'
    exit 0
fi
case "$3" in
 */git/matching-refs/tags/*) echo '[]' ;;
 */git/ref/tags/*) printf '{"ref":"refs/tags/%s","object":{"type":"commit","sha":"%s"}}' "${3##*/}" "$SOURCE" ;;
 */releases/tags/"$TAG") cat compiler ;;
 */releases/tags/"$TAG-report") cat current ;;
 */releases/assets/1) cat index ;;
 */releases/assets/2) cat expected ;;
 *) exit 9 ;;
esac"#,
        );
        let repo = "the-omega-institute/trureturing";
        let command = |name: &str| {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
            cmd.current_dir(&d.0)
                .arg(name)
                .env_clear()
                .env("HOME", &d.0)
                .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
                .env("TAG", &tag)
                .env("SOURCE", &source)
                .env("GITHUB_REPOSITORY", repo)
                .env("GITHUB_REF", "refs/heads/dev")
                .env("GITHUB_EVENT_NAME", "workflow_dispatch")
                .env("GITHUB_REF_PROTECTED", "true")
                .env(
                    "GITHUB_WORKFLOW_REF",
                    format!("{repo}/.github/workflows/report-release-publish.yml@refs/heads/dev"),
                )
                .env("INPUT_KIND", "report")
                .env("STRATALINT_CACHE_WRITES", "true")
                .env("RUNNER_TEMP", &d.0)
                .env("GITHUB_OUTPUT", d.0.join("outputs"));
            cmd
        };
        let keys = command("compiler-source-keys").output().unwrap();
        assert!(keys.status.success(), "{keys:?}");
        let targets = serde_json::from_slice::<Value>(&keys.stdout).unwrap()["targets"].clone();
        let index=json!({"schema":"lean-module-shards-v1","kind":"compiler","source":source,"version":tag,"mathlib":rev,
            "targets":{"Trureturing":{"shard":"A","key":targets["Trureturing"]["key"]}},
            "shards":{"A":{"key":"k","members":["Trureturing"]}}}).to_string();
        d.file("index", &index);
        let asset = |id: u8, name: &str, data: &str| {
            json!({"id":id,"name":name,"state":"uploaded","size":data.len(),
            "digest":format!("sha256:{:x}",Sha256::digest(data.as_bytes()))})
        };
        let mut item = asset(1, "index.json", &index);
        item["label"] = json!("verified-compiler-index");
        d.file(
            "compiler",
            json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":[item]}).to_string(),
        );
        let catalog = |assets: Value| {
            json!({"tag_name":format!("{tag}-report"),"draft":false,"prerelease":false,"assets":assets}).to_string()
        };
        d.file("current", catalog(json!([])));
        let request=d.file("reference",json!({"targets":targets,"capacity":268435456,"workers":20,"mathlib":rev,"mathlib_version":"v4.35.0"}).to_string());
        let observation = command("observe-report-plan")
            .arg(request)
            .output()
            .unwrap();
        assert!(observation.status.success(), "{observation:?}");
        let expected: Value = serde_json::from_slice(&observation.stdout).unwrap();
        let data = expected["layout"].to_string();
        d.file("expected", &data);
        d.file(
            "stored",
            catalog(json!([asset(2, "publication-layout.json", &data)])),
        );
        let op = "plan-report-checkout";
        if pending {
            check_plan_registration(&d, op, &command);
        }
        let file = d.file("module-plan.json", "old");
        let outputs = d.file("outputs", "");
        let writes = d.file("writes", "");
        for (key, value) in [
            ("INPUT_KIND", "compiler"),
            ("SHARD_MIB", "2048"),
            ("SHARD_MIB", "0"),
            ("GITHUB_REF_PROTECTED", "false"),
            ("GITHUB_REPOSITORY", "other/repo"),
            ("STRATALINT_CACHE_WRITES", "false"),
        ] {
            let out = command(op).env(key, value).output().unwrap();
            assert!(!out.status.success() && out.stdout.is_empty());
        }
        fs::write(&root, "-- changed").unwrap();
        assert!(!command(op).output().unwrap().status.success());
        fs::write(&root, "").unwrap();
        assert_eq!(fs::read_to_string(&file).unwrap(), "old");
        assert_eq!(fs::read_to_string(&writes).unwrap(), "");
        assert_eq!(fs::read_to_string(&outputs).unwrap(), "");
        // The remote upload survives a local rename failure. A fresh process must reuse it.
        fs::remove_file(&file).unwrap();
        fs::create_dir(&file).unwrap();
        let interrupted = command(op).output().unwrap();
        assert!(!interrupted.status.success() && interrupted.stdout.is_empty());
        assert!(file.is_dir());
        assert_eq!(fs::read_to_string(&writes).unwrap(), "upload\n");
        assert_eq!(fs::read_to_string(&outputs).unwrap(), "");
        assert!(!fs::read_dir(&d.0).unwrap().any(|p| {
            p.unwrap()
                .file_name()
                .to_string_lossy()
                .ends_with(".partial")
        }));
        fs::remove_dir(&file).unwrap();
        for _ in 0..2 {
            d.file("outputs", "");
            let out = command(op).output().unwrap();
            assert!(out.status.success(), "{out:?}");
            let n = usize::from(pending);
            assert_eq!(
                serde_json::from_slice::<Value>(&out.stdout).unwrap(),
                json!({"shards":n,"lanes":n})
            );
            assert_eq!(
                fs::read_to_string(&file).unwrap(),
                format!("{}\n", expected["plan"])
            );
            assert_eq!(
                fs::read_to_string(&outputs).unwrap(),
                if pending {
                    "matrix={\"lane\": [0]}\nhas_work=true\n"
                } else {
                    "matrix={\"lane\": []}\nhas_work=false\n"
                }
            );
        }
        assert_eq!(fs::read_to_string(&writes).unwrap(), "upload\n");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn discover_legacy_inputs() {
    use sha2::{Digest, Sha256};
    use std::os::unix::fs::PermissionsExt;
    let dir = Fixture::new("legacy-discovery");
    let gh = dir.file(
        "gh",
        r#"#!/bin/sh
set -eu
case "$*" in
    *graphql*cursor=more*) cat second ;;
    *graphql*lean-checkpoint-v1-*) cat first ;;
    *releases/tags/lean-cache-objects-v1)
        test ! -f listed
        touch listed
        cat bucket ;;
    *releases/tags/lean-cache-objects-v1-5)
        test ! -f opened
        touch opened
        cat child ;;
    *releases/assets/42*) cat payload ;;
    *actions/runs/7/attempts/2)
        test ! -f checked
        touch checked
        cat producer ;;
    *) exit 33 ;;
esac
"#,
    );
    fs::set_permissions(gh, fs::Permissions::from_mode(0o755)).unwrap();
    let source = "a".repeat(40);
    let key = "b".repeat(64);
    let domain = "c".repeat(64);
    let volume = "5".repeat(64);
    let row = json!({"key":key,"deps":[],"paths":["A.olean"],"volume":volume,
        "offset":0,"bytes":8,"sha256":"e".repeat(64)});
    let payload = json!({"producer":{"run":"7","attempt":"2"},"source":source,
        "targets":{"A":row},"volumes":{(volume.clone()):8}})
    .to_string();
    dir.file("payload", &payload);
    let digest = format!("{:x}", Sha256::digest(payload.as_bytes()));
    let req=dir.file("input",json!({"source":source,"domain":domain,
        "modules":{"A":{"extra_builds":[],"plugin_input":false}},"targets":{"A":{"key":key,"deps":[]}}}).to_string());
    let producer = json!({"head_branch":"dev","event":"schedule","repository":{"full_name":"the-omega-institute/trureturing"},
        "path":".github/workflows/cache-release-publish.yml"});
    dir.file("producer", producer.to_string());
    let desc = |k: &str| {
        json!({"name":format!("lean-checkpoint-v1-{domain}-{digest}"),
        "target":{"message":json!([k]).to_string(),"target":{"oid":source}}})
    };
    let page = |nodes: Value, next: bool| {
        json!({"data":{"repository":{"refs":{"nodes":nodes,"pageInfo":{"endCursor":"more","hasNextPage":next}}}}}).to_string()
    };
    let run = |ok: bool| {
        for p in ["listed", "opened", "checked"] {
            if dir.0.join(p).exists() {
                fs::remove_file(dir.0.join(p)).unwrap()
            }
        }
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .current_dir(&dir.0)
            .env_clear()
            .env("PATH", format!("{}:/usr/bin:/bin", dir.0.display()))
            .arg("discover-legacy-inputs")
            .arg(&req)
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{out:?}");
        if ok {
            serde_json::from_slice(&out.stdout).unwrap()
        } else {
            assert!(out.stdout.is_empty());
            Value::Null
        }
    };
    dir.file("first", page(json!([{}, desc(&"0".repeat(64))]), true));
    dir.file("second", page(json!([]), false));
    let empty = json!({"source":source,"targets":{},"volumes":{}});
    assert_eq!(run(true), empty);
    assert!(!dir.0.join("listed").exists());
    dir.file("second", page(json!([]), true));
    run(false);
    dir.file("second", page(json!([desc(&key), desc(&key)]), false));
    let bucket = "lean-cache-objects-v1";
    dir.file("bucket",json!({"tag_name":bucket,"draft":false,"id":4,"assets":[
        {"id":42,"name":format!("checkpoint-{digest}"),"digest":format!("sha256:{digest}"),"state":"uploaded","size":payload.len()},
        {"name":volume,"state":"starter","size":0}]}).to_string());
    let child = |assets: Value| {
        dir.file(
            "child",
            json!({"tag_name":format!("{bucket}-5"),"draft":false,"id":5,"assets":assets})
                .to_string(),
        );
    };
    child(json!([]));
    assert_eq!(run(true), empty);
    assert!(dir.0.join("checked").exists());
    let mut asset = json!({"name":volume,"state":"uploaded","size":8,"id":6,"digest":format!("sha256:{volume}")});
    child(json!([asset]));
    assert_eq!(
        run(true),
        json!({"source":source,"targets":{"A":row},"volumes":{(volume.clone()):8}})
    );
    asset["size"] = json!(7);
    child(json!([asset]));
    run(false);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn legacy_checkpoint_receipts() {
    use sha2::{Digest, Sha256};
    let d = Fixture::new("legacy-receipts");
    let volume = "5".repeat(64);
    let key = "1".repeat(64);
    let other = "2".repeat(64);
    let source = "b".repeat(40);
    let original = json!({"producer":{"run":"1","attempt":"2"},"source":source,"volumes":{(volume.clone()):8},
        "targets":{"A":{"key":key,"deps":["Unavailable"],"paths":["A"],"volume":volume,"sha256":"a".repeat(64),"bytes":4,"offset":0},
        "B":{"key":other,"deps":["A"],"paths":["B"],"volume":volume,"sha256":"b".repeat(64),"bytes":4,"offset":4}}});
    let descriptor = json!({"source":source,"advertised":[other,key],"run":{"repository":{"full_name":"the-omega-institute/trureturing"},
        "event":"schedule","head_branch":"dev","path":".github/workflows/cache-release-publish.yml"}});
    let check = |bytes: String, mut meta: Value, expected: Option<Value>| {
        meta["digest"] = json!(format!("{:x}", Sha256::digest(bytes.as_bytes())));
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .arg("check-legacy-receipt")
            .arg(d.file("descriptor", meta.to_string()))
            .arg(d.file("payload", bytes))
            .output()
            .unwrap();
        assert_eq!(out.status.success(), expected.is_some(), "{out:?}");
        if let Some(value) = expected {
            assert_eq!(serde_json::from_slice::<Value>(&out.stdout).unwrap(), value);
        } else {
            assert!(out.stdout.is_empty())
        }
    };
    check(
        original.to_string(),
        descriptor.clone(),
        Some(original.clone()),
    );
    let duplicated = original
        .to_string()
        .replace(r#""offset":0"#, r#""offset":0,"offset":0"#);
    check(duplicated, descriptor.clone(), Some(Value::Null));
    for (field, bad) in [
        ("bytes", json!(u64::MAX)),
        ("offset", json!(3)),
        ("deps", json!(["B"])),
        ("paths", json!(["A/B"])),
    ] {
        let mut input = original.clone();
        input["targets"]["B"][field] = bad;
        check(input.to_string(), descriptor.clone(), Some(Value::Null));
    }
    let mut conflict = original.clone();
    conflict["targets"]["B"]["key"] = json!(key);
    check(conflict.to_string(), descriptor.clone(), None);
    let mut invalid = descriptor;
    invalid["run"]["head_branch"] = json!("feature");
    check(original.to_string(), invalid, None);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn legacy_compiler_inputs() {
    let d = Fixture::new("legacy-inputs");
    let a = "a".repeat(64);
    let b = "b".repeat(64);
    let va = "c".repeat(64);
    let vb = "d".repeat(64);
    let source = "f".repeat(40);
    let module = json!({"plugin_input":false,"extra_builds":[]});
    let targets = json!({"A":{"key":a,"deps":[]},"B":{"key":b,"deps":["A"]}});
    let first =
        json!({"key":a,"deps":[],"sha256":a,"volume":va,"paths":["A.olean"],"offset":0,"bytes":3});
    let second = json!({"key":b,"deps":["A"],"sha256":b,"volume":vb,"paths":["B.olean"],"offset":0,"bytes":4});
    let snap = json!({"targets":{"A":first,"B":second},"volumes":{va.clone():3,vb.clone():4}});
    let input = json!({"source":source,"targets":targets,"modules":{"A":module,"B":module},"snapshots":[snap],"confirmed":snap["volumes"]});
    let run = |req: &Value, ok: bool| {
        let output = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .arg("select-legacy-compiler-inputs")
            .arg(d.file("request", req.to_string()))
            .output()
            .unwrap();
        assert_eq!(output.status.success(), ok, "{output:?}");
        if !ok {
            assert!(output.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice(&output.stdout).unwrap()
    };
    let all = run(&input, true);
    assert_eq!(all["source"], source);
    assert_eq!(all["targets"], snap["targets"]);
    assert_eq!(all["volumes"], snap["volumes"]);
    let mut req = input.clone();
    req["confirmed"] = json!({vb.clone():4});
    assert_eq!(run(&req, true)["targets"], json!({}));
    req["confirmed"] = json!({va.clone():3});
    assert_eq!(run(&req, true)["targets"], json!({"A":first}));
    for (name, value) in [
        ("plugin_input", json!(true)),
        ("extra_builds", json!(["extra"])),
    ] {
        let mut req = input.clone();
        req["modules"]["B"][name] = value;
        assert_eq!(run(&req, true)["volumes"], json!({va.clone():3}));
    }
    let mut changed = input.clone();
    changed["targets"]["A"]["key"] = json!(b);
    assert_eq!(run(&changed, true)["targets"], json!({}));
    let mut duplicate = input.clone();
    duplicate["snapshots"] = json!([snap, snap]);
    assert_eq!(run(&duplicate, true), all);
    for (field, v) in [("sha256", json!(b)), ("paths", json!(["other.olean"]))] {
        let mut req = duplicate.clone();
        req["snapshots"][1]["targets"]["A"][field] = v;
        run(&req, false);
    }
    duplicate["snapshots"][1]["volumes"][&va] = json!(30);
    run(&duplicate, false);
    changed["targets"]["A"]["deps"] = json!(["B"]);
    run(&changed, false);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn publish_compiler_catalog() {
    use std::os::unix::fs::PermissionsExt;
    let d = Fixture::new("compiler-catalog");
    let source = "a".repeat(40);
    let tag = format!("lean-modules-{source}");
    let repo = "the-omega-institute/trureturing";
    for (name, script) in [
        (
            "gh",
            r#"#!/bin/sh
set -eu
if [ "$1" = release ]; then
    name="${6##*/}"
    echo "$name" >> uploads
    if [ "$CASE" = "$name" ]; then exit 10; fi
    case "$name" in
        publication-layout.json) cmp "$6" layout; cp first current ;;
        compiler-plan-v2.json) cmp "$6" final; cp second current ;;
        *) exit 15 ;;
    esac
    exit 0
fi
case "$3" in
    */git/ref/tags/*) printf '{"ref":"refs/tags/%s","object":{"type":"commit","sha":"%s"}}' "${3##*/}" "$SOURCE" ;;
    */releases/tags/*) cat current ;;
    */releases/assets/1) cat layout ;;
    */releases/assets/2) cat final ;;
    *) exit 9 ;;
esac
"#,
        ),
        (
            "git",
            r#"#!/bin/sh
set -eu
if [ "$1" = rev-parse ]; then echo "$SOURCE"; exit 0; fi
case "$4" in
 status) if [ "$CASE" = dirty ]; then echo dirty; fi ;;
 rev-parse) echo "$SOURCE" ;;
 *) exit 9 ;;
esac
"#,
        ),
        (
            "node",
            r#"#!/bin/sh
set -eu
[ "$2" = compiler-cache-put ]
[ "$3" = catalog ]
[ "$4" = "$5" ]
echo "$4 $6" >> writes
cmp "$7" expected
if [ "$CASE" = interrupted ]; then exit 11; fi
"#,
        ),
    ] {
        let path = d.file(name, script);
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let context = "b".repeat(64);
    let digest = |s: &str| format!("{:x}", Sha256::digest(s.as_bytes()));
    let key = digest(&json!(["lean-compiler-unit-v3", "m", [["A", "a"]], context]).to_string());
    let unit = json!({"inputs":{"A":"a"},"context":context,"deps":[]});
    let catalog =
        json!({"format":"compiler-checkpoints-v3","mathlib":"m","units":{key.clone():unit}});
    let payload = catalog.to_string();
    d.file("expected", &payload);
    let plan = json!({"schema":"lean-module-shards-v1","source":source,"version":tag,"kind":"compiler","mathlib":"m",
        "targets":{"A":{"key":"a"}},"compiler_dag":{"coherent":true,"units":{key.clone():{"members":["A"],"context":context,"deps":[]}}}});
    let run = |input: &Value, case: &str, ok: bool| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
        if case == "replay" {
            cmd.arg("replay-compiler-plan");
        } else {
            cmd.arg(if input.get("plan").is_some() {
                "publish-compiler-plan"
            } else {
                "publish-compiler-catalog"
            })
            .arg(d.file("req", input.to_string()));
        }
        let result = cmd
            .current_dir(&d.0)
            .env_clear()
            .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
            .env("SOURCE", &source)
            .env("CASE", case)
            .env("GITHUB_REPOSITORY", repo)
            .env("GITHUB_REF", "refs/heads/dev")
            .env("GITHUB_REF_PROTECTED", "true")
            .env(
                "GITHUB_WORKFLOW_REF",
                format!("{repo}/.github/workflows/cache-release-publish.yml@refs/heads/dev"),
            )
            .env("GITHUB_EVENT_NAME", "workflow_dispatch")
            .env(
                "STRATALINT_CACHE_WRITES",
                if case == "denied" { "false" } else { "true" },
            )
            .env("RUNNER_TEMP", &d.0)
            .output()
            .unwrap();
        assert_eq!(result.status.success(), ok, "{case}: {result:?}");
        if ok && input.get("plan").is_some() {
            assert_eq!(result.stdout, fs::read(d.0.join("final")).unwrap());
        } else {
            assert!(result.stdout.is_empty());
        }
    };
    run(&plan, "denied", false);
    run(&plan, "dirty", false);
    let mut changed = plan.clone();
    changed["compiler_dag"]["units"][&key]["deps"] = json!(["absent"]);
    run(&changed, "deps", false);
    changed["compiler_dag"]["units"][&key]["deps"] = json!([]);
    changed["targets"]["A"]["key"] = json!("new");
    run(&changed, "input", false);
    changed["compiler_dag"]["units"] = json!({});
    run(&changed, "empty", true);
    assert!(!d.0.join("writes").exists());
    run(&plan, "interrupted", false);
    run(&plan, "retry", true);
    assert_eq!(
        fs::read_to_string(d.0.join("writes")).unwrap(),
        format!("{} {}\n", digest(&payload), payload.len()).repeat(2)
    );
    let mut full = plan.clone();
    let mut schedule = full
        .as_object_mut()
        .unwrap()
        .remove("compiler_dag")
        .unwrap();
    schedule["modules"] = json!({"A":["p","A.lean",".",[],false,[],false]});
    schedule["files"] = json!({});
    schedule["environment"] = json!(["lean", [], ""]);
    schedule["seeds"] = json!({"rows":{},"owners":{}});
    full["targets"]["A"]["shard"] = json!("A");
    full["shards"] = json!({"A":{"members":["A"]}});
    full["inherited"] = json!({});
    full["source_only"] = json!(false);
    full["capacity"] = json!(1048576);
    full["base_version"] = Value::Null;
    full["mathlib_version"] = json!("v1");
    let mut req = json!({"plan":full,"schedule":schedule,"finished":false,"resumed":false,"sizes":{"A":5},"workers":2,"base":null});
    full["compiler_dag"] = schedule;
    full["source_only"] = json!(true);
    full["lanes"] = json!([["A"]]);
    let fp = digest(&json!([["lean-module-shards-v1", "compiler"], "m", [["A", "a"]]]).to_string());
    let layout = json!({"kind":"compiler","version":tag,"mathlib_version":"v1","base_version":null,
        "partials":{},"capacity":1048576,"groups":{"A":["A"]},"fingerprint":fp});
    let mut release = json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":[]});
    d.file("current", release.to_string());
    for (path, asset, value, id, state) in [
        ("layout", "publication-layout.json", layout, 1, "first"),
        ("final", "compiler-plan-v2.json", full, 2, "second"),
    ] {
        let data = value.to_string();
        d.file(path, &data);
        release["assets"].as_array_mut().unwrap().push(json!({"id":id,"name":asset,"size":data.len(),"digest":format!("sha256:{}",digest(&data)),"state":"uploaded"}));
        d.file(state, release.to_string());
    }
    run(&req, "interrupted", false);
    assert!(!d.0.join("uploads").exists());
    run(&req, "publication-layout.json", false);
    run(&req, "compiler-plan-v2.json", false);
    req["resumed"] = json!(true);
    req["plan"]["source_only"] = json!(true);
    let mut conflict = req.clone();
    conflict["plan"]["capacity"] = json!(2097152);
    run(&conflict, "conflict", false);
    run(&req, "restart", true);
    run(&req, "replay", true);
    assert_eq!(
        fs::read_to_string(d.0.join("uploads")).unwrap(),
        "publication-layout.json\npublication-layout.json\ncompiler-plan-v2.json\ncompiler-plan-v2.json\n"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compiler_worker_snapshot() {
    use std::os::unix::fs::symlink;
    let d = Fixture::new("worker-snapshot");
    d.file("lean-toolchain", "leanprover/lean4:v4.35.0\n");
    d.file(
        "lake-manifest.json",
        json!({"packages":[{"name":"mathlib","rev":"a".repeat(40)}]}).to_string(),
    );
    let source = "tools/lean-inspector/Example.lean";
    let module = json!({"package":"leanInspector","source":source,"build":"lean-inspector/producer","extra_builds":["more"],"shared_builds":["shared"],"conditional_backends":true,"plugin_input":true});
    let req = json!({"plan":{"kind":"compiler","targets":{"Example":{"key":"abc"}}},"modules":{"Example":module,"Unused":{}},"schedule":{"units":{},"seeds":{"owners":{"Example":"old"}},"catalog":null}});
    let run = |cmd: &str, input: &Value, env: &str, ok: bool| {
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .current_dir(&d.0)
            .arg(cmd)
            .arg(d.file("request", input.to_string()))
            .env_clear()
            .env("LEAN_OPTS", env)
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{cmd}: {out:?}");
        if !ok {
            assert!(out.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice(&out.stdout).unwrap()
    };
    let capture = "snapshot-compiler-workers";
    let check = "read-compiler-workers";
    let bare = run(capture, &req, "", true);
    assert_eq!(bare["files"], json!({}));
    assert_eq!(bare["seeds"], req["schedule"]["seeds"]);
    assert_eq!(
        bare["modules"],
        json!({"Example":["leanInspector",source,"lean-inspector/producer",["more"],true,["shared"],true]})
    );
    assert_eq!(run(check, &bare, "", true), json!({"Example":module}));
    run(capture, &req, "-Dfoo", false);
    run(check, &bare, "-Dbar", false);
    for dir in [
        "Meta",
        "build/tools-releases",
        "tools/lean-inspector",
        "tools/lean-inspector-reg",
        "tools/lean-inspector-interface",
    ] {
        fs::create_dir_all(d.0.join(dir)).unwrap();
    }
    let sha = format!("{:x}", Sha256::digest(b"tools"));
    d.file("Meta/tools-release.json", json!({"sha256":sha}).to_string());
    let archive = d.file(&format!("build/tools-releases/{sha}.tar.gz"), "tools");
    let src = d.file(source, "example");
    let config = d.file("tools/lean-inspector-interface/lakefile.lean", "interface");
    d.file("tools/lean-inspector/lakefile.toml", "producer");
    d.file("tools/lean-inspector-reg/lake-manifest.json", "{}");
    let snap = run(capture, &req, "", true);
    assert_eq!(snap["files"].as_object().unwrap().len(), 6);
    assert_eq!(run(check, &snap, "", true), json!({"Example":module}));
    d.file("lean-toolchain", "other");
    run(check, &snap, "", false);
    d.file("lean-toolchain", "leanprover/lean4:v4.35.0");
    d.file(source, "changed");
    run(check, &snap, "", false);
    fs::remove_file(&src).unwrap();
    symlink(d.file("identical", "example"), &src).unwrap();
    run(check, &snap, "", false);
    fs::remove_file(&src).unwrap();
    d.file(source, "example");
    fs::remove_file(config).unwrap();
    run(check, &snap, "", false);
    d.file("tools/lean-inspector-interface/lakefile.lean", "interface");
    fs::write(archive, "wrong").unwrap();
    run(check, &snap, "", false);
    run(capture, &req, "", false);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recover_compiler_candidates() {
    use std::os::unix::fs::PermissionsExt;
    let d = Fixture::new("unit-recovery");
    for (name, script) in [
        (
            "node",
            r#"#!/bin/sh
set -eu
case "$2" in
  compiler-cache-list) cat "$3" > "$4" ;;
  compiler-cache-get) [ "$3" = catalog ]; [ "$CASE" != evicted ] || exit 4; cat checkpoint > "$7" ;;
  *) exit 9 ;;
esac
"#,
        ),
        (
            "gh",
            r#"#!/bin/sh
set -eu
if [ "$2" = graphql ]; then
    echo '{"data":{"repository":{"refs":{"nodes":[],"pageInfo":{"hasNextPage":false}}}}}'
    exit 0
fi
case "$3" in
  */git/matching-refs/*) printf '[{"ref":"refs/tags/%s-part-10000000"}]' "$TAG" ;;
  */releases/tags/*-part-10000000) cat overflow ;;
  */releases/tags/*) printf '{"tag_name":"%s","assets":[],"draft":false,"prerelease":false}' "$TAG" ;;
  */releases/assets/19) cat checkpoint ;;
  *) exit 9 ;;
esac
"#,
        ),
    ] {
        let path = d.file(name, script);
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let digest = |v: Value| format!("{:x}", Sha256::digest(v.to_string().as_bytes()));
    let tag = format!("lean-modules-{}", "a".repeat(40));
    let overflow = format!("{tag}-part-10000000");
    let context = "b".repeat(64);
    let first = digest(json!(["lean-compiler-unit-v3", "m", [["A", "a"]], context]));
    let second = digest(json!(["lean-compiler-unit-v3", "m", [["B", "b"]], context]));
    let a = digest(json!(["lean-compiler-checkpoint-v3", first, []]));
    let sha = "c".repeat(64);
    let b = digest(json!([
        "lean-compiler-checkpoint-v3",
        second,
        [[first, a, sha]]
    ]));
    let checkpoint = json!({"format":"compiler-checkpoints-v3","mathlib":"m","units":{
        first.clone():{"inputs":{"A":"a"},"context":context,"deps":[]},
        second.clone():{"inputs":{"B":"b"},"context":context,"deps":[first]}}});
    let mut request = json!({"plan":{"kind":"compiler","targets":{"A":{"key":"a"},"B":{"key":"b"}},"version":tag,"mathlib":"m","source_only":true},
        "schedule":{"units":{"one":{"members":["A","B"]}},"seeds":{"owners":{"B":"old/b"},"rows":{"old/b":{"sha256":sha}}}}});
    let run = |req: &Value, case: &str, ok: bool| {
        let mut cp = checkpoint.clone();
        if case == "invalid" {
            cp["units"][&first]["context"] = json!("changed");
        }
        let mut payload = cp.to_string();
        if case == "duplicate" {
            payload = payload.replace(r#""A":"a""#, r#""A":"wrong","A":"a""#);
        }
        let id = format!("{:x}", Sha256::digest(payload.as_bytes()));
        let size = payload.len();
        if case == "corrupt" {
            payload = payload.replace("\"m\"", "\"n\"");
        }
        d.file("checkpoint", payload);
        d.file(
            "catalog",
            json!([{"id":id,"sha256":id,"bytes":size}]).to_string(),
        );
        let first_row =
            json!({"id":a,"bytes":10,"sha256":if case=="changed"{"d".repeat(64)}else{sha.clone()}});
        let second_row = json!({"id":b,"bytes":20,"sha256":sha});
        let cache = match case {
            "release" => json!([]),
            "missing" => json!([second_row]),
            _ => json!([first_row, second_row]),
        };
        d.file("unit", cache.to_string());
        let assets = if case == "release" {
            json!([
            {"id":19,"name":format!("compiler-units-{id}.json"),"digest":format!("sha256:{id}"),"size":size,"state":"uploaded"},
            {"name":format!("compiler-unit-{a}.tar.gz"),"digest":format!("sha256:{sha}"),"size":10,"state":"uploaded"},
            {"name":format!("compiler-unit-{b}.tar.gz"),"digest":format!("sha256:{sha}"),"size":20,"state":"uploaded"}])
        } else {
            json!([])
        };
        d.file(
            "overflow",
            json!({"tag_name":overflow,"draft":false,"prerelease":false,"assets":assets})
                .to_string(),
        );
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .current_dir(&d.0)
            .arg("recover-compiler-candidates")
            .arg(d.file("request", req.to_string()))
            .env_clear()
            .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
            .env("TAG", &tag)
            .env("CASE", case)
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{case}: {out:?}");
        if !ok {
            assert!(out.stdout.is_empty());
            return Value::Null;
        }
        let value: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(value["units"], req["schedule"]["units"]);
        value["seeds"].clone()
    };
    for (case, owner) in [("cache", "actions-cache"), ("release", overflow.as_str())] {
        let seeds = run(&request, case, true);
        assert_eq!(seeds["fallbacks"]["B"], "old/b");
        let address = format!("{owner}/compiler-unit-{second}.tar.gz");
        assert_eq!(seeds["owners"]["B"], address);
        assert_eq!(seeds["rows"][address]["cache_id"], b);
    }
    for case in ["evicted", "missing", "changed"] {
        let seeds = run(&request, case, true);
        assert_eq!(seeds["owners"]["B"], "old/b");
        assert!(seeds["fallbacks"].is_null());
    }
    for case in ["invalid", "corrupt", "duplicate"] {
        run(&request, case, false);
    }
    request["plan"]["targets"]["A"]["key"] = json!("new");
    let seeds = run(&request, "cache", true);
    assert!(seeds["owners"]["A"].is_null());
    assert_eq!(seeds["fallbacks"]["B"], "old/b");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn schedule_compiler_units() {
    use base64::{Engine, engine::general_purpose::STANDARD};
    use std::io::Read;
    let dir = Fixture::new("compiler-schedule");
    let run = |graph: Value,
               cold: Value,
               basis: Value,
               foundation: Value,
               workers: usize,
               success: bool| {
        let mut targets = json!({});
        let mut modules = json!({});
        for n in graph.as_object().unwrap().keys() {
            targets[n] = json!({"key":n});
            modules[n] = json!({"extra_builds":[]});
        }
        let request = json!({"selection":{"plan":{"kind":"compiler","targets":targets,"mathlib":"m"},
            "graph":graph,"seeds":{"owners":{},"rows":{}},"cold":cold,"basis":basis,"foundation":foundation},
            "modules":modules,"workers":workers});
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .arg("schedule-compiler-units")
            .arg(dir.file("request", request.to_string()))
            .env_clear()
            .output()
            .unwrap();
        assert_eq!(out.status.success(), success, "{out:?}");
        if !success {
            assert!(out.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    let graph = json!({"A":[],"B":["A"],"C":["A"],"D":["A","B","W"],"W":["C"]});
    let cold = json!(["A", "B", "C", "D"]);
    let result = run(graph.clone(), cold.clone(), json!([]), json!([]), 2, true);
    let units = result["units"].as_object().unwrap();
    assert_eq!(units.len(), 4);
    let unit = |name: &str| {
        units
            .values()
            .find(|u| u["members"] == json!([name]))
            .unwrap()
    };
    assert_eq!(unit("A")["rank"], 3);
    assert_eq!(unit("D")["deps"].as_array().unwrap().len(), 2);
    assert_eq!(unit("D")["deps"], unit("A")["next"]);
    let compressed = STANDARD
        .decode(unit("D")["restore"].as_str().unwrap())
        .unwrap();
    let mut bytes = Vec::new();
    flate2::read::ZlibDecoder::new(compressed.as_slice())
        .read_to_end(&mut bytes)
        .unwrap();
    assert_eq!(bytes, vec![0b10111]);
    assert_eq!(result["catalog"]["format"], "compiler-checkpoints-v3");
    let grouped = run(
        graph.clone(),
        cold.clone(),
        json!(["B", "C"]),
        json!(["A", "B", "C"]),
        2,
        true,
    );
    assert!(
        grouped["units"]
            .as_object()
            .unwrap()
            .values()
            .any(|u| u["members"] == json!(["A", "B", "C"]))
    );
    run(graph.clone(), cold.clone(), json!([]), json!([]), 0, false);
    run(
        json!({"A":["B"],"B":["A"]}),
        json!(["A", "B"]),
        json!([]),
        json!([]),
        2,
        false,
    );
    let empty = run(graph, json!([]), json!([]), json!([]), 1, true);
    assert_eq!(empty["units"], json!({}));
    let names: Vec<_> = (0..33).map(|i| format!("M{i:02}")).collect();
    let mut frontier = json!({});
    for name in &names {
        frontier[name] = json!([]);
    }
    let wide = run(frontier, json!(names), json!([]), json!([]), 1, true);
    let mut sizes: Vec<_> = wide["units"]
        .as_object()
        .unwrap()
        .values()
        .map(|u| u["members"].as_array().unwrap().len())
        .collect();
    sizes.sort();
    assert_eq!(sizes, [16, 17]);
    let mut chain = json!({});
    let names: Vec<_> = (0..66).map(|i| format!("M{i}")).collect();
    for (i, name) in names.iter().enumerate() {
        chain[name] = if i == 0 {
            json!([])
        } else {
            json!([names[i - 1]])
        };
    }
    let long = run(chain, json!(names), json!([]), json!([]), 1, true);
    let tail = long["units"]
        .as_object()
        .unwrap()
        .values()
        .find(|u| u["rank"] == 1)
        .unwrap();
    assert_eq!(tail["restore"], "eAH7/x8M5jMDACsgB5w=");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn select_compiler_inputs() {
    use std::os::unix::fs::PermissionsExt;
    let d = Fixture::new("compiler-selection");
    let gh = d.file(
        "gh",
        r#"#!/bin/sh
set -eu
case "$3" in
  */releases/tags/*) echo catalog >> requests; cat catalog ;;
  */releases/assets/17) cat archive ;;
  *) exit 11 ;;
esac
"#,
    );
    fs::set_permissions(gh, fs::Permissions::from_mode(0o755)).unwrap();
    let source = "a".repeat(40);
    let tag = format!("lean-modules-{source}");
    let encoder = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::fast());
    let bytes = tar::Builder::new(encoder)
        .into_inner()
        .unwrap()
        .finish()
        .unwrap();
    let digest = format!("{:x}", Sha256::digest(&bytes));
    d.file("archive", &bytes);
    d.file("catalog",json!({"tag_name":tag,"draft":false,"prerelease":false,
        "assets":[{"id":17,"name":"A.tar.gz","state":"uploaded","size":bytes.len(),"digest":format!("sha256:{digest}")}]}).to_string());
    let targets = json!({"A":{"key":"a","shard":"S","deps":[]},"B":{"key":"b","shard":"S","deps":["A"]},
       "C":{"key":"c","shard":"S","deps":["B"]},"D":{"key":"d","shard":"S","deps":[]}});
    let row = json!({"version":tag,"asset":"A.tar.gz","bytes":bytes.len(),"sha256":digest,"members":["A","B","C","D"]});
    let mut req = json!({"plan":{"kind":"compiler","mathlib":"m","targets":targets,"inherited":{"S":row}},
        "base":{"kind":"compiler","schema":"lean-module-shards-v1","mathlib":"m","source":source,
            "version":tag,"compiler_imports_verified":1,"targets":targets,"shards":{"S":row}},
        "modules":{"A":{"build":"."},"B":{"build":"."},"C":{"build":"."},"D":{"build":".","plugin_input":true}}});
    let run = |request: &Value, ok: bool| {
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .arg("select-compiler-inputs")
            .arg(d.file("request", request.to_string()))
            .env_clear()
            .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
            .current_dir(&d.0)
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{out:?}");
        if !ok {
            assert!(out.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    let warm = run(&req, true);
    assert_eq!(warm["cold"], json!([]));
    assert_eq!(warm["plan"]["inherited"]["S"], row);
    assert_eq!(warm["seeds"]["owners"]["C"], format!("{tag}/A.tar.gz"));
    req["plan"]["inherited"] = json!({});
    req["plan"]["targets"]["A"]["key"] = json!("new");
    req["plan"]["targets"]["D"]["key"] = json!("new-plugin");
    let stale = run(&req, true);
    assert_eq!(stale["cold"], json!(["A", "B", "C", "D"]));
    assert!(stale["seeds"]["owners"]["A"].is_string());
    assert!(stale["seeds"]["owners"]["D"].is_null());
    req["plan"]["targets"] = targets.clone();
    req["base"]
        .as_object_mut()
        .unwrap()
        .remove("compiler_imports_verified");
    d.file("requests", "");
    let unavailable = run(&req, true);
    assert_eq!(
        fs::read_to_string(d.0.join("requests")).unwrap(),
        "catalog\n"
    );
    assert_eq!(unavailable["seeds"]["owners"], json!({}));
    assert_eq!(unavailable["cold"], json!(["A", "B", "C", "D"]));
    d.file("archive", vec![0u8; bytes.len()]);
    run(&req, false);
    let record = json!({"parts":["0000000000000001"],"imports":[],"native":false});
    req["base"]["shards"]["S"]["compiler_evidence"] =
        json!({"archive":digest,"modules":{"A":record,"B":record,"C":record,"D":record}});
    let embedded = run(&req, true);
    assert_eq!(embedded["cold"], json!(["B", "C"]));
    req["plan"]["targets"]["A"]["deps"] = json!(["C"]);
    run(&req, false);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn read_compiler_archive() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Fixture::new("archive-imports");
    let lean = dir.file(
        "lean",
        r#"#!/bin/sh
set -eu
[ "$1" = --run ] && [ -s "$2" ] || exit 8
read -r input || [ -n "$input" ]
case "$input" in *localTraces*) ;; *) exit 9;; esac
printf '%s\n' "$HASH" "$TRACE"
"#,
    );
    fs::set_permissions(lean, fs::Permissions::from_mode(0o755)).unwrap();
    let hash = "0000000000000001";
    let nil = "00000000000006bb";
    let trace = json!({"synthetic":false,"schemaVersion":"2025-09-10",
        "outputs":{"m":false,"o":["0000000000000001.olean"]},
        "inputs":[["deps",[["imports",[["B transitive imports (legacy)",nil],["B:importAllArts",hash]]]]],["libs",nil]]});
    let run = |case: &str, ok: bool| {
        let enc = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::fast());
        let mut tar = tar::Builder::new(enc);
        let mut add = |suffix: &str, data: &[u8]| {
            let mut h = tar::Header::new_gnu();
            if case == "link" && suffix == "trace" {
                h.set_entry_type(tar::EntryType::Symlink);
            }
            h.set_size(data.len() as u64);
            h.set_cksum();
            tar.append_data(&mut h, format!("pkg/lib/lean/A/Example.{suffix}"), data)
                .unwrap();
        };
        add("trace", trace.to_string().as_bytes());
        if case == "duplicate" {
            add("trace", b"{}");
        }
        if case != "missing" {
            add("olean", b"data");
        }
        add(
            "olean.hash",
            if case == "sidecar" {
                b"0000000000000001\n"
            } else {
                hash.as_bytes()
            },
        );
        let bytes = tar.into_inner().unwrap().finish().unwrap();
        let sha = format!("{:x}", Sha256::digest(&bytes));
        let mut req = json!({"archive":dir.file("archive",&bytes),"sha256":sha,"members":["A.Example","Missing"],
            "modules":{"A.Example":{"build":"pkg","plugin_input":case=="plugin"},"Missing":{"build":"."}}});
        if case == "digest" {
            req["sha256"] = json!("0".repeat(64));
        }
        if case == "foreign" {
            req["members"] = json!(["A.Example"]);
        }
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .arg("read-compiler-archive")
            .arg(dir.file("request", req.to_string()))
            .env_clear()
            .env("PATH", &dir.0)
            .env("TMPDIR", &dir.0)
            .env("HASH", if case == "bytes" { nil } else { hash })
            .env("TRACE", if case == "trace" { "invalid" } else { "valid" })
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{case}: {out:?}");
        if !ok {
            assert!(out.stdout.is_empty());
            return;
        }
        let evidence: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(evidence["archive"], sha);
        assert_eq!(evidence["modules"].get("Missing"), Some(&Value::Null));
        let row = &evidence["modules"]["A.Example"];
        if matches!(case, "ok" | "plugin") {
            assert_eq!(
                row,
                &json!({"parts":[hash],"imports":[["B","legacy",nil,hash]],"native":case=="plugin"})
            );
        } else {
            assert!(row.is_null());
        }
    };
    for case in ["ok", "plugin", "missing", "sidecar", "trace", "bytes"] {
        run(case, true);
    }
    for case in ["duplicate", "link", "digest", "foreign"] {
        run(case, false);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn classify_compiler_imports() {
    let dir = Fixture::new("compiler-imports");
    let nil = "00000000000006bb";
    let public = "d636c7f9afd7b5da";
    let all = "762e33ecd399e114";
    let old = json!(["0000000000000001"]);
    let modern = json!([
        "0000000000000001",
        "0000000000000002",
        "0000000000000003",
        "0000000000000004",
        "0000000000000005"
    ]);
    let mut req = json!({
        "graph":{"A":[],"B":["A"],"C":["A"],"D":["A"],"E":["A"],"F":[],"G":["B"],"H":["A","F"],"I":[]},
        "records":{
            "A":{"parts":modern,"imports":[],"native":false},
            "B":{"parts":modern,"imports":[["A","public",nil,public]],"native":false},
            "C":{"parts":modern,"imports":[["A","all",nil,all]],"native":false},
            "D":{"parts":modern,"imports":[["A","all",public,all]],"native":true},
            "E":{"parts":old,"imports":[["A","legacy",nil,all]],"native":false},
            "F":null,
            "G":{"parts":modern,"imports":[["B","public",nil,public]],"native":false},
            "H":{"parts":modern,"imports":[["F","public",nil,public],["A","all",nil,public]],"native":false},
            "I":{"parts":modern,"imports":[],"native":true}
        }
    });
    let run = |req: &Value| {
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .arg("classify-compiler-imports")
            .arg(dir.file("imports.json", req.to_string()))
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    assert_eq!(
        run(&req),
        json!({"mismatch":["D","H"],"unknown":["F","G","I"]})
    );
    req["records"]["C"]["imports"][0][1] = json!({"all":null});
    assert_eq!(run(&req)["unknown"], json!(["C", "F", "G", "I"]));
    req["records"]["C"]["imports"][0][1] = json!("all");
    req["records"]["C"]["native"] = json!(1);
    req["records"]["E"]["imports"][0][1] = json!("all");
    req["records"]["B"]["imports"] = json!([]);
    req["records"]["I"]["parts"][0] = json!("FFFFFFFFFFFFFFFF");
    assert_eq!(
        run(&req),
        json!({"mismatch":["D","H"],"unknown":["B","C","E","F","I"]})
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn recover_compiler_groups() {
    use std::os::unix::fs::PermissionsExt;
    let d = Fixture::new("compiler-layout");
    let source = "a".repeat(40);
    let version = format!("lean-modules-{source}");
    let gh=d.file("gh", r#"#!/bin/sh
set -eu
[ "$1" = api ]
if [ "$2" = graphql ]; then
    [ "$CASE" != resumed ] || exit 11
    echo '{"data":{"repository":{"refs":{"nodes":[],"pageInfo":{"hasNextPage":false}}}}}'
    exit 0
fi
case "$3" in
  */git/ref/tags/*) printf '{"ref":"refs/tags/%s","object":{"type":"commit","sha":"%s"}}' "${3##*/}" "$SOURCE" ;;
  */git/matching-refs/tags/*-part-) echo '[]' ;;
  */releases/tags/*) cat catalog ;;
  */releases/assets/*) cat "${3##*/}" ;;
  *) exit 8 ;;
esac
"#);
    fs::set_permissions(gh, fs::Permissions::from_mode(0o755)).unwrap();
    let request = |n: usize| {
        let mut targets = json!({});
        for i in 0..n {
            targets[format!("A.M{i:03}")] = json!({"key":format!("k{i}"),"deps":[]});
        }
        json!({"source":source,"mathlib":"m","mathlib_version":"v1","capacity":1_000_000_000,"targets":targets})
    };
    let run = |req: &Value, assets: Value, case: &str, ok: bool| {
        d.file(
            "catalog",
            json!({"tag_name":version,"draft":false,"prerelease":false,"assets":assets})
                .to_string(),
        );
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .current_dir(&d.0)
            .arg("recover-compiler-groups")
            .arg(d.file("input", req.to_string()))
            .env_clear()
            .env("SOURCE", &source)
            .env("CASE", case)
            .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{case} {out:?}");
        if !ok {
            assert!(out.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    for (count, groups) in [(0, 0), (250, 1), (251, 2), (501, 252)] {
        let result = run(&request(count), json!([]), "cold", true);
        let plan = &result["plan"];
        let shards = plan["shards"].as_object().unwrap();
        assert_eq!(shards.len(), groups);
        assert_eq!(plan["targets"].as_object().unwrap().len(), count);
        for (owner, row) in shards {
            let members = row["members"].as_array().unwrap();
            assert!(members.len() <= 250);
            for name in members {
                assert_eq!(plan["targets"][name.as_str().unwrap()]["shard"], *owner);
            }
        }
    }
    let req = request(251);
    let mut historical = request(2);
    historical["base"] = json!({
        "schema":"lean-module-shards-v1","version":version,"source":source,
        "mathlib":"m","targets":{"A.M000":{"key":"mixed","compiler_input":"k0","shard":"A"}},
        "shards":{"A":{"members":["A.M000"],"bytes":12}}
    });
    let restored = run(&historical, json!([]), "historical", true);
    assert_eq!(restored["plan"]["historical_index"], true);
    assert_eq!(restored["plan"]["inherited"], historical["base"]["shards"]);
    assert_eq!(restored["plan"]["targets"], historical["base"]["targets"]);
    assert_eq!(restored["plan"]["lanes"], json!([]));
    historical["base"]["targets"]["A.M000"]["compiler_input"] = json!("changed");
    run(&historical, json!([]), "conflicting-input", false);
    let data: Vec<_> = (0..251)
        .map(|i| json!([format!("A.M{i:03}"), format!("k{i}")]))
        .collect();
    let fingerprint = |data: &[Value]| {
        format!(
            "{:x}",
            Sha256::digest(
                json!([["lean-module-shards-v1", "compiler"], "m", data])
                    .to_string()
                    .as_bytes()
            )
        )
    };
    let fp = fingerprint(&data);
    let receipt = |name: &str, hash: &str| json!({"name":format!("v1-{name}.tar.gz"),"label":hash,"state":"uploaded","size":80,"digest":format!("sha256:{}","1".repeat(64))});
    let warm = run(&req, json!([receipt("A", &fp)]), "warm", true);
    assert_eq!(
        warm["plan"]["inherited"]["A"]["members"]
            .as_array()
            .unwrap()
            .len(),
        251
    );
    let asset = |id: u64, name: &str, obj: Value| {
        let bytes = obj.to_string();
        d.file(&id.to_string(), &bytes);
        json!({"id":id,"name":name,"state":"uploaded","size":bytes.len(),"digest":format!("sha256:{:x}",Sha256::digest(bytes.as_bytes()))})
    };
    let members: Vec<_> = data.iter().map(|r| r[0].clone()).collect();
    let layout = json!({"kind":"compiler","version":version,"mathlib_version":"v1","capacity":100,
        "base_version":null,"partials":{},"groups":{"A":members},"fingerprint":fp});
    let resumed = run(
        &req,
        json!([asset(1, "publication-layout.json", layout.clone())]),
        "resumed",
        true,
    );
    assert_eq!(resumed["plan"]["capacity"], 100);
    assert_eq!(resumed["plan"]["shards"].as_object().unwrap().len(), 1);
    let mut bad = layout.clone();
    bad["groups"]["A"][0] = json!("A.M001");
    run(
        &req,
        json!([asset(1, "publication-layout.json", bad)]),
        "duplicate",
        false,
    );
    let child = fingerprint(&data[1..]);
    let split =
        json!({"group":"A","fingerprint":child,"layout":{"A":&members[2..],"A.M001":[members[1]]}});
    let second = run(
        &req,
        json!([
            asset(2, &format!("split-{child}.json"), split.clone()),
            receipt("A.M001", &fingerprint(&data[1..2]))
        ]),
        "measured",
        true,
    );
    assert_eq!(second["plan"]["shards"].as_object().unwrap().len(), 3);
    assert_eq!(second["plan"]["targets"]["A.M001"]["shard"], "A.M001");
    assert_eq!(
        second["plan"]["inherited"]["A.M001"]["members"],
        json!(["A.M001"])
    );
    let mut wrong = split;
    wrong["layout"]["A.M001"] = json!(["A.M000"]);
    run(
        &req,
        json!([asset(2, &format!("split-{child}.json"), wrong)]),
        "changed",
        false,
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compose_report_matrix() {
    let d = Fixture::new("report-matrix");
    let source = "a".repeat(40);
    let version = format!("lean-modules-{source}");
    let mut request = json!({
        "source":source,"capacity":1024,"workers":2,"mathlib":"m","mathlib_version":"v1",
        "targets":{"One":{"deps":[],"key":"r1","compiler_input":"c1","report_inputs":["One"]},
                   "Two":{"deps":[],"key":"r2","compiler_input":"c2","report_inputs":["Two"]}},
        "compiler_index":{"source":source,"version":version,"mathlib":"m","kind":"compiler","schema":"lean-module-shards-v1",
        "targets":{"One":{"key":"c1","shard":"A"},"Two":{"key":"c2","shard":"B"}},
        "shards":{"A":{"key":"ac","members":["One"]},"B":{"key":"bc","members":["Two"]}}}
    });
    let run = |req: &Value, ok: bool| {
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .current_dir(&d.0)
            .arg("report-publication-plan")
            .arg(d.file("request", req.to_string()))
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{out:?}");
        if !ok {
            assert!(out.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice(&out.stdout).unwrap()
    };
    let cold = run(&request, true);
    assert_eq!(cold["plan"]["lanes"], json!([["A"], ["B"]]));
    assert_eq!(cold["plan"]["targets"]["One"]["shard"], "A");
    assert_eq!(cold["layout"]["groups"], json!({"A":["One"],"B":["Two"]}));
    let mut partial = cold["plan"]["shards"]["A"].clone();
    partial["bytes"] = json!(4000);
    partial["version"] = cold["plan"]["version"].clone();
    partial["sha256"] = json!("b".repeat(64));
    request["partials"] = json!({"A":partial});
    let mixed = run(&request, true);
    assert_eq!(mixed["plan"]["lanes"], json!([["B"]]));
    assert_eq!(mixed["layout"]["partials"]["A"], partial);
    request["partials"] = json!({});
    request["checkpoint"] = mixed["layout"].clone();
    request["capacity"] = json!(2048);
    let unconfirmed = run(&request, true);
    assert_eq!(unconfirmed["plan"]["lanes"], cold["plan"]["lanes"]);
    request["confirmed"] = json!({"A":partial});
    let resumed = run(&request, true);
    assert_eq!(resumed["plan"], mixed["plan"]);
    assert!(resumed["layout"].is_null());
    request["confirmed"]["A"]["sha256"] = json!("c".repeat(64));
    assert_eq!(run(&request, true)["plan"]["lanes"], cold["plan"]["lanes"]);
    request["checkpoint"]["fingerprint"] = json!("invalid");
    run(&request, false);
    request["checkpoint"] = Value::Null;
    request["workers"] = json!(257);
    run(&request, false);
    request["workers"] = json!(256);
    let mut base = cold["plan"].clone();
    for group in ["A", "B"] {
        base["shards"][group]["bytes"] = json!(8);
        base["shards"][group]["version"] = base["version"].clone();
        base["shards"][group]["sha256"] = json!("d".repeat(64));
    }
    request["base"] = base.clone();
    request["confirmed"] = base["shards"].clone();
    let finished = run(&request, true);
    assert_eq!(finished["plan"]["lanes"], json!([]));
    assert!(finished["layout"].is_null());
    assert!(!d.0.join("compiler-plan-v2.json").exists());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn read_published_report_pair() {
    use std::os::unix::fs::PermissionsExt;
    let d = Fixture::new("published-report-pair");
    let source = "b".repeat(40);
    let version = format!("lean-modules-{source}");
    let companion = format!("{version}-report");
    let mathlib = "c".repeat(40);
    let input = "d".repeat(64);
    let key = "e".repeat(64);
    let fingerprint = format!(
        "{:x}",
        Sha256::digest(
            json!([["lean-module-shards-v1", "report"], mathlib, [["A", key]]])
                .to_string()
                .as_bytes()
        )
    );
    let gh = d.file(
        "gh",
        r#"#!/bin/sh
set -eu
case "$3" in
    */git/ref/tags/"$TAG") cat compiler-ref ;;
    */git/ref/tags/"$TAG"-report) cat report-ref ;;
    */releases/tags/"$TAG") cat compiler-catalog ;;
    */releases/tags/"$TAG"-report)
        if [ "$CASE" = absent ]; then echo '(HTTP 404)' >&2; exit 1; fi
        cat report-catalog ;;
    */releases/assets/12) cat compiler ;;
    */releases/assets/13) cat report ;;
    *) echo "unexpected request" >&2; exit 71 ;;
esac
"#,
    );
    fs::set_permissions(gh, fs::Permissions::from_mode(0o755)).unwrap();
    for case in [
        "valid",
        "combined",
        "absent",
        "version",
        "mathlib",
        "input",
        "group",
        "key",
        "asset",
        "kind",
        "members",
        "fingerprint",
        "extra",
        "duplicate",
    ] {
        let mut compiler = json!({"schema":"lean-module-shards-v1","version":version,"kind":"compiler","source":source,
            "mathlib":mathlib,"targets":{"A":{"key":input,"shard":"x"}},"shards":{"x":{"key":"x.tar.gz","members":["A"]}}});
        let mut report = json!({"schema":"lean-module-shards-v1","kind":"report","version":companion,
            "source":source,"mathlib":mathlib,"compiler_version":version,
            "targets":{"A":{"key":key,"compiler_input":input,"shard":"x"}},
            "shards":{"x":{"key":"x.tar.gz-report","asset":"x.tar.gz-report","artifact_kind":"report",
                "members":["A"],"fingerprint":fingerprint}}});
        match case {
            "combined" => {
                compiler.as_object_mut().unwrap().remove("kind");
                compiler["targets"]["A"]["compiler_input"] = json!(input);
                compiler["targets"]["A"]["key"] = json!(key);
            }
            "version" => report["compiler_version"] = json!("wrong"),
            "mathlib" => report["mathlib"] = json!("wrong"),
            "input" => report["targets"]["A"]["compiler_input"] = json!("wrong"),
            "group" => report["targets"]["A"]["shard"] = json!("other"),
            "key" | "asset" | "fingerprint" => report["shards"]["x"][case] = json!("wrong"),
            "kind" => report["shards"]["x"]["artifact_kind"] = json!("combined"),
            "members" => report["shards"]["x"]["members"] = json!(["A", "B"]),
            "extra" => report["shards"]["other"] = report["shards"]["x"].clone(),
            "duplicate" => compiler["shards"]["x"]["members"] = json!(["A", "A"]),
            _ => {}
        }
        for (kind, tag, index, id) in [
            ("compiler", &version, &compiler, 12),
            ("report", &companion, &report, 13),
        ] {
            let bytes = index.to_string();
            d.file(kind, &bytes);
            d.file(
                &format!("{kind}-ref"),
                json!({"ref":format!("refs/tags/{tag}"),"object":{"type":"commit","sha":source}})
                    .to_string(),
            );
            d.file(&format!("{kind}-catalog"),json!({"tag_name":tag,"draft":false,"prerelease":false,
                "assets":[{"name":"index.json","id":id,"state":"uploaded","label":format!("verified-{kind}-index"),"size":bytes.len(),
                "digest":format!("sha256:{:x}",Sha256::digest(bytes.as_bytes()))}]}).to_string());
        }
        let out = Command::new(
            std::env::var_os("STAGED_PUBLICATION_BINARY")
                .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into()),
        )
        .current_dir(&d.0)
        .env_clear()
        .env("TAG", &version)
        .env("CASE", case)
        .env("PATH", format!("{}:/usr/bin:/bin", d.0.display()))
        .args(["read-published-report-pair", &version])
        .output()
        .unwrap();
        let expected = match case {
            "valid" | "combined" => 0,
            "absent" => 2,
            _ => 1,
        };
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(expected), "{case} {err}");
        assert!(!err.contains("unexpected request"));
        if expected == 0 {
            assert_eq!(
                serde_json::from_slice::<Value>(&out.stdout).unwrap(),
                report
            );
        } else {
            assert!(out.stdout.is_empty());
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn bind_report_shards_to_compiler() {
    let d = Fixture::new("report-binding");
    let source = "a".repeat(40);
    let tag = format!("lean-modules-{source}");
    let index = json!({"schema":"lean-module-shards-v1","kind":"compiler","source":source,
        "mathlib":"math","version":tag,"targets":{
        "A":{"shard":"first","key":"old","compiler_input":"a"},
        "B":{"shard":"first","key":"b"},"C":{"shard":"spare","key":"c"}},
        "shards":{"first":{"members":["A","B","D"],"key":"compiled"},"spare":{"members":["C"],"key":"unused"}}});
    let req = json!({"kind":"report","source":source,"mathlib":"math","mathlib_version":"v1",
        "workers":2,"capacity":12,"targets":{"A":{"key":"alpha","compiler_input":"a"},
        "B":{"key":"beta","compiler_input":"b"}},"compiler_index":index});
    let run = |request: &Value, ok: bool| {
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .arg("plan-report-shards")
            .arg(d.file("input", request.to_string()))
            .output()
            .unwrap();
        assert_eq!(result.status.success(), ok, "{result:?}");
        if !ok {
            assert!(result.stdout.is_empty());
            return;
        }
        let out: Value = serde_json::from_slice(&result.stdout).unwrap();
        assert_eq!(out["compiler_version"], tag);
        assert_eq!(out["shards"].as_object().unwrap().len(), 1);
        assert_eq!(out["shards"]["first"]["members"], json!(["A", "B"]));
        assert_eq!(out["shards"]["first"]["key"], "compiled-report");
        assert_eq!(out["lanes"], json!([["first"]]));
    };
    run(&req, true);
    let mut legacy = req.clone();
    legacy["compiler_index"]
        .as_object_mut()
        .unwrap()
        .remove("kind");
    legacy["groups"] = json!({"first":["A","B"]});
    run(&legacy, true);
    for (path, value) in [
        ("/kind", json!("compiler")),
        ("/compiler_index/kind", json!("report")),
        ("/compiler_index/schema", json!("other")),
        ("/compiler_index/source", json!("b".repeat(40))),
        ("/compiler_index/mathlib", json!("different")),
        ("/compiler_index/version", json!(format!("{tag}-report"))),
        ("/targets/A/compiler_input", json!("old")),
        ("/targets/B/compiler_input", Value::Null),
        ("/compiler_index/targets/A/shard", json!("spare")),
        ("/compiler_index/targets/B/key", json!("wrong")),
        ("/compiler_index/shards/first/members", json!(["A"])),
        ("/compiler_index/shards/first/key", Value::Null),
        ("/compiler_index/shards/spare/members", json!(["A", "C"])),
    ] {
        let mut bad = req.clone();
        *bad.pointer_mut(path).unwrap() = value;
        run(&bad, false);
    }
    for (key, value) in [
        ("groups", json!({"first":["B","A"]})),
        ("compiler_keys", json!({"first":"override"})),
    ] {
        let mut bad = req.clone();
        bad[key] = value;
        run(&bad, false);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn plan_shards_and_assign_workers() {
    let dir = Fixture::new("shard-plan");
    let run = |input: &Value, ok: bool| {
        let file = dir.file("request", input.to_string());
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .arg("plan-module-shards")
            .arg(file)
            .output()
            .unwrap();
        assert_eq!(
            result.status.success(),
            ok,
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        if ok {
            serde_json::from_slice::<Value>(&result.stdout).unwrap()
        } else {
            assert!(result.stdout.is_empty());
            Value::Null
        }
    };
    let input = json!({"kind":"compiler","capacity":10,"workers":2,"mathlib":"rev","mathlib_version":"v1",
        "targets":{"A":{"key":"a"},"A.B":{"key":"b"},"A.C":{"key":"c"},"A.D.E":{"key":"d"},"Z":{"key":"z"}},
        "legacy":{"targets":{"A":{"bytes":3},"A.B":{"bytes":1},"Z":{"bytes":12}}},
        "previous":{"A":{"members":["A.B","A.C"],"bytes":16},
                    "A.D":{"members":["A.D.E"],"bytes":9,"module_sizes":{"A.D.E":4}}},
        "confirmed":["A.D"]});
    let result = run(&input, true);
    assert_eq!(
        result["sizes"],
        json!({"A":3,"A.B":8,"A.C":8,"A.D.E":4,"Z":12})
    );
    assert_eq!(result["lanes"], json!([["Z", "A"], ["A.B", "A.C"]]));
    assert_eq!(result["shards"]["A.D"]["members"], json!(["A.D.E"]));
    assert_eq!(result["shards"]["A.B"]["key"], "v1-A.B.tar.gz");
    assert_eq!(
        result["shards"]["Z"]["fingerprint"],
        format!(
            "{:x}",
            Sha256::digest(
                serde_json::to_vec(&json!([
                    ["lean-module-shards-v1", "compiler"],
                    "rev",
                    [["Z", "z"]]
                ]))
                .unwrap()
            )
        )
    );
    let mut exact = input.clone();
    exact["capacity"] = json!(11);
    assert_eq!(
        run(&exact, true)["shards"]["A"]["members"],
        json!(["A", "A.C"])
    );
    let mut report = input.clone();
    report["kind"] = json!("report");
    report["groups"] = json!({"R":["Z","A.D.E","A.C","A.B","A"]});
    report["compiler_keys"] = json!({"R":"compiled"});
    report["confirmed"] = json!(["R"]);
    let out = run(&report, true);
    assert_eq!(out["shards"]["R"]["asset"], "compiled-report");
    assert_eq!(out["lanes"], json!([]));
    for (field, value) in [
        ("capacity", json!(0)),
        ("workers", json!(0)),
        ("groups", json!({"x":["Z","Z"]})),
        ("confirmed", json!(["missing"])),
        ("mathlib_version", json!("x".repeat(512))),
        ("targets", json!({"A..B":{"key":"x"}})),
    ] {
        let mut bad = input.clone();
        bad[field] = value;
        run(&bad, false);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn replay_saved_compiler_plan() {
    use std::os::unix::fs::PermissionsExt;
    let source = "a".repeat(40);
    let tag = format!("lean-modules-{source}");
    let repo = "the-omega-institute/trureturing";
    for (case, code) in [
        ("work", 0),
        ("empty", 0),
        ("absent", 3),
        ("no-asset", 3),
        ("starter", 3),
        ("unprotected", 1),
        ("wrong-kind", 1),
        ("wrong-tag", 1),
        ("wrong-source", 1),
        ("wrong-schema", 1),
        ("bad-lanes", 1),
        ("bad-shards", 1),
        ("occupied", 1),
        ("corrupt", 1),
        ("failed", 1),
        ("bad-release", 1),
        ("bad-capacity", 1),
        ("dirty", 1),
        ("moved", 1),
        ("during-download", 1),
    ] {
        let dir = Fixture::new(&format!("replay-{case}"));
        let mut plan = json!({"schema":"lean-module-shards-v1","kind":"compiler",
            "source":source,"version":tag,"shards":{"a":{}},"lanes":[["a"]]});
        match case {
            "empty" => plan["lanes"] = json!([]),
            "wrong-kind" => plan["kind"] = json!("report"),
            "wrong-source" => plan["source"] = json!("b".repeat(40)),
            "wrong-tag" => plan["version"] = json!("other"),
            "wrong-schema" => plan["schema"] = json!("old"),
            "bad-lanes" => plan["lanes"] = json!(null),
            "bad-shards" => plan["shards"] = json!([]),
            _ => {}
        }
        let bytes = format!("{plan}\n");
        dir.file("saved", &bytes);
        let mut asset = json!({"name":"compiler-plan-v2.json","id":17,"state":"uploaded",
            "size":bytes.len(),"digest":format!("sha256:{:x}",Sha256::digest(bytes.as_bytes()))});
        if matches!(case, "occupied" | "starter") {
            asset["state"] = json!("starter");
        }
        if case == "starter" {
            asset["size"] = json!(0);
        }
        let assets = if case == "no-asset" {
            vec![]
        } else {
            vec![asset]
        };
        dir.file(
            "release",
            json!({"tag_name":tag,"draft":false,"prerelease":false,
            "assets":assets})
            .to_string(),
        );
        dir.file(
            "reference",
            json!({"ref":format!("refs/tags/{tag}"),
            "object":{"type":"commit","sha":if case=="bad-release" {"other"} else {&source}}})
            .to_string(),
        );
        let git = dir.file(
            "git",
            r#"#!/bin/sh
set -eu
case "$*" in
  'rev-parse HEAD') echo "$SOURCE" ;;
  '--no-optional-locks -C . status --porcelain=v1 --untracked-files=all -- *.lean lean-toolchain *lake-manifest.json *lakefile.toml Meta/tools-release.json lean-report-inputs.json src/D5Checks/*.py src/OmegaChecks/*.py')
    if [ "$CASE" = dirty ] || { [ "$CASE" = during-download ] && [ -e calls ]; }; then echo '?? Extra.lean'; fi ;;
  '--no-optional-locks -C . rev-parse --verify HEAD')
    if [ "$CASE" = moved ]; then echo other; else echo "$SOURCE"; fi ;;
  *) exit 23 ;;
esac
"#,
        );
        let gh = dir.file(
            "gh",
            r#"#!/bin/sh
set -eu
echo "$3" >> calls
case "$3" in
  */releases/tags/"$TAG")
    if [ "$CASE" = absent ]; then echo '(HTTP 404)' >&2; exit 1; fi
    if [ "$CASE" = failed ]; then echo '(HTTP 503)' >&2; exit 1; fi
    cat release ;;
  */git/ref/tags/"$TAG") cat reference ;;
  */releases/assets/17)
    if [ "$CASE" = corrupt ]; then tr a b < saved; else cat saved; fi ;;
  *) exit 22 ;;
esac
"#,
        );
        for exe in [git, gh] {
            fs::set_permissions(exe, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let output = dir.file("output", "");
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .current_dir(&dir.0)
            .arg("replay-compiler-plan")
            .env("CASE", case)
            .env("SOURCE", &source)
            .env("TAG", &tag)
            .env("PATH", format!("{}:/usr/bin:/bin", dir.0.display()))
            .env("GITHUB_OUTPUT", &output)
            .env("GITHUB_REPOSITORY", repo)
            .env("GITHUB_EVENT_NAME", "workflow_dispatch")
            .env("GITHUB_REF", "refs/heads/dev")
            .env(
                "GITHUB_REF_PROTECTED",
                if case == "unprotected" {
                    "false"
                } else {
                    "true"
                },
            )
            .env(
                "SHARD_MIB",
                if case == "bad-capacity" {
                    "2048"
                } else {
                    "256"
                },
            )
            .env("STRATALINT_CACHE_WRITES", "true")
            .env("RUNNER_TEMP", &dir.0)
            .env(
                "GITHUB_WORKFLOW_REF",
                format!("{repo}/.github/workflows/cache-release-publish.yml@refs/heads/dev"),
            )
            .output()
            .unwrap();
        assert_eq!(
            result.status.code(),
            Some(code),
            "{case}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        if matches!(case, "unprotected" | "bad-capacity" | "dirty" | "moved") {
            assert!(!dir.0.join("calls").exists());
        }
        if code == 0 {
            assert_eq!(result.stdout, bytes.as_bytes());
            assert_eq!(
                fs::read_to_string(output).unwrap(),
                format!("matrix={{\"lane\": []}}\nhas_work={}\n", case != "empty")
            );
        } else {
            assert!(result.stdout.is_empty(), "{case}");
            assert!(fs::read(output).unwrap().is_empty(), "{case}");
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn compiler_test_archive(manifest: &Value, trace: &[u8], fault: &str) -> Vec<u8> {
    let mut tar = tar::Builder::new(flate2::write::GzEncoder::new(
        Vec::new(),
        flate2::Compression::fast(),
    ));
    let mut add = |name: &str, data: &[u8]| {
        let mut h = tar::Header::new_gnu();
        h.set_mode(0o644);
        if fault == "mode" && name == "ir/B.c" {
            h.as_gnu_mut().unwrap().mode[0] = b'x';
        }
        h.set_size(data.len() as u64);
        tar.append_data(&mut h, name, data).unwrap();
    };
    add("shard-members.json", manifest.to_string().as_bytes());
    for member in manifest.as_object().unwrap().values() {
        for path in member["paths"].as_array().unwrap() {
            let path = path.as_str().unwrap();
            let body: &[u8] = match path {
                "lib/lean/A.trace" => br#"{"outputs":{"o":["a"],"i":"i","c":"c"}}"#,
                "lib/lean/B.trace" | "native/lib/lean/B.trace" => trace,
                "lib/lean/Leaf.trace"
                | "lib/lean/D5/Root.trace"
                | "lib/lean/D5/S0/Foo/Other.trace" => trace,
                "ir/B.c.o.export.trace" => {
                    br#"{"depHash":"00000000000006bb","outputs":"2097dbbab075d7a5.o"}"#
                }
                "native/ir/B.c.hash" if fault == "sidecar" => b"0000000000000000",
                "native/ir/B.c" if fault == "content" => b"modified",
                _ if path.ends_with(".hash") => b"2097dbbab075d7a5",
                _ => b"example",
            };
            add(path, body);
        }
    }
    tar.into_inner().unwrap().finish().unwrap()
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn select_compiler_archive() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Fixture::new("select-compiler-archive");
    let source = "d".repeat(40);
    let version = format!("lean-modules-{source}");
    let owner = format!("{version}/X.tar.gz");
    let git = dir.file(
        "git",
        r#"#!/bin/sh
case "$*" in
  "--no-optional-locks -C . status "*)
    if [ -n "$SHARD_DRIFT" ]; then
      for file in lean-compiler-shard-*/archives/*.tar.gz; do
        if [ -f "$file" ]; then echo changed; fi
      done
    fi
    if [ -n "$RACE" ]; then
      for file in lean-module-promotion-*/selected/ir/B.c; do
        if [ -f "$file" ]; then
          printf concurrent > "$RACE"
        fi
      done
    fi
    exit 0 ;;
  "--no-optional-locks -C . rev-parse --verify HEAD") echo "$SOURCE" ;;
  *) exit 1 ;;
esac
"#,
    );
    fs::set_permissions(git, fs::Permissions::from_mode(0o755)).unwrap();
    dir.file("lean-toolchain", "leanprover/lean4:v4.35.0\n");
    dir.file(
        "lake-manifest.json",
        json!({"packages":[{"name":"mathlib","rev":"a".repeat(40)}]}).to_string(),
    );
    let mut plan = json!({"kind":"compiler","version":version,"schema":"lean-module-shards-v1","source":source,"mathlib":"mathlib","targets":{"A":{"key":"a"},"B":{"key":"b"}}});
    let module = json!({"package":"leanInspector","source":"src/A.lean","build":".","extra_builds":[],"shared_builds":[],"conditional_backends":false,"plugin_input":false});
    let mut req = json!({"plan":plan,"modules":{"A":module,"B":module},"schedule":{"units":{},"coherent":true,"seeds":{"owners":{"A":owner,"B":owner},"rows":{}}}});
    req["modules"]["B"]["source"] = json!("src/B.lean");
    let plugin = "OmegaChecks.InitCompiler";
    req["plan"]["targets"][plugin] = json!({"key":"p"});
    plan["targets"][plugin] = json!({"key":"p"});
    req["modules"][plugin] = module.clone();
    req["modules"][plugin]["source"] = json!("src/OmegaChecks/InitCompiler.lean");
    req["modules"][plugin]["plugin_input"] = json!(true);
    req["schedule"]["seeds"]["owners"][plugin] = json!(owner);
    req["plan"]["targets"]["C"] = json!({"key":"c"});
    plan["targets"]["C"] = json!({"key":"c"});
    req["modules"]["C"] = module.clone();
    req["modules"]["C"]["source"] = json!("src/C.lean");
    req["modules"]["C"]["plugin_input"] = json!(true);
    req["modules"]["C"]["extra_builds"] = json!(["native"]);
    req["schedule"]["seeds"]["owners"]["C"] = json!(owner);
    let snap = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
        .current_dir(&dir.0)
        .arg("snapshot-compiler-workers")
        .arg(dir.file("request", req.to_string()))
        .env_clear()
        .output()
        .unwrap();
    assert!(snap.status.success(), "{snap:?}");
    let snapshot: Value = serde_json::from_slice(&snap.stdout).unwrap();
    let manifest = json!({
        "A":{"build":".","report":true,"paths":["lib/lean/A.olean","lean-inspector/modules/A.zip","lean-inspector/modules/A.zip.hash","lean-inspector/modules/A.zip.trace"]},
        "B":{"build":".","paths":["ir/B.c"]},
        "C":{"build":".","extra_builds":["native"],"plugin_input":true,"paths":["ir/C.c","native/ir/C.c"]},
        (plugin):{"build":".","paths":["lib/trureturing_OmegaChecks_InitCompiler.dll"],"plugin_input":true}
    });
    let pack = compiler_test_archive;
    let bytes = pack(&manifest, b"", "");
    let sha = format!("{:x}", Sha256::digest(&bytes));
    let archive = dir.file("archive", &bytes);
    let row = json!({"key":"X.tar.gz","asset":"X.tar.gz","sha256":sha,"bytes":bytes.len(),"version":version,"members":["A","B","C",plugin]});
    for case in [
        "required",
        "candidate",
        "partial",
        "mismatch",
        "noncoherent",
        "conditional",
        "extra",
        "plugin",
        "unknown",
        "duplicate",
        "missing-snapshot",
        "bad-input",
        "invalid-mode",
        "foreign-owner",
        "foreign-platform",
        "incomplete-plugin",
        "fallback",
    ] {
        let mut dag = snapshot.clone();
        dag["seeds"]["rows"][&owner] = row.clone();
        let mut query = json!({"members":["A","B"],"candidates":matches!(case,"partial"|"candidate"|"noncoherent"|"fallback")});
        match case {
            "partial" | "mismatch" | "noncoherent" => {
                dag["modules"]["B"][2] = json!("other");
                dag["coherent"] = json!(case != "noncoherent");
            }
            "conditional" | "extra" => {
                dag["modules"]["A"][3] = json!(["native"]);
                dag["modules"]["A"][4] = json!(case == "conditional");
            }
            "plugin" => dag["modules"]["A"][6] = json!(true),
            "unknown" => query["members"] = json!(["X"]),
            "duplicate" => query["members"] = json!(["A", "A"]),
            "missing-snapshot" => {
                dag["modules"].as_object_mut().unwrap().remove("A");
            }
            "bad-input" => dag["files"] = json!({"lean-toolchain":"a".repeat(64)}),
            "invalid-mode" => query["candidates"] = json!(1),
            "foreign-platform" => query["members"] = json!([plugin]),
            "incomplete-plugin" => query = json!({"members":["A","B","C"],"candidates":true}),
            "foreign-owner" | "fallback" => {
                dag["seeds"]["owners"]["A"] = json!("unrelated");
                dag["seeds"]["fallbacks"] = json!({"A":owner});
            }
            _ => (),
        }
        plan["compiler_dag"] = dag;
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .current_dir(&dir.0)
            .arg("select-compiler-archive")
            .arg(dir.file("plan", plan.to_string()))
            .arg(dir.file("receipts", "{}"))
            .arg(&owner)
            .arg(&archive)
            .arg(dir.file("query", query.to_string()))
            .env("SOURCE", &source)
            .env("PATH", &dir.0)
            .output()
            .unwrap();
        let ok = matches!(
            case,
            "required" | "candidate" | "partial" | "conditional" | "fallback" | "incomplete-plugin"
        );
        assert_eq!(out.status.success(), ok, "{case}: {out:?}");
        if ok {
            let mut expected = json!({"sha256":sha,"selected":{"A":["lib/lean/A.olean"],"B":["ir/B.c"]},"skipped":[]});
            if case == "partial" {
                expected["selected"].as_object_mut().unwrap().remove("B");
                expected["skipped"] = json!(["B"]);
            }
            if case == "incomplete-plugin" {
                expected["skipped"] = json!(["C"]);
            }
            assert_eq!(
                serde_json::from_slice::<Value>(&out.stdout).unwrap(),
                expected,
                "{case}"
            );
        } else {
            assert!(out.stdout.is_empty(), "{case}");
        }
    }

    let mut manifest = manifest;
    for name in ["A", "B"] {
        let mut paths = vec![format!("lib/lean/{name}.trace")];
        for file in [
            format!("lib/lean/{name}.olean"),
            format!("lib/lean/{name}.ilean"),
            format!("ir/{name}.c"),
        ] {
            paths.push(format!("{file}.hash"));
            paths.push(file);
        }
        manifest[name] = json!({"build":".","paths":paths});
    }
    for case in [
        "complete",
        "extended",
        "malformed",
        "bad-description",
        "missing-hash",
        "missing-c",
        "missing-bc",
        "missing-ir",
        "missing-server",
        "extra",
        "missing-extra",
    ] {
        let mut dag = snapshot.clone();
        let mut files = manifest.clone();
        let mut outputs = json!({"o":["o"],"i":"i","c":"c"});
        let paths = files["B"]["paths"].as_array_mut().unwrap();
        match case {
            "bad-description" => outputs["i"] = json!(""),
            "missing-hash" => paths.retain(|p| p != "ir/B.c.hash"),
            "missing-c" => paths.retain(|p| p != "ir/B.c"),
            "missing-bc" => outputs["b"] = json!("b"),
            "missing-ir" => outputs["rs"] = json!("r"),
            "missing-server" | "extended" => {
                outputs =
                    json!({"o":["o","s","p"],"m":true,"i":"i","c":"c","r":"r","rs":"rs","b":"b"});
                for file in [
                    "lib/lean/B.olean.server",
                    "lib/lean/B.olean.private",
                    "lib/lean/B.ir",
                    "lib/lean/B.ir.sig",
                    "ir/B.bc",
                ] {
                    if case == "missing-server" && file.ends_with(".server") {
                        continue;
                    }
                    paths.extend([json!(file), json!(format!("{file}.hash"))]);
                }
            }
            "extra" | "missing-extra" => {
                let extra = paths
                    .iter()
                    .map(|p| json!(format!("native/{}", p.as_str().unwrap())))
                    .collect::<Vec<_>>();
                paths.extend(extra);
                if case == "missing-extra" {
                    paths.retain(|p| p != "native/lib/lean/B.ilean");
                }
                dag["modules"]["B"][3] = json!(["native"]);
                files["B"]["extra_builds"] = json!(["native"]);
            }
            _ => (),
        }
        let trace = if case == "malformed" {
            vec![b'{']
        } else {
            serde_json::to_vec(&json!({"outputs":outputs})).unwrap()
        };
        let bytes = pack(&files, &trace, "");
        let mut record = row.clone();
        record["sha256"] = json!(format!("{:x}", Sha256::digest(&bytes)));
        record["bytes"] = json!(bytes.len());
        dag["seeds"]["rows"][&owner] = record;
        let archive = dir.file("archive-checked", &bytes);
        for (coherent, candidates) in [(true, false), (true, true), (false, true)] {
            dag["coherent"] = json!(coherent);
            plan["compiler_dag"] = dag.clone();
            let query = json!({"members":["A","B"],"candidates":candidates,"verify_outputs":true});
            let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
                .env_clear()
                .current_dir(&dir.0)
                .arg("select-compiler-archive")
                .arg(dir.file("plan", plan.to_string()))
                .arg(dir.file("receipts", "{}"))
                .arg(&owner)
                .arg(&archive)
                .arg(dir.file("query", query.to_string()))
                .env("SOURCE", &source)
                .env("PATH", &dir.0)
                .output()
                .unwrap();
            let valid = matches!(case, "complete" | "extended" | "extra");
            assert_eq!(
                result.status.success(),
                valid || (coherent && candidates),
                "{case} {coherent} {candidates} {result:?}"
            );
            if result.status.success() {
                let v: Value = serde_json::from_slice(&result.stdout).unwrap();
                assert!(v["selected"]["A"].is_array());
                assert_eq!(v["selected"]["B"].is_array(), valid);
                assert_eq!(v["skipped"], if valid { json!([]) } else { json!(["B"]) });
            } else {
                assert!(result.stdout.is_empty());
            }
            if coherent && matches!(case, "complete" | "missing-hash" | "extra") {
                let dest = dir.0.join(format!("stage-{case}-{candidates}"));
                let stage_request = json!({"members":["A","B"],"candidates":candidates});
                let mut command =
                    Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
                command
                    .env_clear()
                    .current_dir(&dir.0)
                    .arg("stage-compiler-archive")
                    .arg(dir.file("plan", plan.to_string()))
                    .arg(dir.file("receipts", "{}"))
                    .arg(&owner)
                    .arg(&archive)
                    .arg(dir.file("stage-request", stage_request.to_string()))
                    .arg(&dest)
                    .env("SOURCE", &source)
                    .env("PATH", &dir.0);
                let staged = command.output().unwrap();
                if case == "extra" {
                    assert!(!staged.status.success(), "unverified variant was staged");
                    assert!(!dest.exists());
                    continue;
                }
                assert_eq!(
                    staged.status.success(),
                    result.status.success(),
                    "{case} {staged:?}"
                );
                assert_eq!(staged.stdout, result.stdout);
                if !staged.status.success() {
                    assert!(!dest.exists());
                    continue;
                }
                let artifact = dest.join("lib/lean/A.olean");
                assert_eq!(fs::read(&artifact).unwrap(), b"example");
                assert_eq!(
                    fs::metadata(&artifact).unwrap().permissions().mode() & 0o777,
                    0o644
                );
                assert_eq!(
                    fs::metadata(&dest).unwrap().permissions().mode() & 0o777,
                    0o700
                );
                assert_eq!(dest.join("ir/B.c").is_file(), valid);
                assert_eq!(dest.join("native/ir/B.c").is_file(), case == "extra");
                assert!(!dest.join("ir/C.c").exists());
                fs::write(&artifact, b"local").unwrap();
                assert!(!command.output().unwrap().status.success());
                assert_eq!(fs::read(&artifact).unwrap(), b"local");
                if case == "complete" && !candidates {
                    let check_cleanup = || {
                        assert!(fs::read_dir(&dir.0).unwrap().all(|item| {
                            !item
                                .unwrap()
                                .file_name()
                                .to_string_lossy()
                                .starts_with("lean-module-promotion-")
                        }));
                    };
                    fs::remove_dir_all(&dest).unwrap();
                    let raced = command.env("RACE", &dest).output().unwrap();
                    assert!(!raced.status.success());
                    assert!(raced.stdout.is_empty());
                    assert_eq!(fs::read(&dest).unwrap(), b"concurrent");
                    check_cleanup();
                    fs::remove_file(&dest).unwrap();
                    let bad = pack(&files, &trace, "mode");
                    let mut broken = plan.clone();
                    let row = &mut broken["compiler_dag"]["seeds"]["rows"][&owner];
                    row["sha256"] = json!(format!("{:x}", Sha256::digest(&bad)));
                    row["bytes"] = json!(bad.len());
                    dir.file("plan", broken.to_string());
                    fs::write(&archive, bad).unwrap();
                    let failed = command.env_remove("RACE").output().unwrap();
                    assert!(!failed.status.success());
                    assert!(failed.stdout.is_empty());
                    assert!(
                        String::from_utf8_lossy(&failed.stderr).contains("mode"),
                        "{failed:?}"
                    );
                    assert!(!dest.exists());
                    check_cleanup();
                    fs::write(&archive, &bytes).unwrap();
                    let live = dir.0.join("live");
                    let mut shared = plan.clone();
                    shared["compiler_dag"]["modules"]["B"][5] = json!(["shared"]);
                    let mut restore =
                        Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
                    restore
                        .env_clear()
                        .current_dir(&dir.0)
                        .arg("restore-compiler-archive")
                        .arg(dir.file("plan", shared.to_string()))
                        .arg(dir.file("receipts", "{}"))
                        .arg(&owner)
                        .arg(&archive)
                        .arg(dir.file("query", stage_request.to_string()))
                        .arg(&live)
                        .env("SOURCE", &source)
                        .env("PATH", &dir.0);
                    fs::create_dir_all(live.join("lib/lean")).unwrap();
                    let local = live.join("lib/lean/A.olean");
                    fs::write(&local, b"local").unwrap();
                    let reserve = "LEAN_CACHE_COMPILER_RESTORE_MIN_FREE_MIB";
                    for limit in ["-1", "invalid", "18446744073709551615", "1000000000"] {
                        let denied = restore.env(reserve, limit).output().unwrap();
                        assert!(!denied.status.success(), "{limit} {denied:?}");
                        assert!(denied.stdout.is_empty());
                        assert!(!live.join("ir").exists());
                    }
                    restore.env_remove(reserve);
                    let mixed = restore.output().unwrap();
                    assert!(mixed.status.success(), "{mixed:?}");
                    let result: Value = serde_json::from_slice(&mixed.stdout).unwrap();
                    assert_eq!(result["restored"], json!({"B":[]}));
                    assert_eq!(result["conflicts"], json!(["A"]));
                    assert!(!live.join("ir/A.c").exists());
                    assert_eq!(fs::read(&local).unwrap(), b"local");
                    assert_eq!(fs::read(live.join("ir/B.c")).unwrap(), b"example");
                    let overlay = live.join("shared/ir/B.c");
                    assert_eq!(fs::read(&overlay).unwrap(), b"example");
                    let ordinary = fs::metadata(live.join("ir/B.c")).unwrap();
                    let replica = fs::metadata(&overlay).unwrap();
                    assert_eq!(ordinary.modified().unwrap(), replica.modified().unwrap());
                    assert_eq!(ordinary.permissions(), replica.permissions());
                    let mut overlapping = shared.clone();
                    overlapping["compiler_dag"]["modules"]["B"][5] = json!(["."]);
                    dir.file("plan", overlapping.to_string());
                    assert!(!restore.output().unwrap().status.success());
                    dir.file("plan", shared.to_string());
                    fs::write(&overlay, b"stale").unwrap();
                    assert_eq!(fs::read(live.join("ir/B.c")).unwrap(), b"example");
                    assert!(restore.output().unwrap().status.success());
                    assert_eq!(fs::read(&overlay).unwrap(), b"example");
                    fs::remove_file(&overlay).unwrap();
                    std::os::unix::fs::symlink("../../ir/B.c", &overlay).unwrap();
                    assert!(!restore.output().unwrap().status.success());
                    assert!(overlay.is_symlink());
                    fs::remove_file(&overlay).unwrap();
                    fs::remove_file(&local).unwrap();
                    std::os::unix::fs::symlink("B.olean", &local).unwrap();
                    assert!(!restore.output().unwrap().status.success());
                    fs::remove_file(&local).unwrap();
                    let recovered = restore.output().unwrap();
                    assert!(recovered.status.success(), "{recovered:?}");
                    assert_eq!(fs::read(&local).unwrap(), b"example");
                    assert_eq!(recovered.stdout, restore.output().unwrap().stdout);
                    fs::remove_dir_all(live.join("ir")).unwrap();
                    std::os::unix::fs::symlink("lib", live.join("ir")).unwrap();
                    assert!(!restore.output().unwrap().status.success());
                    assert!(!live.join("lib/B.c").exists());
                    fs::remove_file(live.join("ir")).unwrap();
                    fs::remove_file(&local).unwrap();
                    let raced = restore.env("RACE", &local).output().unwrap();
                    assert!(!raced.status.success());
                    assert!(raced.stdout.is_empty());
                    assert!(!live.join("ir").exists());
                    assert_eq!(fs::read(&local).unwrap(), b"concurrent");
                    check_cleanup();
                    let node = dir.file(
                        "node",
                        r#"#!/bin/sh
test "$2" = module-get || exit 2
echo "$3" >> downloads
/bin/cp archive-checked "$5"
"#,
                    );
                    fs::set_permissions(node, fs::Permissions::from_mode(0o755)).unwrap();
                    let mut group = Command::new(restore.get_program());
                    group
                        .env_clear()
                        .current_dir(&dir.0)
                        .args(["restore-compiler-members", "plan", "receipts", "group"])
                        .env("SOURCE", &source)
                        .env("PATH", &dir.0)
                        .env("LEAN_MODULE_ACTIONS_CACHE", "1");
                    let build = dir.0.join(".lake/build");
                    fs::create_dir_all(build.join("lib/lean")).unwrap();
                    let stale = build.join("lib/lean/A.olean");
                    let sibling = build.join("lib/lean/C.olean");
                    fs::write(&stale, b"stale").unwrap();
                    fs::write(&sibling, b"sibling").unwrap();
                    dir.file("group", r#"{"members":["A","B","unknown"],"installed":[]}"#);
                    assert!(!group.output().unwrap().status.success());
                    assert!(!dir.0.join("downloads").exists());
                    dir.file("group", r#"{"members":["A","B"],"installed":[]}"#);
                    let run = group.output().unwrap();
                    assert!(run.status.success(), "{run:?}");
                    let data: Value = serde_json::from_slice(&run.stdout).unwrap();
                    assert_eq!(
                        data,
                        json!({"installed":["A","B"],"restored":{"A":[],"B":[]},"rebuild":[],"skipped":[]})
                    );
                    assert_eq!(fs::read(&stale).unwrap(), b"example");
                    assert_eq!(fs::read(&sibling).unwrap(), b"sibling");
                    assert_eq!(fs::read(build.join("shared/ir/B.c")).unwrap(), b"example");
                    dir.file("group", r#"{"members":["A","B"],"installed":["A","B"]}"#);
                    assert!(group.output().unwrap().status.success());
                    assert_eq!(
                        fs::read_to_string(dir.0.join("downloads"))
                            .unwrap()
                            .lines()
                            .count(),
                        1
                    );
                    fs::write(&stale, b"stale").unwrap();
                    dir.file("group", r#"{"members":["A","B"],"installed":["B"]}"#);
                    let unsafe_target = build.join("ir/A.bc");
                    std::os::unix::fs::symlink(&sibling, &unsafe_target).unwrap();
                    let denied = group.output().unwrap();
                    assert!(!denied.status.success());
                    assert!(denied.stdout.is_empty());
                    assert_eq!(fs::read(&sibling).unwrap(), b"sibling");
                    fs::remove_file(unsafe_target).unwrap();
                    shared["compiler_dag"]["coherent"] = json!(false);
                    dir.file("plan", shared.to_string());
                    let retry = group.output().unwrap();
                    assert!(retry.status.success(), "{retry:?}");
                    assert_eq!(
                        serde_json::from_slice::<Value>(&retry.stdout).unwrap(),
                        json!({"installed":["B"],"restored":{},"rebuild":["A"],"skipped":[]})
                    );
                    assert!(!stale.exists());
                    let fingerprint = "a".repeat(64);
                    let miss = json!({"asset":format!("compiler-unit-{fingerprint}.tar.gz"),
                        "version":"actions-cache","fingerprint":fingerprint,"members":["A"],"bytes":75,"sha256":"b".repeat(64)});
                    shared["compiler_dag"]["seeds"]["rows"]["miss"] = miss;
                    shared["compiler_dag"]["seeds"]["owners"]["A"] = json!("miss");
                    shared["compiler_dag"]["seeds"]["fallbacks"] = json!({"A":owner});
                    dir.file(
                        "node",
                        r#"#!/bin/sh
case "$2" in
    compiler-cache-get) exit 4 ;;
    module-get) /bin/cp archive-checked "$5" ;;
    *) exit 9 ;;
esac
"#,
                    );
                    for (coherent, candidates, fallback, code) in [
                        (true, false, false, 4),
                        (true, true, false, 0),
                        (false, false, false, 0),
                        (true, false, true, 1),
                        (true, true, true, 0),
                    ] {
                        shared["compiler_dag"]["coherent"] = json!(coherent);
                        dir.file("plan", shared.to_string());
                        dir.file(
                            "group",
                            json!({"members":["A"],"installed":["B"],
                            "candidates":candidates,"fallbacks":fallback})
                            .to_string(),
                        );
                        let out = group.output().unwrap();
                        assert_eq!(out.status.code(), Some(code), "{out:?}");
                        if code != 0 {
                            assert!(out.stdout.is_empty());
                            continue;
                        }
                        let data: Value = serde_json::from_slice(&out.stdout).unwrap();
                        let expected = if fallback {
                            "installed"
                        } else if coherent {
                            "skipped"
                        } else {
                            "rebuild"
                        };
                        assert_eq!(data[expected][0], "A");
                        assert_eq!(stale.exists(), fallback);
                    }
                    assert_eq!(fs::read_dir(build.parent().unwrap()).unwrap().count(), 1);
                }
            }
        }
    }

    let reader = dir.file(
        "lean",
        r#"#!/bin/sh
if [ -n "$REAL_LEAN" ]; then exec "$REAL_LEAN" "$@"; fi
read -r request || :
case "$CASE" in
    short) exit 0 ;;
    plugin*)
        case "$request" in
            *B.olean*) for i in 1 2 3; do echo 2097dbbab075d7a5; done ;;
        esac
        printf '%s\n' 2097dbbab075d7a5 "$PLUGIN_STATUS" ;;
    conditional)
        case "$request" in
            *A.olean*) for i in 1 2 3; do echo 2097dbbab075d7a5; done ;;
        esac
        for i in 1 2 3; do echo 2097dbbab075d7a5; done ;;
    *) for i in 1 2 3 4 5 6; do echo "$HASH"; done ;;
esac
"#,
    );
    fs::set_permissions(reader, fs::Permissions::from_mode(0o755)).unwrap();
    for case in [
        "variants",
        "conditional",
        "untraced",
        "sidecar",
        "content",
        "short",
        "plugin",
        "plugin-invalid",
        "plugin-missing",
    ] {
        let mut dag = snapshot.clone();
        let mut files = manifest.clone();
        let paths = files["B"]["paths"].as_array_mut().unwrap();
        if case.starts_with("plugin") {
            dag["modules"]["B"][6] = json!(true);
            if case != "plugin-missing" {
                for suffix in ["", ".hash", ".trace"] {
                    paths.push(json!(format!("ir/B.c.o.export{suffix}")));
                }
            }
            files["B"]["plugin_input"] = json!(true);
        } else if case == "conditional" {
            dag["modules"]["B"][4] = json!(true);
        } else {
            let extra: Vec<_> = paths
                .iter()
                .map(|p| json!(format!("native/{}", p.as_str().unwrap())))
                .collect();
            paths.extend(extra);
            if case == "untraced" {
                paths.extend([json!("ir/B.bc"), json!("ir/B.bc.hash")]);
            }
            dag["modules"]["B"][3] = json!(["native"]);
            files["B"]["extra_builds"] = json!(["native"]);
        }
        let trace = br#"{"depHash":"00000000000006bb","outputs":{"o":["2097dbbab075d7a5.olean"],"i":"2097dbbab075d7a5.ilean","c":"2097dbbab075d7a5.c"}}"#;
        let bytes = pack(&files, trace, case);
        let mut record = row.clone();
        record["sha256"] = json!(format!("{:x}", Sha256::digest(&bytes)));
        record["bytes"] = json!(bytes.len());
        dag["seeds"]["rows"][&owner] = record;
        plan["compiler_dag"] = dag;
        let dest = dir.0.join(format!("checked-{case}"));
        let mut command = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
        command
            .env_clear()
            .current_dir(&dir.0)
            .arg("stage-compiler-archive")
            .arg(dir.file("plan", plan.to_string()))
            .arg(dir.file("receipts", "{}"))
            .arg(&owner)
            .arg(dir.file("archive-checked", bytes))
            .arg(dir.file("query", r#"{"members":["B"],"candidates":false}"#))
            .arg(&dest)
            .env("SOURCE", &source)
            .env("PATH", &dir.0)
            .env("CASE", case)
            .env(
                "HASH",
                if case == "content" {
                    "0000000000000000"
                } else {
                    "2097dbbab075d7a5"
                },
            )
            .env(
                "PLUGIN_STATUS",
                if case == "plugin-invalid" {
                    "invalid"
                } else {
                    "valid"
                },
            );
        if matches!(case, "variants" | "content" | "conditional") {
            if let Some(lean) = std::env::var_os("TEST_COMPILER_LEAN") {
                command.env("REAL_LEAN", lean);
            }
        }
        let out = command.output().unwrap();
        let expected = matches!(case, "variants" | "conditional" | "plugin");
        assert_eq!(out.status.success(), expected, "{case} {out:?}");
        assert_eq!(dest.exists(), expected, "{case}");
        assert_eq!(out.stdout.is_empty(), !expected, "{case}");
        if matches!(case, "conditional" | "plugin") {
            let mut restore = Command::new(command.get_program());
            restore
                .env_clear()
                .current_dir(&dir.0)
                .arg("restore-compiler-archive")
                .args(command.get_args().skip(1));
            for (key, value) in command.get_envs() {
                restore.env(key, value.unwrap());
            }
            let local = dest.join("lib/lean/B.trace");
            let key = format!(
                "{:x}",
                Sha256::digest(br#"["lean-compiler-unit-v3","mathlib",[["B","b"]],"context"]"#)
            );
            let mut pack_plan = plan.clone();
            pack_plan["compiler_dag"]["units"][&key] =
                json!({"members":["B"],"deps":[],"context":"context"});
            dir.file("pack-plan", pack_plan.to_string());
            dir.file("receipts", "{}");
            let build = dir.0.join(".lake/build");
            fs::create_dir_all(build.parent().unwrap()).unwrap();
            let previous = dir.0.join("previous-build");
            if build.exists() {
                fs::rename(&build, &previous).unwrap();
            }
            fs::rename(&dest, &build).unwrap();
            let mut pack = Command::new(command.get_program());
            pack.env_clear().current_dir(&dir.0).args([
                "pack-compiler-unit",
                "pack-plan",
                "receipts",
                &key,
                "unit.gz",
            ]);
            for (k, v) in command.get_envs() {
                pack.env(k, v.unwrap());
            }
            let packed = pack.output().unwrap();
            assert!(packed.status.success(), "{packed:?}");
            let row: Value = serde_json::from_slice(&packed.stdout).unwrap();
            let output = dir.0.join("unit.gz");
            let data = fs::read(&output).unwrap();
            assert_eq!(row["bytes"], data.len());
            assert_eq!(row["sha256"], format!("{:x}", Sha256::digest(&data)));
            assert_eq!(
                row["cache_id"],
                format!(
                    "{:x}",
                    Sha256::digest(format!(r#"["lean-compiler-checkpoint-v3","{key}",[]]"#))
                )
            );
            assert!(!pack.output().unwrap().status.success());
            assert_eq!(fs::read(&output).unwrap(), data);
            let mut receipt = row.clone();
            receipt["version"] = json!("actions-cache");
            let node = dir.file(
                "node",
                r#"#!/bin/sh
set -eu
echo touched > published
test "$1" = .github/actions/lean-cache-shards/run.mjs
test "$2" = compiler-cache-put
test "$3" = unit
test "$4" = "$ADDRESS"
test "$5" = "$SHA"
test "$6" = "$SIZE"
/usr/bin/cmp unit.gz "$7"
echo transport
exit "$STATUS"
"#,
            );
            fs::set_permissions(node, fs::Permissions::from_mode(0o755)).unwrap();
            let repo = "the-omega-institute/trureturing";
            for (workflow, event, writes, status, allowed) in [
                ("ci-lean-generation-compile", "push", "true", "0", false),
                (
                    "ci-lean-generation-compile",
                    "workflow_dispatch",
                    "false",
                    "0",
                    false,
                ),
                (
                    "report-release-publish",
                    "workflow_dispatch",
                    "true",
                    "0",
                    false,
                ),
                ("cache-release-publish", "push", "true", "0", true),
                (
                    "ci-lean-generation-compile",
                    "workflow_dispatch",
                    "true",
                    "7",
                    true,
                ),
                (
                    "ci-lean-generation-compile",
                    "workflow_dispatch",
                    "true",
                    "0",
                    true,
                ),
            ] {
                let mut put = Command::new(command.get_program());
                put.env_clear().current_dir(&dir.0).args([
                    "publish-compiler-unit",
                    "pack-plan",
                    "receipts",
                    &key,
                ]);
                for (k, v) in command.get_envs() {
                    put.env(k, v.unwrap());
                }
                let out = put
                    .env("GITHUB_REPOSITORY", repo)
                    .env("GITHUB_REF", "refs/heads/dev")
                    .env("GITHUB_REF_PROTECTED", "true")
                    .env(
                        "GITHUB_WORKFLOW_REF",
                        format!("{repo}/.github/workflows/{workflow}.yml@refs/heads/dev"),
                    )
                    .env("GITHUB_EVENT_NAME", event)
                    .env("STRATALINT_CACHE_WRITES", writes)
                    .env("GITHUB_RUN_ID", "123")
                    .env("GITHUB_RUN_ATTEMPT", "1")
                    .env("SIZE", data.len().to_string())
                    .env("STATUS", status)
                    .env("SHA", row["sha256"].as_str().unwrap())
                    .env("ADDRESS", row["cache_id"].as_str().unwrap())
                    .output()
                    .unwrap();
                let marker = dir.0.join("published");
                assert_eq!(marker.exists(), allowed, "{out:?}");
                if allowed {
                    fs::remove_file(marker).unwrap();
                }
                assert_eq!(out.status.success(), allowed && status == "0", "{out:?}");
                if out.status.success() {
                    assert_eq!(
                        serde_json::from_slice::<Value>(&out.stdout).unwrap(),
                        receipt
                    );
                } else {
                    assert!(out.stdout.is_empty());
                }
            }
            dir.file("pack-rows", json!({(key.clone()):receipt}).to_string());
            let mut assigned = pack_plan.clone();
            assigned["compiler_dag"]["names"] = json!(["B"]);
            assigned["compiler_dag"]["coherent"] = json!(true);
            assigned["compiler_dag"]["seeds"]["owners"] = json!({});
            assigned["compiler_dag"]["units"][&key]["roots"] = json!(["B"]);
            assigned["compiler_dag"]["units"][&key]["restore"] = json!("eAEDAAAAAAE=");
            let mut physical = assigned.clone();
            let fp = format!(
                "{:x}",
                Sha256::digest(br#"[["lean-module-shards-v1","compiler"],"mathlib",[["B","b"]]]"#)
            );
            physical["mathlib_version"] = json!("v4");
            physical["capacity"] = json!(1);
            physical["shards"] = json!({"part-1":{"members":["B"],"fingerprint":fp,"key":"v4-part-1.tar.gz","artifact_kind":"compiler","asset":"v4-part-1.tar.gz"}});
            physical["inherited"] = json!({});
            let archive_path = dir.0.join("physical.gz");
            for fault in ["missing", "fingerprint", "unplanned", "ok"] {
                let mut input = physical.clone();
                if fault == "fingerprint" {
                    input["shards"]["part-1"]["fingerprint"] = json!("0".repeat(64));
                }
                if fault == "unplanned" {
                    input["shards"]["part-1"]["members"] = json!(["A"]);
                }
                dir.file("physical-plan", input.to_string());
                let mut cli = Command::new(command.get_program());
                cli.env_clear().current_dir(&dir.0).args([
                    "pack-compiler-shard",
                    "physical-plan",
                    if fault == "missing" {
                        "receipts"
                    } else {
                        "pack-rows"
                    },
                    "part-1",
                    "physical.gz",
                ]);
                for (k, v) in command.get_envs() {
                    cli.env(k, v.unwrap());
                }
                let result = cli.output().unwrap();
                assert_eq!(
                    result.status.success(),
                    fault == "ok",
                    "{fault}: {result:?}"
                );
                if fault != "ok" {
                    assert!(!archive_path.exists() && result.stdout.is_empty());
                    continue;
                }
                let saved: Value = serde_json::from_slice(&result.stdout).unwrap();
                let data = fs::read(&archive_path).unwrap();
                assert_eq!(saved["bytes"], data.len());
                assert_eq!(saved["sha256"], format!("{:x}", Sha256::digest(&data)));
                assert_eq!(saved["fingerprint"], fp);
                assert_eq!(&data[10..74], fp.as_bytes());
                assert_eq!(saved["split_required"], false);
                let size = saved["module_sizes"]["B"].as_u64().unwrap();
                assert!(size > 0 && size < data.len() as u64);
                let mut archive = tar::Archive::new(flate2::read::GzDecoder::new(data.as_slice()));
                let mut entries = archive.entries().unwrap();
                let first = entries.next().unwrap().unwrap();
                assert_eq!(first.path().unwrap().to_str(), Some("shard-members.json"));
                let manifest: Value = serde_json::from_reader(first).unwrap();
                assert_eq!(
                    manifest["B"]["compiler_assembly"],
                    json!({"group":"part-1","origins":{(key.clone()):[row["cache_id"],row["sha256"],row["bytes"]]}})
                );
                assert!(!cli.output().unwrap().status.success());
                assert_eq!(fs::read(&archive_path).unwrap(), data);
                fs::remove_file(&archive_path).unwrap();
                if case == "conditional" {
                    for path in [
                        "lib/lean/B.trace",
                        "lib/lean/B.olean",
                        "lib/lean/B.ilean",
                        "ir/B.c",
                        "lib/lean/B.olean.hash",
                        "lib/lean/B.ilean.hash",
                        "ir/B.c.hash",
                    ] {
                        fs::copy(build.join(path), build.join(path.replace("/B.", "/A."))).unwrap();
                    }
                    let mut pair = input.clone();
                    pair["compiler_dag"]["seeds"]["owners"]["A"] = json!(owner);
                    pair["shards"]["part-1"]["members"] = json!(["A", "B"]);
                    pair["shards"]["part-1"]["fingerprint"]=json!(format!("{:x}",Sha256::digest(br#"[["lean-module-shards-v1","compiler"],"mathlib",[["A","a"],["B","b"]]]"#)));
                    for split in [true, false] {
                        dir.file("physical-plan", pair.to_string());
                        let result = cli.output().unwrap();
                        assert!(result.status.success(), "{result:?}");
                        let meta: Value = serde_json::from_slice(&result.stdout).unwrap();
                        assert_eq!(meta["split_required"], split);
                        assert!(
                            ["A", "B"]
                                .iter()
                                .all(|name| meta["module_sizes"][name].as_u64().unwrap() > 0)
                        );
                        let output = dir.0.join("measured");
                        let mut measure = Command::new(cli.get_program());
                        measure.env_clear().current_dir(&dir.0).args([
                            "measure-compiler-shards",
                            "physical-plan",
                            "pack-rows",
                            "part-1",
                            "measured",
                        ]);
                        for (k, v) in cli.get_envs() {
                            measure.env(k, v.unwrap());
                        }
                        if split {
                            for conflict in ["shards", "inherited"] {
                                let mut collision = pair.clone();
                                collision[conflict]["B"] = json!({});
                                dir.file("physical-plan", collision.to_string());
                                let result = measure.output().unwrap();
                                assert!(!result.status.success() && result.stdout.is_empty());
                                assert!(!output.exists());
                            }
                            dir.file("physical-plan", pair.to_string());
                            let result = measure.env("SHARD_DRIFT", "1").output().unwrap();
                            assert!(!result.status.success() && result.stdout.is_empty());
                            assert!(
                                String::from_utf8_lossy(&result.stderr)
                                    .contains("compiler inputs differ")
                            );
                            assert!(!output.exists());
                            measure.env_remove("SHARD_DRIFT");
                        }
                        let result = measure.output().unwrap();
                        assert!(result.status.success(), "{result:?}");
                        let rows: Value = serde_json::from_slice(&result.stdout).unwrap();
                        assert!(!measure.output().unwrap().status.success());
                        if split {
                            assert_eq!(rows.as_object().unwrap().len(), 2);
                            assert_eq!(fs::read_dir(&output).unwrap().count(), 2);
                            for name in ["A", "B"] {
                                let child = &rows[name];
                                assert_eq!(child["members"], json!([name]));
                                assert_eq!(child["key"], format!("v4-{name}.tar.gz"));
                                assert_ne!(child["asset"], meta["asset"]);
                                assert_ne!(child["fingerprint"], meta["fingerprint"]);
                                assert_eq!(child["split_required"], false);
                                assert!(child["bytes"].as_u64().unwrap() > 1);
                                assert!(child["module_sizes"][name].as_u64().unwrap() > 0);
                                let data = fs::read(output.join(format!("{name}.tar.gz"))).unwrap();
                                assert_eq!(child["bytes"], data.len());
                                assert_eq!(child["sha256"], format!("{:x}", Sha256::digest(&data)));
                                assert_eq!(
                                    &data[10..74],
                                    child["fingerprint"].as_str().unwrap().as_bytes()
                                );
                                let mut tar = tar::Archive::new(flate2::read::GzDecoder::new(
                                    data.as_slice(),
                                ));
                                let manifest: Value = serde_json::from_reader(
                                    tar.entries().unwrap().next().unwrap().unwrap(),
                                )
                                .unwrap();
                                assert_eq!(manifest.as_object().unwrap().len(), 1);
                                let assembly = &manifest[name]["compiler_assembly"];
                                assert_eq!(assembly["group"], name);
                                if name == "A" {
                                    assert_eq!(assembly["origins"], json!({}));
                                } else {
                                    assert_eq!(
                                        assembly["origins"],
                                        json!({(key.clone()):[row["cache_id"],row["sha256"],row["bytes"]]})
                                    );
                                }
                            }
                        } else {
                            assert_eq!(rows, json!({"part-1":meta}));
                            assert_eq!(
                                fs::read(output.join("part-1.tar.gz")).unwrap(),
                                fs::read(&archive_path).unwrap()
                            );
                        }
                        if split {
                            let mut publication = pair.clone();
                            publication["lanes"] = json!([[], ["part-1"]]);
                            dir.file("physical-plan", publication.to_string());
                            exercise_shard_publication(
                                &dir, &measure, &rows, &meta, &version, &input,
                            );
                        }
                        fs::remove_dir_all(&output).unwrap();
                        pair["capacity"] = meta["bytes"].clone();
                        fs::remove_file(&archive_path).unwrap();
                    }
                }
            }
            dir.file("assignment", json!([key]).to_string());
            let bash = dir.file("bash",r#"#!/bin/sh
set -eu
if test "$JOB" = drift && test "$*" = "tools/scripts/worktree/lean-cache-run.sh lake -d tools/lean-inspector-reg build @leanInspector/+A:olean"; then
    echo build >> events
    printf '%s' '{"depHash":"changed","outputs":{}}' > "$PIN"
    exit 0
fi
test "$*" = "tools/scripts/worktree/lean-cache-run.sh lake -d tools/lean-inspector-reg build @leanInspector/+B:olean"
echo build >> events
if test "$JOB" = fail; then exit 17; fi
echo lake-output
"#);
            let lake = dir.file(
                "lake",
                r#"#!/bin/sh
set -eu
test "$*" = "build +B:c.o.export"
echo plugin >> events
test "$JOB" != broken-plugin
"#,
            );
            let node = dir.file(
                "node",
                r#"#!/bin/sh
set -eu
case "$2" in
    compiler-cache-lookup)
        echo lookup >> events
        test "$JOB" = hit || exit 4
        printf '{"bytes":%s,"sha256":"%s"}' "$SIZE" "$SHA" > "$5" ;;
    compiler-cache-get) echo get >> events; /bin/cp unit.gz "$7" ;;
    compiler-cache-put) echo put >> events; /usr/bin/cmp unit.gz "$7" ;;
    *) exit 9 ;;
esac
"#,
            );
            for file in [node, bash, lake] {
                fs::set_permissions(file, fs::Permissions::from_mode(0o755)).unwrap();
            }
            let is_plugin = case == "plugin";
            let pin = build.join(if is_plugin {
                "ir/B.c.o.export.trace"
            } else {
                "lib/lean/B.trace"
            });
            let original_pin = fs::read(&pin).unwrap();
            let shared = build.join("shared/lib/lean/B.trace");
            for (job, code, events) in [
                ("complete", 0, ""),
                ("strict", 5, ""),
                ("missing", 1, ""),
                ("hit", 0, "lookup\nget\n"),
                ("fail", 1, "lookup\nbuild\n"),
                ("broken-plugin", 1, "lookup\nbuild\nplugin\n"),
                ("build", 0, "lookup\nbuild\nput\n"),
                ("overlap", 1, "lookup\nbuild\n"),
                ("shared-full", 1, "lookup\nbuild\n"),
                ("shared", 0, "lookup\nbuild\nput\n"),
                ("shared-drift", 1, "lookup\nbuild\nput\nlookup\nbuild\n"),
                ("drift", 1, "lookup\nbuild\nput\nlookup\nbuild\n"),
            ] {
                if (job == "broken-plugin" && !is_plugin)
                    || (matches!(job, "overlap" | "shared-full") && is_plugin)
                {
                    continue;
                }
                let events = if is_plugin {
                    events.replace("build\nput", "build\nplugin\nput")
                } else {
                    events.to_owned()
                };
                let mut worker = Command::new(command.get_program());
                let mut input = assigned.clone();
                dir.file("assignment", json!([key]).to_string());
                if job.starts_with("shared") {
                    input["compiler_dag"]["modules"]["B"][5] = json!(["shared"]);
                    fs::create_dir_all(shared.parent().unwrap()).unwrap();
                    fs::write(&shared, "stale").unwrap();
                }
                if job == "overlap" {
                    input["compiler_dag"]["modules"]["B"][5] = json!(["."]);
                }
                if job == "strict" {
                    input["compiler_dag"]["modules"]["B"][3] = json!(["native"]);
                }
                if job == "missing" {
                    input["compiler_dag"]["units"][&key]["deps"] = json!(["unknown"]);
                }
                if job.ends_with("drift") {
                    let next = format!(
                        "{:x}",
                        Sha256::digest(
                            br#"["lean-compiler-unit-v3","mathlib",[["A","a"]],"next"]"#
                        )
                    );
                    input["compiler_dag"]["units"][&next] = json!({"members":["A"],"roots":["A"],"context":"next","deps":[key],"restore":"eAFjBAAAAgAC"});
                    dir.file("assignment", json!([key, next]).to_string());
                }
                dir.file("worker-plan", input.to_string());
                let marker = dir.file("events", "");
                let target = dir.0.join("unit-result");
                worker.env_clear().current_dir(&dir.0).args([
                    "run-compiler-units",
                    "worker-plan",
                    "assignment",
                    if job == "complete" {
                        "pack-rows"
                    } else {
                        "receipts"
                    },
                    "unit-result",
                ]);
                for (k, v) in command.get_envs() {
                    worker.env(k, v.unwrap());
                }
                let result = worker
                    .env("GITHUB_REPOSITORY", repo)
                    .env(
                        "LEAN_CACHE_COMPILER_RESTORE_MIN_FREE_MIB",
                        if job == "shared-full" {
                            "1000000000"
                        } else {
                            "512"
                        },
                    )
                    .env("GITHUB_REF", "refs/heads/dev")
                    .env("GITHUB_REF_PROTECTED", "true")
                    .env(
                        "GITHUB_WORKFLOW_REF",
                        format!(
                            "{repo}/.github/workflows/ci-lean-generation-compile.yml@refs/heads/dev"
                        ),
                    )
                    .env("GITHUB_EVENT_NAME", "workflow_dispatch")
                    .env("STRATALINT_CACHE_WRITES", "true")
                    .env("SIZE", data.len().to_string())
                    .env("SHA", row["sha256"].as_str().unwrap())
                    .env("LEAN_COMPILER_UNIT_LOOKUP", "1")
                    .env("PIN", if job == "shared-drift" { &shared } else { &pin })
                    .env("JOB", if job == "shared-drift" { "drift" } else { job })
                    .output()
                    .unwrap();
                assert_eq!(result.status.code(), Some(code), "{job} {result:?}");
                assert_eq!(fs::read_to_string(marker).unwrap(), events, "{job}");
                assert_eq!(target.exists(), code == 0);
                if job == "shared-full" {
                    assert_eq!(fs::read(&shared).unwrap(), b"stale");
                    assert!(
                        String::from_utf8_lossy(&result.stderr).contains("No space left"),
                        "{result:?}"
                    );
                }
                if job == "shared" {
                    assert_eq!(fs::read(&shared).unwrap(), trace);
                    assert_eq!(
                        fs::read(build.join("shared/ir/B.c")).unwrap(),
                        fs::read(build.join("ir/B.c")).unwrap()
                    );
                }
                if job.ends_with("drift") {
                    assert!(
                        String::from_utf8_lossy(&result.stderr)
                            .contains("Lake changed a pinned compiler prerequisite"),
                        "{result:?}"
                    );
                    fs::write(&pin, &original_pin).unwrap();
                }
                if code == 0 {
                    assert_eq!(
                        serde_json::from_slice::<Value>(&fs::read(&target).unwrap()).unwrap(),
                        json!({(key.clone()):receipt})
                    );
                    fs::remove_file(target).unwrap();
                }
            }
            let replay_dir = format!("replayed-{case}");
            let mut readback = Command::new(command.get_program());
            readback.env_clear().current_dir(&dir.0).args([
                "stage-compiler-archive",
                "pack-plan",
                "pack-rows",
                &key,
                "unit.gz",
                "query",
                &replay_dir,
            ]);
            for (k, v) in command.get_envs() {
                readback.env(k, v.unwrap());
            }
            let result = readback.output().unwrap();
            assert!(result.status.success(), "{result:?}");
            assert_eq!(
                fs::read(dir.0.join(&replay_dir).join("lib/lean/B.trace")).unwrap(),
                trace
            );
            fs::remove_file(&output).unwrap();
            let link = build.join("ir/B.bc");
            std::os::unix::fs::symlink("B.c", &link).unwrap();
            assert!(!pack.output().unwrap().status.success());
            assert!(!output.exists());
            fs::remove_file(link).unwrap();
            pack_plan["compiler_dag"]["units"][&key]["deps"] = json!(["missing"]);
            dir.file("pack-plan", pack_plan.to_string());
            assert!(!pack.output().unwrap().status.success());
            assert!(!output.exists());
            fs::rename(&build, &dest).unwrap();
            if previous.exists() {
                fs::rename(&previous, &build).unwrap();
            }
            let mut doc: Value = serde_json::from_slice(trace).unwrap();
            for (changed, hash) in [(false, "00000000000006bb"), (true, "00000000000006bc")] {
                doc["log"] = json!(["checkout diagnostic"]);
                doc["depHash"] = json!(hash);
                fs::write(&local, doc.to_string()).unwrap();
                let checked = restore.output().unwrap();
                assert!(checked.status.success(), "{checked:?}");
                let result: Value = serde_json::from_slice(&checked.stdout).unwrap();
                assert_eq!(result["restored"]["B"].is_array(), !changed);
                assert_eq!(fs::read_to_string(&local).unwrap(), doc.to_string());
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn exercise_shard_publication(
    dir: &Fixture,
    measure: &Command,
    rows: &Value,
    parent: &Value,
    version: &str,
    physical: &Value,
) {
    use std::os::unix::fs::PermissionsExt;
    let repo = "the-omega-institute/trureturing";
    let split = json!({"group":"part-1","fingerprint":parent["fingerprint"],"assembly":parent["assembly"],"layout":{"A":["A"],"B":["B"]}});
    let identity = serde_json::to_vec(&json!([
        "part-1",
        parent["fingerprint"],
        parent["assembly"]
    ]))
    .unwrap();
    let filename = format!("split-{:x}.json", Sha256::digest(identity));
    let digest = format!("{:x}", Sha256::digest(serde_json::to_vec(&split).unwrap()));
    let gh = dir.file("gh",r#"#!/bin/sh
set -eu
case "$3" in
    */git/matching-refs/tags/*) echo '[]' ;;
    */releases/assets/21) /bin/cat saved-split ;;
    */git/ref/tags/*)
        printf '{"ref":"refs/tags/%s","object":{"type":"commit","sha":"%s"}}' "${3##*/}" "$SOURCE" ;;
    */releases/tags/*)
        tag=${3##*/}
        case "$tag" in
            "$VERSION") id=1 ;;
            "$VERSION-part-3") id=3 ;;
            *) exit 9 ;;
        esac
        assets='[]'
        if test "$id" = 1; then
            case "$FAULT" in
                missing) echo '(HTTP 404)' >&2; exit 1 ;;
                reuse) assets="$EXISTING" ;;
                resume) assets="$LAYOUT" ;;
                busy) assets="[{\"name\":\"$SPLIT\",\"state\":\"starter\"}]" ;;
                conflict) assets="[{\"name\":\"$SPLIT\",\"state\":\"uploaded\",\"size\":2,\"digest\":\"sha256:bad\"}]" ;;
            esac
        fi
        printf '{"tag_name":"%s","draft":false,"prerelease":false,"id":%s,"assets":%s}' "$tag" "$id" "$assets" ;;
    *) exit 10 ;;
esac
"#);
    let stager = dir.file(
        "stager",
        r#"#!/bin/sh
set -eu
test "$1" = stage-release-asset
test "$2" = the-omega-institute/trureturing
echo "$3 $4 $5" >> uploads
case "$4" in
    split-*) /bin/cp "$6" saved-split ;;
esac
size=$(/usr/bin/wc -c < "$6")
printf '{"name":"%s","id":21,"state":"uploaded","size":%s,"digest":"sha256:%s"}' "$4" "$size" "$5"
"#,
    );
    for file in [&gh, &stager] {
        fs::set_permissions(file, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let mut existing = vec![
        json!({"name":filename,"id":21,"state":"uploaded","size":serde_json::to_vec(&split).unwrap().len(),"digest":format!("sha256:{digest}")}),
    ];
    for name in ["A", "B"] {
        let row = &rows[name];
        existing.push(json!({"id":existing.len()+21,"name":row["asset"],"state":"uploaded","size":row["bytes"],"digest":format!("sha256:{}",row["sha256"].as_str().unwrap())}));
    }
    for fault in [
        "denied",
        "wrong-lane",
        "missing",
        "conflict",
        "busy",
        "ok",
        "reuse",
    ] {
        let mut publish = Command::new(measure.get_program());
        publish.env_clear().current_dir(&dir.0).args([
            "publish-compiler-shards",
            "physical-plan",
            "pack-rows",
            "part-1",
            if fault == "wrong-lane" { "0" } else { "1" },
        ]);
        for (k, v) in measure.get_envs() {
            publish.env(k, v.unwrap());
        }
        let result = publish
            .env("GITHUB_REPOSITORY", repo)
            .env("GITHUB_REF", "refs/heads/dev")
            .env("GITHUB_REF_PROTECTED", "true")
            .env(
                "GITHUB_WORKFLOW_REF",
                format!("{repo}/.github/workflows/ci-lean-generation-compile.yml@refs/heads/dev"),
            )
            .env("GITHUB_EVENT_NAME", "workflow_dispatch")
            .env(
                "STRATALINT_CACHE_WRITES",
                if fault == "denied" { "false" } else { "true" },
            )
            .env("TRURETURING_COMPILER_SHARD_STAGER", &stager)
            .env("SPLIT", &filename)
            .env("EXISTING", json!(existing).to_string())
            .env("FAULT", fault)
            .env("VERSION", version)
            .output()
            .unwrap();
        let uploads = dir.0.join("uploads");
        let success = matches!(fault, "busy" | "ok" | "reuse");
        assert_eq!(result.status.success(), success, "{fault} {result:?}");
        if !success {
            assert!(result.stdout.is_empty() && !uploads.exists(), "{fault}");
            continue;
        }
        let saved: Value = serde_json::from_slice(&result.stdout).unwrap();
        let part = if fault == "busy" { 3 } else { 1 };
        let mut expected = format!("{part} {filename} {digest}\n");
        for name in ["A", "B"] {
            let row = &rows[name];
            assert_eq!(saved[name]["version"], version);
            assert_eq!(saved[name]["sha256"], row["sha256"]);
            expected.push_str(&format!(
                "1 {} {}\n",
                row["asset"].as_str().unwrap(),
                row["sha256"].as_str().unwrap()
            ));
        }
        if fault == "reuse" {
            assert!(!uploads.exists());
            continue;
        }
        assert_eq!(fs::read_to_string(&uploads).unwrap(), expected);
        assert_eq!(
            fs::read(dir.0.join("saved-split")).unwrap(),
            serde_json::to_vec(&split).unwrap()
        );
        fs::remove_file(uploads).unwrap();
    }
    let node = dir.file(
        "node",
        r#"#!/bin/sh
set -eu
test "$2" = compiler-cache-get
test "$3" = unit
/bin/cp unit.gz "$7"
"#,
    );
    fs::set_permissions(node, fs::Permissions::from_mode(0o755)).unwrap();
    for resume in [false, true] {
        let mut value = physical.clone();
        value["lanes"] = json!([["part-1"]]);
        value["targets"]["B"]["shard"] = json!("part-1");
        let mut worker = Command::new(measure.get_program());
        worker
            .env_clear()
            .current_dir(&dir.0)
            .arg("run-compiler-shard-lane")
            .arg(dir.file("physical-plan", value.to_string()))
            .args(["0", "pack-rows"]);
        for (k, v) in measure.get_envs() {
            worker.env(k, v.unwrap());
        }
        if resume {
            let split = json!({"group":"part-1","assembly":rows["B"]["assembly"],"fingerprint":rows["B"]["fingerprint"],"layout":{"B":["B"]}});
            let identity =
                serde_json::to_vec(&json!(["part-1", split["fingerprint"], split["assembly"]]))
                    .unwrap();
            let bytes = serde_json::to_vec(&split).unwrap();
            dir.file("saved-split", &bytes);
            worker.env("LAYOUT",json!([{"id":21,"state":"uploaded","name":format!("split-{:x}.json",Sha256::digest(identity)),"size":bytes.len(),"digest":format!("sha256:{:x}",Sha256::digest(&bytes))}]).to_string());
        }
        let result = worker
            .env("GITHUB_REPOSITORY", repo)
            .env("GITHUB_REF", "refs/heads/dev")
            .env("GITHUB_REF_PROTECTED", "true")
            .env(
                "GITHUB_WORKFLOW_REF",
                format!("{repo}/.github/workflows/ci-lean-generation-compile.yml@refs/heads/dev"),
            )
            .env("GITHUB_EVENT_NAME", "workflow_dispatch")
            .env("STRATALINT_CACHE_WRITES", "true")
            .env("TRURETURING_COMPILER_SHARD_STAGER", &stager)
            .env("FAULT", if resume { "resume" } else { "ok" })
            .env("VERSION", version)
            .output()
            .unwrap();
        assert!(result.status.success(), "{resume} {result:?}");
        assert_eq!(
            serde_json::from_slice::<Value>(&result.stdout).unwrap(),
            json!({"compiled_modules":0,"saved_shards":1})
        );
        let uploads = dir.0.join("uploads");
        let log = fs::read_to_string(&uploads).unwrap();
        assert_eq!(log.lines().count(), 1);
        if resume {
            assert!(log.contains(rows["B"]["asset"].as_str().unwrap()), "{log}");
        }
        fs::remove_file(uploads).unwrap();
    }
    fs::remove_file(gh).unwrap();
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compiler_archive_inventory() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Fixture::new("compiler-archive-inventory");
    let source = "d".repeat(40);
    let version = format!("lean-modules-{source}");
    let hash = |bytes: &[u8]| format!("{:x}", Sha256::digest(bytes));
    let key = hash(br#"["lean-compiler-unit-v2","mathlib",[["A","a"]]]"#);
    let git = dir.file(
        "git",
        r#"#!/bin/sh
case "$*" in
  "--no-optional-locks -C . status "*) exit 0 ;;
  "--no-optional-locks -C . rev-parse --verify HEAD") echo "$SOURCE" ;;
  *) exit 1 ;;
esac
"#,
    );
    fs::set_permissions(git, fs::Permissions::from_mode(0o755)).unwrap();
    for case in [
        "unit",
        "combined",
        "physical",
        "wrong-kind",
        "unlisted",
        "missing",
        "link",
        "duplicate",
        "unsafe",
        "header",
        "bad-origin",
        "bad-members",
        "bad-size",
        "bad-sha",
        "duplicate-owner",
        "bad-unit",
        "foreign",
        "wrong-build",
        "root-escape",
        "extra",
        "repeat-build",
        "plugin",
        "foreign-plugin",
        "extra-plugin",
        "bad-flag",
        "report",
        "incomplete-report",
        "compiler-report",
        "report-facts",
        "plugin-linux",
        "plugin-darwin",
        "plugin-windows",
        "bad-library",
    ] {
        let unit = matches!(case, "unit" | "bad-unit");
        let physical = matches!(case, "physical" | "bad-origin");
        let path = if case == "foreign" {
            "lib/lean/B.olean"
        } else {
            "lib/lean/A.olean"
        };
        let mut manifest = json!({"A":{"build":".","paths":[path]}});
        let mut names = json!(["A"]);
        match case {
            "wrong-build" => manifest["A"]["build"] = json!("wrong"),
            "root-escape" => manifest["A"]["build"] = json!("../escape"),
            "extra" => {
                manifest["A"]["extra_builds"] = json!(["native"]);
                manifest["A"]["paths"] = json!([
                    path,
                    "native/ir/A.bc.hash",
                    "native/lib/lean/A.olean.private"
                ]);
            }
            "repeat-build" => manifest["A"]["extra_builds"] = json!(["extra", "extra"]),
            "extra-plugin" => {
                manifest["A"]["plugin_input"] = json!(true);
                manifest["A"]["extra_builds"] = json!(["extra"]);
                manifest["A"]["paths"] = json!([path, "extra/ir/A.c.o.export"]);
            }
            "plugin" | "foreign-plugin" => {
                manifest["A"]["plugin_input"] = json!(case == "plugin");
                manifest["A"]["paths"] = json!([path, "ir/A.c.o.export.trace"]);
            }
            "bad-flag" => manifest["A"]["report"] = json!(1),
            "report-facts" => manifest["A"]["report_facts"] = json!(true),
            "report" | "incomplete-report" | "compiler-report" => {
                manifest["A"]["report"] = json!(true);
                manifest["A"]["paths"] = json!([
                    path,
                    "lean-inspector/modules/A.zip",
                    "lean-inspector/modules/A.zip.hash",
                    "lean-inspector/modules/A.zip.trace"
                ]);
                if case == "incomplete-report" {
                    manifest["A"]["paths"].as_array_mut().unwrap().pop();
                }
            }
            "plugin-linux" | "plugin-darwin" | "plugin-windows" | "bad-library" => {
                let file = match case {
                    "plugin-linux" => "lib/libtrureturing_OmegaChecks_InitCompiler.so",
                    "plugin-darwin" => "lib/libtrureturing_OmegaChecks_InitCompiler.dylib.hash",
                    "plugin-windows" => "lib/trureturing_OmegaChecks_InitCompiler.dll.trace",
                    _ => "lib/libtrureturing_OmegaChecks_InitCompiler.dll",
                };
                names = json!(["A", "OmegaChecks.InitCompiler"]);
                manifest["OmegaChecks.InitCompiler"] =
                    json!({"build":".","plugin_input":true,"paths":[file]});
            }
            _ => (),
        }
        let origins = json!({(key.clone()):["b".repeat(64), "c".repeat(64), 77]});
        if physical {
            manifest["A"]["compiler_assembly"] =
                json!({"group":if case=="physical" {"one"} else {"other"},"origins":origins});
        }
        if case == "unsafe" {
            manifest["A"]["paths"] = json!(["../escape"]);
        }
        if case == "bad-members" || case == "duplicate-owner" {
            manifest["B"] = manifest["A"].clone();
            if case == "duplicate-owner" {
                names = json!(["A", "B"]);
            }
        }
        let mut gz = flate2::GzBuilder::new();
        if unit {
            gz = gz.filename(if case == "unit" {
                key.clone()
            } else {
                "f".repeat(64)
            });
        }
        let mut tar = tar::Builder::new(gz.write(Vec::new(), flate2::Compression::fast()));
        let mut add = |name: &str, body: &[u8], link: bool| {
            let mut h = tar::Header::new_gnu();
            h.set_size(body.len() as u64);
            h.set_mode(0o644);
            if link {
                h.set_entry_type(tar::EntryType::Symlink);
                h.set_link_name("outside").unwrap();
            }
            tar.append_data(&mut h, name, body).unwrap();
        };
        add(
            if case == "header" {
                "other"
            } else {
                "shard-members.json"
            },
            manifest.to_string().as_bytes(),
            false,
        );
        if case != "missing" {
            add(path, b"abc", case == "link");
            for member in manifest.as_object().unwrap().values() {
                for extra in member["paths"].as_array().unwrap() {
                    let name = extra.as_str().unwrap();
                    if name != path && case != "unsafe" {
                        add(name, b"extra", false);
                    }
                }
            }
        }
        if case == "duplicate" || case == "unlisted" {
            add(
                if case == "duplicate" { path } else { "other" },
                b"x",
                false,
            );
        }
        let bytes = tar.into_inner().unwrap().finish().unwrap();
        let sha = hash(&bytes);
        let mut row = json!({"key":"X.tar.gz","asset":"X.tar.gz","sha256":sha,"bytes":bytes.len(),"version":version,"members":names});
        match case {
            "bad-sha" => row["sha256"] = json!("e".repeat(64)),
            "bad-size" => row["bytes"] = json!(bytes.len() + 1),
            "wrong-kind" => row["artifact_kind"] = json!("report"),
            "compiler-report" => row["artifact_kind"] = json!("compiler"),
            _ if physical => {
                row["group"] = json!("one");
                row["origins"] = origins;
                row["artifact_kind"] = json!("compiler");
            }
            _ => (),
        }
        let owner = format!("{version}/X.tar.gz");
        let plan = json!({"kind":"compiler","version":version,"schema":"lean-module-shards-v1","source":source,"mathlib":"mathlib","targets":{"A":{"key":"a"},"B":{"key":"b"}},"compiler_dag":{"units":{(key.clone()):{"members":["A"],"deps":[]}},"seeds":{"owners":{"A":owner},"rows":{(owner.clone()):row}}}});
        let asset = format!("compiler-unit-{key}.tar.gz");
        let receipts = if unit {
            json!({(key.clone()):{"key":asset,"asset":asset,"members":["A"],"artifact_kind":"compiler","version":"actions-cache","fingerprint":key,"sha256":sha,"bytes":bytes.len()}})
        } else {
            json!({})
        };
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .current_dir(&dir.0)
            .arg("compiler-archive-inventory")
            .arg(dir.file("plan", plan.to_string()))
            .arg(dir.file("receipts", receipts.to_string()))
            .arg(if unit { &key } else { &owner })
            .arg(dir.file("archive", &bytes))
            .env("SOURCE", &source)
            .env("PATH", &dir.0)
            .output()
            .unwrap();
        let ok = matches!(
            case,
            "unit"
                | "combined"
                | "physical"
                | "extra"
                | "plugin"
                | "report"
                | "plugin-linux"
                | "plugin-darwin"
                | "plugin-windows"
        );
        assert_eq!(out.status.success(), ok, "{case}: {out:?}");
        if ok {
            assert_eq!(
                serde_json::from_slice::<Value>(&out.stdout).unwrap(),
                json!({"sha256":sha,"members":manifest})
            );
        } else {
            assert!(out.stdout.is_empty(), "{case}");
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn fetch_compiler_archive() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Fixture::new("fetch-compiler-archive");
    let source = "d".repeat(40);
    let version = format!("lean-modules-{source}");
    let hash = |bytes: &[u8]| format!("{:x}", Sha256::digest(bytes));
    let key = hash(br#"["lean-compiler-unit-v2","mathlib",[["A","a"]]]"#);
    let asset = format!("compiler-unit-{key}.tar.gz");
    let git = dir.file(
        "git",
        r#"#!/bin/sh
set -eu
case "$*" in
    "--no-optional-locks -C . status "*) exit 0 ;;
    "--no-optional-locks -C . rev-parse --verify HEAD")
        if [ "$CASE" = drift ] && [ -e requested ]; then echo wrong; else echo "$SOURCE"; fi ;;
    *) exit 1 ;;
esac
"#,
    );
    let node = dir.file(
        "node",
        r#"#!/bin/sh
set -eu
[ "$1" = .github/actions/lean-cache-shards/run.mjs ]
touch requested
case "$2" in
    compiler-cache-get)
        [ "$3" = unit ] && [ "$4" = "$KEY" ] && [ "$5" = "$SHA" ] && [ "$6" = 75 ] || exit 7
        echo "$7" >> attempts
        case "$CASE" in
            expired) cp data "$7"; exec sleep 3 ;;
            miss) exit 4 ;;
            failure) exit 11 ;;
            corrupt) cp corrupt "$7" ;;
            *) cp data "$7" ;;
        esac ;;
    module-get)
        [ "$3" = X.tar.gz ] && [ "$4" = "$SHA" ] || exit 7
        case "$CASE" in
            optional) cp data "$5" ;;
            fallback) cp corrupt "$5" ;;
            *) exit 4 ;;
        esac ;;
    *) exit 1 ;;
esac
"#,
    );
    let gh = dir.file(
        "gh",
        r#"#!/bin/sh
set -eu
[ "$CASE" != optional ] || exit 2
case "$3" in
    */releases/tags/*) cat release ;;
    */releases/assets/7) if [ "$CASE" = bad-release ]; then cat corrupt; else cat data; fi ;;
    *) exit 3 ;;
esac
"#,
    );
    for exe in [git, node, gh] {
        fs::set_permissions(exe, fs::Permissions::from_mode(0o755)).unwrap();
    }
    for (case, seed, code) in [
        ("unit", false, 0),
        ("invalid-timeout", false, 1),
        ("expired", false, 1),
        ("miss", false, 4),
        ("failure", false, 1),
        ("corrupt", false, 1),
        ("header", false, 1),
        ("drift", false, 1),
        ("collision", false, 1),
        ("optional", true, 0),
        ("fallback", true, 0),
        ("release", true, 0),
        ("bad-release", true, 1),
        ("metadata", true, 1),
    ] {
        let mut data = vec![31, 139, 8, 8, 0, 0, 0, 0, 0, 3];
        data.extend_from_slice(key.as_bytes());
        data.push(if case == "header" { 1 } else { 0 });
        let sha = hash(&data);
        dir.file("data", &data);
        dir.file("corrupt", [0u8; 75]);
        let row = json!({"key":"X.tar.gz","asset":"X.tar.gz","sha256":sha,"bytes":75,"version":version,"members":["A"]});
        let owner = format!("{version}/X.tar.gz");
        let plan = json!({"kind":"compiler","version":version,"schema":"lean-module-shards-v1","source":source,"mathlib":"mathlib","targets":{"A":{"key":"a"}},"compiler_dag":{"units":{(key.clone()):{"members":["A"],"deps":[]}},"seeds":{"owners":{"A":owner},"rows":{(owner.clone()):row}}}});
        let receipts = if seed {
            json!({})
        } else {
            json!({(key.clone()):{"key":asset,"asset":asset,"members":["A"],"artifact_kind":"compiler","version":"actions-cache","fingerprint":key,"sha256":sha,"bytes":75}})
        };
        dir.file("release",json!({"tag_name":version,"draft":false,"prerelease":false,"assets":[{"id":7,"name":"X.tar.gz","state":"uploaded","digest":format!("sha256:{sha}"),"size":if case=="metadata"{74}else{75}}]}).to_string());
        let requested = dir.0.join("requested");
        if requested.exists() {
            fs::remove_file(&requested).unwrap();
        }
        let dest = dir.0.join(format!("{case}.tar.gz"));
        let attempts = dir.file("attempts", "");
        if case == "collision" {
            fs::write(&dest, b"retained").unwrap();
        }
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .current_dir(&dir.0)
            .arg("fetch-compiler-archive")
            .arg(dir.file("plan", plan.to_string()))
            .arg(dir.file("receipts", receipts.to_string()))
            .arg(if seed { &owner } else { &key })
            .arg(&dest)
            .env("SOURCE", &source)
            .env("PATH", format!("{}:/usr/bin:/bin", dir.0.display()))
            .env("CASE", case)
            .env("KEY", &key)
            .env("SHA", &sha)
            .env("LEAN_MODULE_ACTIONS_CACHE", "1")
            .env("RUNNER_TEMP", &dir.0)
            .env(
                "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS",
                match case {
                    "invalid-timeout" => "21601",
                    "expired" => "1",
                    _ => "1800",
                },
            )
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(code), "{case}: {out:?}");
        let calls = fs::read_to_string(&attempts).unwrap();
        let should_call = !seed && !matches!(case, "invalid-timeout" | "collision");
        assert_eq!(calls.lines().count(), usize::from(should_call), "{case}");
        for path in calls.lines() {
            assert!(!std::path::Path::new(path).exists(), "{case}: {path}");
        }
        if case == "expired" {
            assert!(String::from_utf8_lossy(&out.stderr).contains("timed out"));
        }
        if code == 0 {
            assert_eq!(fs::read(&dest).unwrap(), data);
            assert_eq!(
                serde_json::from_slice::<Value>(&out.stdout).unwrap()["source"],
                if seed && case != "optional" {
                    "github-release"
                } else {
                    "actions-cache"
                }
            );
        } else {
            assert!(out.stdout.is_empty());
            if case == "collision" {
                assert_eq!(fs::read(&dest).unwrap(), b"retained");
            } else {
                assert!(!dest.exists());
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn checked_worker_receipts() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Fixture::new("checked-receipts");
    let source = "b".repeat(40);
    let version = format!("lean-modules-{source}");
    let git = dir.file(
        "git",
        r#"#!/bin/sh
case "$*" in
    "--no-optional-locks -C . status "*) exit 0 ;;
    "--no-optional-locks -C . rev-parse --verify HEAD") echo "$SOURCE" ;;
    *) exit 1 ;;
esac
"#,
    );
    fs::set_permissions(git, fs::Permissions::from_mode(0o755)).unwrap();
    let check = |p: &Value, v: &Value, ok: bool| {
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .current_dir(&dir.0)
            .arg("check-compiler-receipts")
            .arg(dir.file("plan", p.to_string()))
            .arg(dir.file("receipts", v.to_string()))
            .env("SOURCE", &source)
            .env("PATH", &dir.0)
            .output()
            .unwrap();
        assert_eq!(result.status.success(), ok, "{result:?}");
        if ok {
            assert_eq!(serde_json::from_slice::<Value>(&result.stdout).unwrap(), *v)
        } else {
            assert!(result.stdout.is_empty());
        }
    };
    let hash = |v: Value| format!("{:x}", Sha256::digest(serde_json::to_vec(&v).unwrap()));
    let mut plan = json!({"kind":"compiler","version":version,"source":source,"mathlib":"mathlib","mathlib_version":"v4.29.0","schema":"lean-module-shards-v1","targets":{"A":{"key":"a"},"B":{"key":"b"}},"compiler_dag":{"units":{}}});
    let mut receipts = json!({});
    let mut deps = json!([]);
    let mut parents = json!([]);
    let mut keys = vec![];
    for (name, input) in [("A", "a"), ("B", "b")] {
        let key = hash(json!([
            "lean-compiler-unit-v3",
            "mathlib",
            [[name, input]],
            true
        ]));
        let id = hash(json!(["lean-compiler-checkpoint-v3", key, parents]));
        let asset = format!("compiler-unit-{key}.tar.gz");
        plan["compiler_dag"]["units"][&key] = json!({"context":true,"members":[name],"deps":deps});
        receipts[&key] = json!({"key":asset,"asset":asset,"fingerprint":key,"members":[name],"artifact_kind":"compiler","cache_id":id,"version":"actions-cache","sha256":"c".repeat(64),"bytes":45});
        deps = json!([key]);
        parents = json!([[key, id, "c".repeat(64)]]);
        keys.push(key);
    }
    check(&plan, &receipts, true);
    let first = &keys[0];
    let second = &keys[1];
    let restore = |plan: &Value, order: Value, received: Value, ok: bool| {
        let out = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .current_dir(&dir.0)
            .arg("compiler-restore-inputs")
            .arg(dir.file("plan", plan.to_string()))
            .arg(dir.file("assignment", order.to_string()))
            .arg(dir.file("receipts", received.to_string()))
            .env("SOURCE", &source)
            .env("PATH", &dir.0)
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{out:?}");
        if !ok {
            assert!(out.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    let mut worker = plan.clone();
    worker["compiler_dag"]["names"] = json!(["A", "B"]);
    worker["compiler_dag"]["seeds"] =
        json!({"rows":{"old":{"asset":"old"}},"owners":{"A":"old"},"fallbacks":{"B":"old"}});
    // zlib-compressed little-endian masks for the empty set and bit zero.
    worker["compiler_dag"]["units"][first]["restore"] = json!("eAEDAAAAAAE=");
    worker["compiler_dag"]["units"][second]["restore"] = json!("eAFjBAAAAgAC");
    let parent = json!({(first):receipts[first]});
    let task = restore(&worker, json!([second]), parent.clone(), true);
    assert_eq!(task["owners"]["A"], *first);
    assert_eq!(task["rows"][first], receipts[first]);
    assert_eq!(task["fallbacks"]["B"], "old");
    assert_eq!(task["steps"], json!([{"unit":second,"restore":["A"]}]));
    let batch = restore(&worker, json!(keys), json!({}), true);
    assert_eq!(batch["steps"][0]["restore"], json!([]));
    assert_eq!(batch["steps"][1]["restore"], json!(["A"]));
    assert_eq!(
        restore(&worker, json!([]), receipts.clone(), true)["steps"],
        json!([])
    );
    for invalid in [
        json!([second]),
        json!([second, first]),
        json!([first, first]),
        json!(["unknown"]),
    ] {
        restore(&worker, invalid, json!({}), false);
    }
    let mut changed = worker.clone();
    changed["targets"]["B"]["key"] = json!("different");
    restore(&changed, json!([second]), parent.clone(), false);
    let mut truncated = worker.clone();
    truncated["compiler_dag"]["units"][second]["restore"] = json!("eAFjBAA=");
    restore(&truncated, json!([second]), parent.clone(), false);
    worker["compiler_dag"]["names"] = json!([]);
    restore(&worker, json!([second]), parent, false);
    let mut missing = receipts.clone();
    missing.as_object_mut().unwrap().remove(first);
    check(&plan, &missing, false);
    for (k, v) in [
        ("bytes", json!(0)),
        ("sha256", json!("4".repeat(64))),
        ("cache_id", json!("e".repeat(64))),
        ("physical", json!([])),
        ("physical", json!([{}])),
        ("members", json!(["B"])),
    ] {
        let mut altered = receipts.clone();
        altered[first][k] = v;
        check(&plan, &altered, false);
    }
    let key = hash(json!(["lean-compiler-unit-v2", "mathlib", [["A", "a"]]]));
    let asset = format!("compiler-unit-{key}.tar.gz");
    plan["compiler_dag"]["units"] = json!({(key.clone()):{"members":["A"],"part":20}});
    for part in [19, 20, 27, 28] {
        let old = json!({(key.clone()):{"key":asset,"asset":asset,"fingerprint":key,"members":["A"],"artifact_kind":"compiler","version":format!("{version}-part-{part}"),"sha256":"1".repeat(64),"bytes":1}});
        check(&plan, &old, (20..28).contains(&part));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn pending_compiler_lanes() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Fixture::new("pending-compiler");
    let git = dir.file(
        "git",
        r#"#!/bin/sh
set -eu
case "$*" in
    "--no-optional-locks -C . status "*) exit 0 ;;
    "--no-optional-locks -C . rev-parse --verify HEAD") echo "$SOURCE" ;;
    *) exit 1 ;;
esac
"#,
    );
    let gh = dir.file(
        "gh",
        r#"#!/bin/sh
set -eu
case "$3" in
    */git/matching-refs/tags/*) echo '[]' ;;
    */releases/tags/*) cat release ;;
    *) exit 1 ;;
esac
"#,
    );
    let node = dir.file(
        "node",
        r#"#!/bin/sh
set -eu
[ "$2" = compiler-cache-list ] && [ "$3" = unit ] || exit 1
echo '[]' > "$4"
"#,
    );
    for exe in [git, node, gh] {
        fs::set_permissions(exe, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let source = "a".repeat(40);
    let tag = format!("lean-modules-{source}");
    dir.file(
        "release",
        json!({"tag_name":tag,"draft":false,"assets":[]}).to_string(),
    );
    let run = |plan: &Value, resume: bool, success: bool| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
        cmd.env_clear()
            .current_dir(&dir.0)
            .arg("compiler-pending-shards")
            .arg(dir.file("plan", plan.to_string()))
            .env("PATH", format!("{}:/usr/bin:/bin", dir.0.display()))
            .env("SOURCE", &source);
        if resume {
            cmd.arg("--resume");
        }
        let result = cmd.output().unwrap();
        assert_eq!(result.status.success(), success, "{result:?}");
        if !success {
            assert!(result.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice::<Value>(&result.stdout).unwrap()
    };
    let mut plan = json!({"source":source,"version":tag,"schema":"lean-module-shards-v1","kind":"compiler",
        "mathlib":"mathlib","targets":{},"shards":{},"inherited":{},"lanes":[["A"],["B"],["C"]],
        "compiler_dag":{"units":{},"seeds":{"owners":{},"rows":{}}}});
    for (name, deps) in [("A", json!([])), ("B", json!(["A"])), ("C", json!(["B"]))] {
        let key = format!("mathlib-{name}.tar.gz");
        plan["targets"][name] = json!({"shard":name,"key":name});
        plan["shards"][name] =
            json!({"key":key,"asset":key,"members":[name],"fingerprint":"b".repeat(64)});
        plan["compiler_dag"]["units"][name] = json!({"deps":deps,"members":[name]});
    }
    let mut warm = plan["shards"]["B"].clone();
    warm["version"] = json!(tag);
    warm["sha256"] = json!("c".repeat(64));
    warm["bytes"] = json!(120);
    plan["inherited"]["B"] = warm.clone();
    let layout = |value: &Value, lane: &str, receipts: Value, ok: bool| {
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .current_dir(&dir.0)
            .arg("compiler-lane-layout")
            .arg(dir.file("lane-plan", value.to_string()))
            .arg(lane)
            .arg(dir.file("receipts", receipts.to_string()))
            .env("PATH", format!("{}:/usr/bin:/bin", dir.0.display()))
            .env("SOURCE", &source)
            .output()
            .unwrap();
        assert_eq!(result.status.success(), ok, "{result:?}");
        if !ok {
            assert!(result.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice::<Value>(&result.stdout).unwrap()
    };
    let mut task = plan.clone();
    task["lanes"] = json!([["C", "B"], ["A"]]);
    let expected = json!({"lane":0,"assigned":["C","B"],"pending":["C"],"splits":{},
        "shards":{"C":task["shards"]["C"],"B":task["shards"]["B"]},"complete":{"B":warm}});
    assert_eq!(layout(&task, "0", json!({}), true), expected);
    for lane in ["-1", "2", "1.5"] {
        layout(&task, lane, json!({}), false);
    }
    layout(&task, "0", json!({"unknown":{}}), false);
    task["lanes"][0] = json!(["C", "C"]);
    layout(&task, "0", json!({}), false);
    task["lanes"][0] = json!(["unknown"]);
    layout(&task, "0", json!({}), false);
    task["lanes"][0] = json!(["B"]);
    task["compiler_dag"]["coherent"] = json!(true);
    let done = layout(&task, "0", json!({}), true);
    assert_eq!(done["pending"], json!([]));
    assert_eq!(done["shards"], json!({"B":warm}));
    let run_lane = |plan: &Value| {
        Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .current_dir(&dir.0)
            .arg("run-compiler-shard-lane")
            .arg(dir.file("lane-plan", plan.to_string()))
            .arg("0")
            .arg(dir.file("receipts", "{}"))
            .env("PATH", format!("{}:/usr/bin:/bin", dir.0.display()))
            .env("SOURCE", &source)
            .output()
            .unwrap()
    };
    let empty = run_lane(&task);
    assert!(empty.status.success(), "{empty:?}");
    let batch = |input: &Value, assignment: Value, expected: bool| {
        let receipt = dir.0.join("batch-result.json");
        let prior = fs::read(&receipt).ok();
        let out = Command::new(
            std::env::var_os("STAGED_PUBLICATION_BINARY")
                .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into()),
        )
        .env_clear()
        .current_dir(&dir.0)
        .arg("run-compiler-shard-batch")
        .arg(dir.file("batch-plan", input.to_string()))
        .arg(dir.file("batch-assignment", assignment.to_string()))
        .arg(dir.file("receipts", "{}"))
        .arg(&receipt)
        .env("PATH", format!("{}:/usr/bin:/bin", dir.0.display()))
        .env("SOURCE", &source)
        .output()
        .unwrap();
        assert_eq!(out.status.success(), expected, "{out:?}");
        if let Some(bytes) = prior {
            assert!(!expected);
            assert_eq!(fs::read(&receipt).unwrap(), bytes);
            return;
        }
        assert_eq!(receipt.exists(), expected);
        if expected {
            assert_eq!(
                serde_json::from_slice::<Value>(&fs::read(&receipt).unwrap()).unwrap(),
                json!({"lanes":assignment})
            );
            fs::remove_file(receipt).unwrap();
        }
    };
    batch(&task, json!([0]), true);
    batch(&task, json!([0, 1]), false);
    for invalid in [
        json!([]),
        json!([0, 0]),
        json!([0, 2]),
        json!([-1]),
        json!(["0"]),
    ] {
        batch(&task, invalid, false);
    }
    batch(&plan, json!([0]), false);
    fs::create_dir_all(dir.0.join("tools/scripts/worktree")).unwrap();
    fs::create_dir_all(dir.0.join("Meta")).unwrap();
    dir.file(
        "Meta/tools-release.json",
        json!({"sha256":"d".repeat(64)}).to_string(),
    );
    dir.file(
        "tools/scripts/worktree/lean_module_cache.py",
        r#"import sys
from pathlib import Path
assert sys.argv[1] == "worker"
lane = sys.argv[sys.argv.index("--lane") + 1]
assert Path(sys.argv[sys.argv.index("--output") + 1]).name == "compiler-shards-" + lane
with open("lanes", "a") as log:
    print(lane, file=log)
sys.exit(1 if lane == "2" else 0)
"#,
    );
    dir.file("tools/.release-sha256", "e".repeat(64));
    batch(&plan, json!([0]), false);
    dir.file("tools/.release-sha256", format!("{}\n", "d".repeat(64)));
    batch(&plan, json!([0, 3]), false);
    let mut malformed = plan.clone();
    malformed["compiler_dag"]["coherent"] = json!("false");
    batch(&malformed, json!([0]), false);
    let existing = dir.file("batch-result.json", "original");
    batch(&plan, json!([1]), false);
    fs::remove_file(existing).unwrap();
    batch(&task, json!([0]), true);
    assert!(!dir.0.join("lanes").exists());
    batch(&plan, json!([1, 0]), true);
    batch(&plan, json!([0, 2, 1]), false);
    assert_eq!(
        fs::read_to_string(dir.0.join("lanes")).unwrap(),
        "1\n0\n0\n2\n"
    );
    assert_eq!(
        serde_json::from_slice::<Value>(&empty.stdout).unwrap(),
        json!({"compiled_modules":0,"saved_shards":0})
    );
    for lanes in [json!([["B"], ["B"]]), json!([["C"]]), json!([["B", "C"]])] {
        let mut invalid = task.clone();
        invalid["lanes"] = lanes;
        let result = run_lane(&invalid);
        assert!(
            !result.status.success() && result.stdout.is_empty(),
            "{result:?}"
        );
    }
    let pending =
        json!({"lanes":[0,2],"units":["A","B","C"],"lane_units":{"0":["A"],"2":["A","B","C"]}});
    assert_eq!(run(&plan, false, true), pending);
    let resumed = run(&plan, true, true);
    assert_eq!(
        resumed["pending"],
        json!({"lanes":[0,2],"units":["A","C"],"lane_units":{"0":["A"],"2":["A","C"]}})
    );
    let dag = &resumed["resume_plan"]["compiler_dag"];
    assert_eq!(dag["units"]["C"]["deps"], json!(["A"]));
    assert_eq!(dag["units"]["A"]["next"], json!(["C"]));
    assert!(dag["units"].get("B").is_none());
    let owner = format!("{tag}/mathlib-B.tar.gz");
    assert_eq!(dag["seeds"]["owners"]["B"], owner);
    assert_eq!(dag["seeds"]["rows"][owner], warm);
    plan["compiler_dag"]["coherent"] = json!(true);
    let resumed = run(&plan, true, true);
    assert_eq!(resumed["resume_plan"], plan);
    let mut coherent = pending;
    coherent["receipts"] = json!({});
    assert_eq!(resumed["pending"], coherent);
    plan["compiler_dag"]["units"]["A"]["deps"] = json!(["C"]);
    run(&plan, true, false);
    plan["compiler_dag"]["coherent"] = json!(false);
    run(&plan, true, false);
    plan["source"] = json!("b".repeat(40));
    run(&plan, false, false);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn compiler_unit_receipts() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Fixture::new("unit-receipts");
    let source = "d".repeat(40);
    let version = format!("lean-modules-{source}");
    let git = dir.file(
        "git",
        r#"#!/bin/sh
set -eu
case "$*" in
    "--no-optional-locks -C . status "*) exit 0 ;;
    "--no-optional-locks -C . rev-parse --verify HEAD") echo "$SOURCE" ;;
    *) exit 1 ;;
esac
"#,
    );
    let node = dir.file(
        "node",
        r#"#!/bin/sh
set -eu
[ "$2" = compiler-cache-list ] && [ "$3" = unit ] || exit 1
cp units "$4"
"#,
    );
    let gh = dir.file(
        "gh",
        r#"#!/bin/sh
set -eu
case "$3" in
    */git/matching-refs/tags/*) cat refs ;;
    */releases/tags/*-part-10000009) cat release ;;
    *) exit 1 ;;
esac
"#,
    );
    for exe in [git, node, gh] {
        fs::set_permissions(exe, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let run = |plan: &Value| {
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .current_dir(&dir.0)
            .arg("compiler-receipts")
            .arg(dir.file("plan", plan.to_string()))
            .env("PATH", format!("{}:/usr/bin:/bin", dir.0.display()))
            .env("SOURCE", &source)
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        serde_json::from_slice::<Value>(&result.stdout).unwrap()
    };
    let mut plan = json!({"schema":"lean-module-shards-v1","kind":"compiler","version":version,"source":source});
    assert_eq!(run(&plan), json!({}));
    plan["compiler_dag"] = json!({"units":{},"coherent":true});
    assert_eq!(run(&plan), json!({}));
    let key = "e".repeat(64);
    let asset = format!("compiler-unit-{key}.tar.gz");
    let tag = format!("{version}-part-10000009");
    let digest = "b".repeat(64);
    plan["compiler_dag"] =
        json!({"units":{(key.clone()):{"asset":asset,"members":["C","A"],"part":10000002}}});
    dir.file(
        "units",
        json!([{"id":key,"sha256":digest,"bytes":12}]).to_string(),
    );
    let mut row = json!({"key":asset,"asset":asset,"fingerprint":key,"members":["A","C"],"artifact_kind":"compiler","version":"actions-cache","sha256":digest,"bytes":12});
    assert_eq!(run(&plan), json!({(key.clone()):row}));
    dir.file("units", "[]");
    dir.file(
        "refs",
        json!([{"ref":format!("refs/tags/{tag}")}]).to_string(),
    );
    dir.file("release",json!({"tag_name":tag,"draft":false,"assets":[{"name":asset,"digest":format!("sha256:{digest}"),"state":"uploaded","size":52}]}).to_string());
    row["version"] = json!(tag);
    row["bytes"] = json!(52);
    for part in [10000009, 10000002, 10000001] {
        plan["compiler_dag"]["units"][&key]["part"] = json!(part);
        assert_eq!(
            run(&plan),
            if part == 10000001 {
                json!({})
            } else {
                json!({(key.clone()):row})
            }
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn stage_candidate_before_final_publication() {
    use std::os::unix::fs::PermissionsExt;
    let source = "a".repeat(40);
    let repo = "the-omega-institute/trureturing";
    for (case, writes, ok) in [
        ("initial", "upload\ncache\n", true),
        ("cold", "upload\ncache\n", true),
        ("cold-report", "upload\ncache\n", true),
        ("cold-split", "upload\ncache\n", true),
        ("cold-legacy", "upload\ncache\n", true),
        ("cold-changed", "", false),
        ("cold-repeated", "", false),
        ("cold-coherent", "", false),
        ("cold-dag", "upload\ncache\n", true),
        ("cold-dag-stale", "", false),
        ("cold-dag-missing", "", false),
        ("cold-dag-cycle", "", false),
        ("cold-dag-physical", "upload\ncache\n", true),
        ("cold-dag-physical-stale", "", false),
        ("cold-dag-physical-partial", "", false),
        ("cold-dag-physical-bad-header", "", false),
        ("cold-inherited", "upload\ncache\n", true),
        ("cold-resume", "cache\n", true),
        ("concurrent", "upload\ncache\n", true),
        ("report", "upload\ncache\n", true),
        ("created", "create\nupload\ncache\n", true),
        ("resume", "cache\n", true),
        ("final", "upload\ncache\n", true),
        ("starter", "delete\nupload\ncache\n", true),
        ("occupied", "", false),
        ("conflict", "", false),
        ("corrupt", "upload\n", false),
        ("bad-source", "", false),
        ("bad-tag", "", false),
        ("unprotected", "", false),
        ("missing", "", false),
        ("cache-unavailable", "upload\ncache\n", true),
    ] {
        let dir = Fixture::new(&format!("stage-{case}"));
        let report = matches!(case, "report" | "cold-report");
        let suffix = if report { "-report" } else { "" };
        let kind = if report { "report" } else { "compiler" };
        let tag = format!("lean-modules-{source}{suffix}");
        let schema = "lean-module-shards-v1";
        let fingerprint = format!(
            "{:x}",
            Sha256::digest(
                serde_json::to_vec(&json!([[schema, kind], "mathlib", [["A", "key"]]])).unwrap()
            )
        );
        let digest = "b".repeat(64);
        let owner = if case == "created" {
            format!("lean-modules-{}", "c".repeat(40))
        } else {
            tag.clone()
        };
        let mut index = json!({"schema":schema,"source":source,"kind":kind,"version":tag,"mathlib":"mathlib",
            "targets":{"A":{"key":"key","shard":"one"}},"shards":{"one":{"members":["A"],"key":"abc","version":owner,
            "asset":"a.tar.gz","bytes":31,"sha256":digest,"fingerprint":fingerprint}}});
        if report {
            index["compiler_version"] = json!(format!("lean-modules-{source}"));
        }
        let mut plan = index.clone();
        plan["inherited"] = json!({});
        let cold = case.starts_with("cold");
        if cold {
            plan["source_only"] = json!(true);
            if case == "cold-inherited" {
                plan["inherited"] = index["shards"].clone();
            }
            if matches!(case, "cold-coherent" | "cold-resume") {
                plan["compiler_dag"] = json!({"coherent":true});
                if case == "cold-resume" {
                    index["compiler_imports_verified"] = json!(1);
                }
            }
            for k in ["bytes", "sha256", "version"] {
                plan["shards"]["one"].as_object_mut().unwrap().remove(k);
            }
        }
        let split = matches!(
            case,
            "cold-split" | "cold-legacy" | "cold-changed" | "cold-repeated"
        );
        if split {
            let mut row = index["shards"]["one"].clone();
            row["asset"] = json!("mathlib-child.tar.gz");
            row["key"] = row["asset"].clone();
            row["artifact_kind"] = json!("compiler");
            index["targets"]["A"]["shard"] = json!("child");
            index["shards"] = json!({"child":row});
        }
        let physical = case.starts_with("cold-dag-physical");
        if case.starts_with("cold-dag") {
            let hash = |v: Value| format!("{:x}", Sha256::digest(serde_json::to_vec(&v).unwrap()));
            let parent = "f".repeat(64);
            let unit = "1".repeat(64);
            let parent_digest = "2".repeat(64);
            let selected = "3".repeat(64);
            let id = hash(json!([
                "lean-compiler-checkpoint-v3",
                unit,
                [[parent, parent, parent_digest]]
            ]));
            let deps = if case == "cold-dag-cycle" {
                vec![&unit]
            } else {
                vec![]
            };
            plan["compiler_dag"] = json!({"coherent":true,"units":{
                (parent.clone()):{"deps":deps,"members":["Base"]},
                (unit.clone()):{"deps":[parent],"members":["A"],"context":true}
            },"seeds":{"owners":{},"rows":{}}});
            let changed = if case == "cold-dag-stale" {
                "4".repeat(64)
            } else {
                parent_digest
            };
            let mut cache = vec![json!({"id":id,"sha256":selected,"bytes":44})];
            if case != "cold-dag-missing" {
                cache.push(json!({"id":parent,"sha256":changed,"bytes":55}));
            }
            cache.push(json!({"id":id,"sha256":"5".repeat(64),"bytes":44}));
            index["compiler_imports_verified"] = json!(1);
            let assembly = hash(json!([fingerprint, [["A", selected]]]));
            if physical {
                cache.retain(|entry| entry["id"] == parent);
                plan["mathlib_version"] = json!("v4.29.0");
                plan["shards"]["one"]["key"] = json!("v4.29.0-one.tar.gz");
                index["shards"]["one"]["key"] = plan["shards"]["one"]["key"].clone();
                if case == "cold-dag-physical-partial" {
                    plan["compiler_dag"]["units"][&unit]["members"] = json!(["A", "B"]);
                }
                let cache_id = if case == "cold-dag-physical-stale" {
                    "7".repeat(64)
                } else {
                    id
                };
                let members=json!({"A":{"compiler_assembly":{"group":"one","origins":{(unit):[cache_id,selected,44]}}}}).to_string();
                let mut builder = tar::Builder::new(flate2::write::GzEncoder::new(
                    Vec::new(),
                    flate2::Compression::default(),
                ));
                let mut header = tar::Header::new_gnu();
                header.set_size(members.len() as u64);
                header.set_mode(0o644);
                let filename = if case == "cold-dag-physical-bad-header" {
                    "other.json"
                } else {
                    "shard-members.json"
                };
                builder
                    .append_data(&mut header, filename, members.as_bytes())
                    .unwrap();
                let compressed = builder.into_inner().unwrap().finish().unwrap();
                index["shards"]["one"]["bytes"] = json!(compressed.len());
                index["shards"]["one"]["sha256"] =
                    json!(format!("{:x}", Sha256::digest(&compressed)));
                dir.file("physical", compressed);
            }
            dir.file("units", json!(cache).to_string());
            let address = hash(json!([index["shards"]["one"]["key"], assembly]));
            index["shards"]["one"]["assembly"] = json!(assembly);
            index["shards"]["one"]["asset"] = json!(format!("compiler-shard-{address}.tar.gz"));
        }
        let data = serde_json::to_vec(&index).unwrap();
        let hash = format!("{:x}", Sha256::digest(&data));
        dir.file("plan", plan.to_string());
        dir.file(
            "partials",
            if case == "resume" {
                String::from("unused")
            } else {
                index["shards"].to_string()
            },
        );
        dir.file("data", &data);
        let receipt = &index["shards"][if split { "child" } else { "one" }];
        let shard = json!({"id":7,"name":receipt["asset"],"label":fingerprint,"state":"uploaded","size":receipt["bytes"],"digest":format!("sha256:{}",receipt["sha256"].as_str().unwrap())});
        let candidate = json!({"name":"candidate-index.json","id":11,"state":"uploaded","size":data.len(),"digest":format!("sha256:{hash}")});
        let release = |tag: &str, rows: &[Value]| json!({"tag_name":tag,"id":10,"assets":rows,"draft":false,"prerelease":false});
        dir.file(
            "prior",
            release(&owner, std::slice::from_ref(&shard)).to_string(),
        );
        let mut entries = if matches!(
            case,
            "created" | "missing" | "cold-dag-stale" | "cold-dag-missing"
        ) {
            vec![]
        } else {
            vec![shard]
        };
        if matches!(case, "starter" | "occupied") {
            entries.push(json!({"name":"candidate-index.json","id":14,"state":"starter","size":u64::from(case=="occupied")}));
        }
        if split {
            let identity = if case == "cold-legacy" {
                fingerprint.clone()
            } else {
                format!(
                    "{:x}",
                    Sha256::digest(serde_json::to_vec(&json!(["one", fingerprint])).unwrap())
                )
            };
            let members = match case {
                "cold-changed" => vec!["B"],
                "cold-repeated" => vec!["A", "A"],
                _ => vec!["A"],
            };
            let body = json!({"group":"one","fingerprint":fingerprint,"layout":{"child":members}})
                .to_string();
            dir.file("split", &body);
            entries.push(json!({"name":format!("split-{identity}.json"),"id":15,"size":body.len(),"state":"uploaded","digest":format!("sha256:{:x}",Sha256::digest(body.as_bytes()))}));
        }
        if matches!(case, "resume" | "final" | "conflict" | "cold-resume") {
            let mut stored = candidate.clone();
            if case == "conflict" {
                plan["targets"]["A"]["key"] = json!("changed");
                dir.file("plan", plan.to_string());
            }
            if case == "final" {
                stored["name"] = json!("index.json");
            }
            entries.push(stored);
        }
        dir.file("before", release(&tag, &entries).to_string());
        dir.file("after", release(&tag, &[candidate]).to_string());
        dir.file("reference",json!({"ref":format!("refs/tags/{tag}"),"object":{"type":"commit","sha":if case=="bad-tag" {"bad"} else {&source}}}).to_string());
        let git = dir.file(
            "git",
            r#"#!/bin/sh
set -eu
case "$*" in
    "--no-optional-locks -C . status "*) exit 0 ;;
    "--no-optional-locks -C . rev-parse --verify HEAD") echo "$SOURCE"; exit 0 ;;
esac
[ "$1" = rev-parse ]
echo "$SOURCE"
"#,
        );
        let gh=dir.file("gh",r#"#!/bin/sh
set -eu
if [ "$1" = release ]; then
    [ "$2" = upload ] && [ "$3" = "$TAG" ] && [ "$4" = -R ] && [ "$5" = the-omega-institute/trureturing ] || exit 25
    [ "$(basename "$6")" = candidate-index.json ]
    cmp "$6" data
    echo upload >> writes
    if [ "$CASE" = concurrent ]; then exit 1; fi
    exit 0
fi
case "$3" in
    */git/matching-refs/tags/*) [ "$CASE" != cold-inherited ] && [ "$CASE" != cold-resume ] || exit 42; echo '[]' ;;
    */releases/assets/15) cat split ;;
    */releases/assets/7) [ "$7" = "Range: bytes=0-$(($(wc -c < physical)-1))" ]; cat physical ;;
    */git/ref/tags/*) cat reference ;;
    */releases/tags/lean-modules-c*) cat prior ;;
    */releases/tags/*)
        if grep -q upload writes; then cat after
        elif [ "$CASE" = created ] && ! grep -q create writes; then echo '(HTTP 404)' >&2; exit 1
        else cat before; fi ;;
    */releases)
        [ "$5" = POST ]
        echo create >> writes
        cat before ;;
    */releases/assets/14) [ "$5" = DELETE ]; echo delete >> writes ;;
    */releases/assets/11)
        if [ "$CASE" = corrupt ]; then echo different; else cat data; fi ;;
    *) exit 31 ;;
esac
"#);
        let node = dir.file(
            "node",
            r#"#!/bin/sh
set -eu
if [ "$2" = compiler-cache-list ]; then
    [ "$3" = unit ]
    cp units "$4"
    exit 0
fi
[ "$2" = module-put ]
[ "$3" = "$KEY" ]
[ "$4" = "$HASH" ]
cmp "$5" data
echo cache >> writes
[ "$CASE" != cache-unavailable ]
"#,
        );
        for exe in [git, gh, node] {
            fs::set_permissions(exe, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let output = dir.file("output", "");
        let log = dir.file("writes", "");
        let workflow = if report { "report" } else { "cache" };
        if case.starts_with("cold-dag") {
            let run = |head: &str| {
                Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
                    .env_clear()
                    .current_dir(&dir.0)
                    .args(["compiler-receipts", "plan"])
                    .env("CASE", case)
                    .env("SOURCE", head)
                    .env("PATH", format!("{}:/usr/bin:/bin", dir.0.display()))
                    .env("LEAN_MODULE_ACTIONS_CACHE", "1")
                    .output()
                    .unwrap()
            };
            let wrong = run("wrong");
            assert!(!wrong.status.success() && wrong.stdout.is_empty());
            let got = run(&source);
            if matches!(case, "cold-dag-cycle" | "cold-dag-physical-bad-header") {
                assert!(!got.status.success() && got.stdout.is_empty());
            } else {
                assert!(got.status.success(), "{case}: {got:?}");
                let result: Value = serde_json::from_slice(&got.stdout).unwrap();
                let unit = &result["1".repeat(64)];
                if matches!(case, "cold-dag" | "cold-dag-physical") {
                    assert_eq!(unit["sha256"], "3".repeat(64));
                    assert_eq!(unit["bytes"], 44);
                    assert_eq!(unit["members"], json!(["A"]));
                    assert_eq!(unit["version"], "actions-cache");
                    assert_eq!(unit["fingerprint"], "1".repeat(64));
                    assert_eq!(unit.get("physical").is_some(), physical);
                    if physical {
                        let owner = &unit["physical"][0];
                        assert_eq!(owner["version"], tag);
                        assert_eq!(owner["asset"], index["shards"]["one"]["asset"]);
                        assert_eq!(owner["origins"]["1".repeat(64)][0], unit["cache_id"]);
                        assert_eq!(owner["sha256"], index["shards"]["one"]["sha256"]);
                    }
                } else {
                    assert!(unit.is_null(), "{case}");
                }
            }
            assert_eq!(fs::read_to_string(&log).unwrap(), "");
        }
        let result = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"))
            .env_clear()
            .current_dir(&dir.0)
            .args(if cold {
                vec!["stage-module-index", "plan"]
            } else {
                vec!["stage-module-index", "plan", "partials"]
            })
            .env("CASE", case)
            .env(
                "SOURCE",
                if case == "bad-source" {
                    "wrong"
                } else {
                    &source
                },
            )
            .env("TAG", &tag)
            .env("PATH", format!("{}:/usr/bin:/bin", dir.0.display()))
            .env("LEAN_MODULE_ACTIONS_CACHE", "1")
            .env("GITHUB_OUTPUT", &output)
            .env("KEY", format!("lean-module-index-{source}{suffix}"))
            .env("HASH", &hash)
            .env("GITHUB_REPOSITORY", repo)
            .env("GITHUB_EVENT_NAME", "workflow_dispatch")
            .env("GITHUB_REF", "refs/heads/dev")
            .env(
                "GITHUB_REF_PROTECTED",
                if case == "unprotected" {
                    "false"
                } else {
                    "true"
                },
            )
            .env(
                "GITHUB_WORKFLOW_REF",
                format!("{repo}/.github/workflows/{workflow}-release-publish.yml@refs/heads/dev"),
            )
            .env("STRATALINT_CACHE_WRITES", "true")
            .output()
            .unwrap();
        assert_eq!(
            result.status.code(),
            Some(if ok { 0 } else { 1 }),
            "{case} {result:?}"
        );
        assert_eq!(
            fs::read_to_string(log).unwrap(),
            writes,
            "{case} {result:?}"
        );
        assert_eq!(result.stdout, if ok { data } else { vec![] }, "{case}");
        let expected = match case {
            "report" | "cold-report" => format!("report_sha256={hash}\n"),
            "resume" | "final" | "cold-resume" => format!("candidate_sha256={hash}\n"),
            _ => String::new(),
        };
        assert_eq!(fs::read_to_string(output).unwrap(), expected, "{case}");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn promote_verified_indexes_without_live_writes() {
    use std::os::unix::fs::PermissionsExt;
    let source = "a".repeat(40);
    let previous = "b".repeat(40);
    let tag = format!("lean-modules-{source}");
    for (case, kind, writes, success) in [
        (
            "initial",
            "compiler",
            "page\nclear\nsplit\nupload\nlabel\n",
            true,
        ),
        (
            "bad-layout",
            "compiler",
            "page\nclear\nupload\nlabel\n",
            true,
        ),
        (
            "wrong-key",
            "compiler",
            "page\nclear\nupload\nlabel\n",
            true,
        ),
        (
            "wrong-label",
            "compiler",
            "page\nsplit\nupload\nlabel\n",
            true,
        ),
        ("lost-page", "compiler", "page\n", false),
        ("lost-clear", "compiler", "page\nclear\n", false),
        ("retry", "compiler", "", true),
        ("repair", "compiler", "label\n", true),
        ("recover", "compiler", "delete\nupload\nlabel\n", true),
        ("conflict", "compiler", "", false),
        ("missing", "compiler", "", false),
        ("bad-shard", "compiler", "", false),
        ("digest", "compiler", "", false),
        ("fork", "compiler", "", false),
        ("unprotected", "compiler", "", false),
        ("wrong-ref", "compiler", "", false),
        ("corrupt", "compiler", "upload\n", false),
        ("lost-label", "compiler", "upload\nlabel\n", false),
        ("report-pair", "report", "", false),
        ("unrelated", "report", "", false),
        ("report", "report", "page\nupload\nlabel\n", true),
        ("audit", "report", "", true),
    ] {
        let dir = Fixture::new(case);
        let report = kind == "report";
        let version = if report {
            format!("{tag}-report")
        } else {
            tag.clone()
        };
        let label = format!("verified-{kind}-index");
        let hash = "1".repeat(64);
        let mathlib = "c".repeat(40);
        let address = format!(
            "{:x}",
            Sha256::digest(
                serde_json::to_vec(&json!([
                    "lean-module-shards-v1",
                    mathlib,
                    [["Module", "key"]]
                ]))
                .unwrap()
            )
        );
        let index = json!({"source":source,"version":version,"schema":"lean-module-shards-v1","kind":kind,"mathlib":mathlib,
            "compiler_version":if case=="report-pair" {"bad"} else {&tag},
            "targets":{"Module":{"shard":"M","key":if case=="wrong-key"{"other"}else{"key"}}},
            "shards":{"M":{"version":version,"asset":"M.tar.gz","bytes":31,"sha256":hash,"fingerprint":address,"members":["Module"]}}});
        let bytes = serde_json::to_vec(&index).unwrap();
        let digest = format!("{:x}", Sha256::digest(&bytes));
        let prepared = json!({"id":11,"name":"candidate-index.json","state":"uploaded","size":bytes.len(),"digest":format!("sha256:{digest}")});
        let mut final_item = prepared.clone();
        final_item["name"] = json!("index.json");
        final_item["id"] = json!(12);
        let mut rows = vec![prepared];
        let pending = matches!(
            case,
            "initial"
                | "bad-layout"
                | "wrong-key"
                | "wrong-label"
                | "lost-clear"
                | "audit"
                | "conflict"
        );
        let mut shard = json!({"id":13,"name":"M.tar.gz","state":"uploaded","size":if case=="bad-shard"{11}else{31},"digest":format!("sha256:{hash}")});
        shard["label"] = Value::Null;
        dir.file("cleared", shard.to_string());
        if pending {
            shard["label"] = json!(if case == "wrong-label" {
                &hash
            } else {
                &address
            });
            let split = json!({"layout":{"M":[if case=="bad-layout"{"Other"}else{"Module"}]},"fingerprint":address}).to_string();
            dir.file("split", &split);
            let mut layout = json!({"id":14,"name":format!("split-{address}.json"),"state":"uploaded","size":split.len(),"digest":format!("sha256:{:x}",Sha256::digest(split.as_bytes()))});
            layout["label"] = Value::Null;
            dir.file("split-clear", layout.to_string());
            layout["label"] = json!(address);
            dir.file("layout", layout.to_string());
            dir.file("shard", shard.to_string());
            rows.push(layout);
        }
        if case != "missing" {
            rows.push(shard);
        }
        let repo = "https://github.com/the-omega-institute/trureturing";
        let title = format!(
            "{} · aaaaaaaa",
            if report {
                "Lean module report"
            } else {
                "Lean compilation cache"
            }
        );
        let body = format!(
            "[Download the latest Truth snapshot and DAG]({repo}/releases/latest) · [Download the full index (index.json)]({repo}/releases/download/{version}/index.json) · [View source (aaaaaaaa)]({repo}/tree/{source})\n\n**1** modules across **1** shards. This release publishes **1** and reuses **0** from earlier releases.\n\n### Downloads for this release\n\n| File | Modules | Compressed size |\n| --- | ---: | ---: |\n| [M.tar.gz]({repo}/releases/download/{version}/M.tar.gz) | 1 | 0.00 MiB |\n\nTo download a module, find `targets[module].shard` in the index. Use `shards[shard].version` and `.asset` to locate its file."
        );
        dir.file("title", &title);
        dir.file("body", &body);
        dir.file(
            "page",
            json!({"id":10,"tag_name":version,"name":title,"body":body}).to_string(),
        );
        let stale = pending || matches!(case, "report" | "lost-page");
        let catalog = |rows: &[Value]| json!({"id":10,"tag_name":version,"draft":false,"prerelease":false,"assets":rows,"name":title,"body":if stale{""}else{&body}});
        let mut complete = rows.clone();
        complete.push(final_item.clone());
        dir.file("after", catalog(&complete).to_string());
        if case == "repair" {
            rows.push(final_item.clone());
        }
        final_item["label"] = json!(label);
        if matches!(case, "retry" | "audit") {
            rows.push(final_item.clone());
        }
        if case == "recover" {
            rows.push(json!({"name":"index.json","id":12,"state":"starter","size":0}));
        }
        if case == "conflict" {
            rows.push(json!({"name":"index.json","id":12,"state":"uploaded","size":1}));
        }
        if case == "lost-label" {
            final_item["label"] = json!("");
        }
        dir.file("ready", final_item.to_string());
        dir.file("before", catalog(&rows).to_string());
        dir.file("data", &bytes);
        dir.file("reference",json!({"ref":format!("refs/tags/{version}"),"object":{"type":"commit","sha":if case=="wrong-ref"{&previous}else{&source}}}).to_string());
        let mock=dir.file("gh",r#"#!/bin/sh
set -eu
if [ "$1" = release ]; then
    [ "$2" = upload ] && [ "$3" = "$TAG" ] && [ "$4" = -R ] && [ "$5" = the-omega-institute/trureturing ] || exit 25
    cmp "$6" "$FIX/data"
    echo upload >> "$FIX/writes"
    exit 0
fi
[ "$1" = api ]
case "$3" in
    */git/ref/tags/*) cat "$FIX/reference" ;;
    */releases/tags/lean-modules-b*) cat "$FIX/old" ;;
    */releases/tags/*)
        if grep -q upload "$FIX/writes"; then cat "$FIX/after"; else cat "$FIX/before"; fi ;;
    */releases/assets/11) cat "$FIX/data" ;;
    */releases/10)
        [ "$5" = PATCH ]
        [ "$7" = "name=$(cat "$FIX/title")" ]
        [ "$9" = "body=$(cat "$FIX/body")" ]
        echo page >> "$FIX/writes"
        if [ "$CASE" = lost-page ]; then cat "$FIX/before"; else cat "$FIX/page"; fi ;;
    */releases/assets/13)
        if [ "$#" = 3 ]; then cat "$FIX/shard"; exit 0; fi
        [ "$5" = PATCH ] && [ "$7" = label= ] || exit 33
        echo clear >> "$FIX/writes"
        if [ "$CASE" = lost-clear ]; then cat "$FIX/ready"; else cat "$FIX/cleared"; fi ;;
    */releases/assets/14)
        if [ "$#" = 3 ]; then cat "$FIX/layout"; exit 0; fi
        if [ "$5" = PATCH ]; then
            [ "$7" = label= ]
            echo split >> "$FIX/writes"
            cat "$FIX/split-clear"
        else cat "$FIX/split"; fi ;;
    */releases/assets/12)
        case "$5" in
            DELETE) echo delete >> "$FIX/writes" ;;
            PATCH) [ "$7" = "label=$LABEL" ]; echo label >> "$FIX/writes"; cat "$FIX/ready" ;;
            *) if [ "$CASE" = corrupt ]; then echo bad; else cat "$FIX/data"; fi ;;
        esac ;;
    */branches/dev) printf '{"protected":true,"commit":{"sha":"%s"}}' "$SOURCE" ;;
    */compare/*) printf '{"merge_base_commit":{"sha":"%s"}}' "$BASE" ;;
    *) exit 31 ;;
esac
"#);
        let git = dir.file(
            "git",
            r#"#!/bin/sh
set -eu
case "$1" in
    -c) printf '%s\trefs/tags/lean-modules-%s-report\n' "$OLD" "$OLD" ;;
    rev-list) echo "$OLD" ;;
    init|fetch) ;;
    *) exit 29 ;;
esac
"#,
        );
        for exe in [mock, git] {
            fs::set_permissions(exe, fs::Permissions::from_mode(0o755)).unwrap();
        }
        dir.file("old",json!({"tag_name":format!("lean-modules-{previous}-report"),"draft":false,"prerelease":false,"assets":[final_item]}).to_string());
        let log = dir.file("writes", "");
        let repo = if case == "fork" {
            "other/project"
        } else {
            "the-omega-institute/trureturing"
        };
        let workflow = if report { "report" } else { "cache" };
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
        cmd.env_clear().arg("promote-module-index");
        if case == "audit" {
            cmd.arg("--check-published");
        }
        let result = cmd
            .current_dir(&dir.0)
            .args([kind, &version])
            .env("PATH", format!("{}:/usr/bin:/bin", dir.0.display()))
            .env("FIX", &dir.0)
            .env("CASE", case)
            .env("LABEL", label)
            .env("TAG", &version)
            .env("SOURCE", &source)
            .env("OLD", &previous)
            .env(
                "BASE",
                if case == "unrelated" {
                    &source[..5]
                } else {
                    &previous
                },
            )
            .env("GITHUB_REPOSITORY", repo)
            .env("GITHUB_EVENT_NAME", "workflow_dispatch")
            .env("GITHUB_REF", "refs/heads/dev")
            .env(
                "GITHUB_REF_PROTECTED",
                if case == "unprotected" {
                    "false"
                } else {
                    "true"
                },
            )
            .env(
                "GITHUB_WORKFLOW_REF",
                format!("{repo}/.github/workflows/{workflow}-release-publish.yml@refs/heads/dev"),
            )
            .env("STRATALINT_CACHE_WRITES", "true")
            .env(
                format!("LEAN_{}_VERIFIED_INDEX_SHA256", kind.to_uppercase()),
                if case == "digest" { &hash } else { &digest },
            )
            .output()
            .unwrap();
        assert_eq!(
            result.status.code(),
            Some(if success { 0 } else { 1 }),
            "{case}: {result:?}"
        );
        assert_eq!(
            fs::read_to_string(&log).unwrap(),
            writes,
            "{case}: {result:?}"
        );
        if success {
            let status = if case == "audit" {
                "verified"
            } else {
                "published"
            };
            assert_eq!(
                serde_json::from_slice::<Value>(&result.stdout).unwrap(),
                json!({"version":version,"status":status})
            );
        } else {
            assert!(
                result.stdout.is_empty() && !result.stderr.is_empty(),
                "{case}: {result:?}"
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
#[ignore = "requires the assembled compiler-cache Release layout"]
fn protected_check_runs_through_publication_cli() {
    use std::os::unix::fs::PermissionsExt;

    fn tool(fixture: &Fixture, name: &str, script: &str) {
        let path = fixture.file(name, script);
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }

    fn http(fixture: &Fixture, name: &str, reply: Value) {
        let body = reply[1].as_str().unwrap();
        fixture.file(
            name,
            format!(
                "HTTP/1.1 {} Fixture\r\nContent-Length: {}\r\n\r\n{body}",
                reply[0],
                body.len()
            ),
        );
    }

    let legacy = std::env::var_os("STAGED_LEGACY").is_some_and(|v| v == "1");
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY").unwrap_or_else(|| {
        assert!(!legacy, "STAGED_LEGACY=1 requires the #201 package binary");
        env!("CARGO_BIN_EXE_trureturing-compiler-publication").into()
    });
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
    let api_url = "https://api.github.com/repos/the-omega-institute/trureturing/releases/assets/3";

    for (case, published_shard, status) in [
        ("absent", None, Some(false)),
        ("complete", Some("uploaded"), Some(true)),
        ("shard-absent", None, Some(false)),
        ("shard-conflict", Some("starter"), None),
        ("mismatch", None, None),
        ("corrupt-index", Some("uploaded"), None),
        ("malformed-index", Some("uploaded"), None),
        ("duplicate-field", Some("uploaded"), None),
        ("wrong-source", Some("uploaded"), None),
        ("forbidden", None, None),
        ("public-forbidden", Some("uploaded"), Some(true)),
        ("rate-limit", None, None),
        ("cache-hit", Some("uploaded"), Some(true)),
        ("cache-miss", Some("uploaded"), Some(true)),
        ("cache-invalid", Some("uploaded"), Some(true)),
        ("prerelease-stable", Some("uploaded"), Some(true)),
        ("prerelease-id", Some("uploaded"), None),
        ("prerelease-digest", Some("uploaded"), None),
        ("prerelease-size", Some("uploaded"), None),
        ("prerelease-state", Some("uploaded"), None),
        ("prerelease-removed", Some("uploaded"), None),
    ] {
        let prerelease = case.starts_with("prerelease-");
        if prerelease && legacy {
            continue;
        }
        let fixture = Fixture::new(&format!("staged-{case}"));
        let plan_path = fixture.file("plan.json", serde_json::to_vec(&plan).unwrap());
        let trace = fixture.0.join("http.log");
        let outputs = fixture.file("github-output", "");
        let mut index = plan.clone();
        index["targets"]["D5.Probe"]["shard"] = json!("split");
        index["shards"] = json!({
            "split": {"members": ["D5.Probe"], "fingerprint": fingerprint, "version": version,
                      "asset": "shard.tar.gz", "bytes": 123, "sha256": shard_sha}
        });
        index["compiler_imports_verified"] = json!(1);
        if case == "mismatch" {
            index["targets"]["D5.Probe"]["deps"] = json!(["D5.Other"]);
        }
        if case == "wrong-source" {
            index["source"] = json!("c".repeat(40));
        }
        let mut index = serde_json::to_vec(&index).unwrap();
        if case == "malformed-index" {
            index.truncate(1);
        }
        if case == "duplicate-field" {
            // Both first-wins and last-wins decoders would accept this index.
            index.splice(1..1, br#""kind":"compiler","#.iter().copied());
        }
        let index_digest = format!("{:x}", Sha256::digest(&index));
        let mut assets = vec![
            json!({"name": "candidate-index.json", "id": 3, "state": "uploaded",
                                     "size": index.len(), "digest": format!("sha256:{index_digest}")}),
        ];
        if let Some(state) = published_shard {
            assets.push(json!({"name": "shard.tar.gz", "id": 4, "state": state,
                               "size": 123, "digest": format!("sha256:{shard_sha}")}));
        }
        let mut release = json!({"id": 1, "tag_name": version, "draft": false, "assets": assets});
        if prerelease {
            release["prerelease"] = json!(true);
            let mut next = release.clone();
            // Keep the second digest and size valid for the actual index bytes.
            match case {
                "prerelease-id" => release["assets"][0]["id"] = json!(5),
                "prerelease-digest" => {
                    release["assets"][0]["digest"] = json!(format!("sha256:{}", "c".repeat(64)));
                }
                "prerelease-size" => release["assets"][0]["size"] = json!(index.len() + 1),
                "prerelease-state" => next["assets"][0]["state"] = json!("starter"),
                "prerelease-removed" => {
                    next["assets"].as_array_mut().unwrap().remove(0);
                }
                "prerelease-stable" => {}
                _ => unreachable!(),
            }
            http(
                &fixture,
                "catalog-next.http",
                response(200, &serde_json::to_vec(&next).unwrap()),
            );
        }
        let catalog = match case {
            "absent" => response(404, br#"{"status":"404"}"#),
            "forbidden" => response(403, br#"{"message":"denied"}"#),
            "rate-limit" => response(403, br#"{"message":"rate limit exceeded"}"#),
            _ => response(200, &serde_json::to_vec(&release).unwrap()),
        };
        let mut damaged = index.clone();
        damaged[0] = b' ';
        let asset = match case {
            "public-forbidden" => response(403, b"denied"),
            "corrupt-index" => response(200, &damaged),
            _ => response(200, &index),
        };
        let api = response(200, &index);
        let mut command = Command::new(&executable);
        command
            .env_clear()
            .args(["check-staged-compiler", "--repository"])
            .arg(&fixture.0)
            .arg("--plan")
            .arg(plan_path)
            .env("STAGED_FIXTURE", &fixture.0)
            .env("STAGED_HTTP_TRACE", &trace)
            .env("GITHUB_OUTPUT", &outputs)
            .env("STRATALINT_CACHE_REPO", "the-omega-institute/trureturing")
            .env("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS", "15")
            .env("GH_TOKEN", "fixture");
        let python = fixture.0.join("called-python");
        if legacy {
            tool(&fixture, "curl", "#!/bin/sh\nexit 88\n");
            fixture.file("sitecustomize.py", http_fixture());
            let routes =
                json!({catalog_url.clone(): catalog, asset_url.clone(): asset, (api_url): api});
            let wire = fixture.file("routes.json", serde_json::to_vec(&routes).unwrap());
            let path = std::env::var_os("PATH").unwrap();
            let search = std::iter::once(fixture.0.clone()).chain(std::env::split_paths(&path));
            command
                .env("PATH", std::env::join_paths(search).unwrap())
                .env("PYTHONPATH", &fixture.0)
                .env("STAGED_HTTP_FIXTURE", wire);
        } else {
            command
                .env("PATH", &fixture.0)
                .env("STAGED_CATALOG_URL", &catalog_url)
                .env("STAGED_ASSET_URL", &asset_url)
                .env("STAGED_API_URL", api_url);
            for name in ["python", "python3"] {
                tool(
                    &fixture,
                    name,
                    "#!/bin/sh\n: > \"$STAGED_FIXTURE/called-python\"\nexit 85\n",
                );
            }
            tool(&fixture, "curl", curl_fixture());
            for (name, reply) in [
                ("catalog.http", catalog),
                ("asset.http", asset),
                ("api.http", api),
            ] {
                http(&fixture, name, reply);
            }
        }
        let cached = case.starts_with("cache-");
        if cached {
            command.env("LEAN_MODULE_ACTIONS_CACHE", "1");
            if case != "cache-miss" {
                fixture.file(
                    "cache",
                    if case == "cache-invalid" {
                        &damaged
                    } else {
                        &index
                    },
                );
            }
            tool(
                &fixture,
                "node",
                r#"#!/bin/sh
set -eu
[ "$#" -eq 5 ] || exit 86
case "$1" in
    .github/actions/lean-cache-shards/run.mjs|"$STAGED_FIXTURE/.github/actions/lean-cache-shards/run.mjs") ;;
    *) exit 87 ;;
esac
printf '%s %s %s\n' "$2" "$3" "$4" >> "$STAGED_HTTP_TRACE"
[ -f "$STAGED_FIXTURE/cache" ] || exit 4
exec /bin/cat "$STAGED_FIXTURE/cache" > "$5"
"#,
            );
        }
        let output = command.output().unwrap();
        assert!(!python.exists(), "{case}: unexpected Python observer");
        assert_eq!(
            output.status.code(),
            Some(i32::from(status.is_none())),
            "{case}: {:?}",
            output
        );
        assert!(output.stdout.is_empty(), "{case}");
        let mut lines = String::new();
        if status == Some(true) || matches!(case, "shard-absent" | "shard-conflict" | "mismatch") {
            lines.push_str(&format!("candidate_sha256={index_digest}\n"));
        }
        if let Some(complete) = status {
            lines.push_str(&format!("staged_complete={complete}\n"));
        }
        assert_eq!(fs::read_to_string(outputs).unwrap(), lines, "{case}");
        let stderr = String::from_utf8(output.stderr).unwrap();
        if prerelease {
            let mut requests = format!("GET {catalog_url}\nGET {catalog_url}\n");
            if status == Some(true) {
                // Confirming the shard reads this same prerelease catalog again.
                requests.push_str(&format!("GET {asset_url}\nGET {catalog_url}\n"));
                assert!(stderr.is_empty(), "{case}: {stderr}");
            } else {
                assert_eq!(
                    stderr, "staged index asset changed during lookup\n",
                    "{case}"
                );
            }
            assert_eq!(fs::read_to_string(trace).unwrap(), requests, "{case}");
            continue;
        }
        let error = match case {
            "mismatch" => "staged module inputs differ from publication plan: D5.Probe\n",
            "shard-conflict" => "compiler shard conflicts with the staged index: shard.tar.gz\n",
            "corrupt-index" => "Release asset readback differs from metadata\n",
            "wrong-source" => "module index identity differs from its version\n",
            "forbidden" => "HTTP 403: {\"message\":\"denied\"}\n",
            "rate-limit" => "GitHub rate limit requires 60s beyond the remaining Release budget\n",
            "malformed-index" if legacy => {
                "Expecting property name enclosed in double quotes: line 1 column 2 (char 1)\n"
            }
            "malformed-index" => "EOF while parsing an object at line 1 column 1\n",
            "duplicate-field" if legacy => "duplicate field in generation index\n",
            "duplicate-field" => "kind: duplicate JSON field",
            _ => "",
        };
        if case == "duplicate-field" && !legacy {
            assert!(stderr.starts_with(error), "{case}: {stderr}");
        } else {
            assert_eq!(stderr, error, "{case}");
        }
        let mut requests = format!("GET {catalog_url}\n");
        if cached {
            requests.push_str(&format!(
                "module-get lean-module-index-{source} {index_digest}\n"
            ));
        }
        if !matches!(case, "absent" | "forbidden" | "rate-limit" | "cache-hit") {
            requests.push_str(&format!("GET {asset_url}\n"));
        }
        if case == "public-forbidden" {
            requests.push_str(&format!("GET {api_url}\n"));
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
