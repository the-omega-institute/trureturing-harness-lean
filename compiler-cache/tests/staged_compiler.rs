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
use std::process::Command;

#[cfg(not(verus_keep_ghost))]
fn response(status: u16, body: &[u8]) -> Value {
    json!([status, std::str::from_utf8(body).unwrap()])
}

#[path = "fixtures/checkout.rs"]
mod checkout;
#[cfg(not(verus_keep_ghost))]
use checkout::Fixture;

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
fn stage_candidate_before_final_publication() {
    use std::os::unix::fs::PermissionsExt;
    let source = "a".repeat(40);
    let repo = "the-omega-institute/trureturing";
    for (case, writes, ok) in [
        ("cold", "upload\ncache\n", true),
        ("cold-report", "upload\ncache\n", true),
        ("report-stale-key", "upload\ncache\n", true),
        ("overflow", "upload\ncache\n", true),
        ("disputed", "", false),
        ("gzip", "upload\ncache\n", true),
        ("truncated", "", false),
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
        ("cold-report-resume", "cache\n", true),
        ("created", "create\nupload\ncache\n", true),
        ("resume", "cache\n", true),
        ("repartitioned", "cache\n", true),
        ("wrong-member", "", false),
        ("wrong-fingerprint", "", false),
        ("unverified-imports", "", false),
        ("final", "upload\ncache\n", true),
        ("starter", "delete\nupload\ncache\n", true),
        ("occupied", "", false),
        ("conflict", "", false),
        ("corrupt", "upload\n", false),
        ("bad-source", "", false),
        ("bad-tag", "", false),
        ("unprotected", "", false),
        ("missing", "", false),
        ("resume-missing", "", false),
        ("cache-unavailable", "upload\ncache\n", true),
    ] {
        let dir = Fixture::new(&format!("stage-{case}"));
        let report = matches!(
            case,
            "cold-report" | "cold-report-resume" | "report-stale-key"
        );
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
        let part = format!("{tag}-part-2");
        if case == "overflow" {
            index["shards"]["one"]["version"] = json!(part);
        }
        if matches!(case, "gzip" | "truncated") {
            index["shards"]["one"]["bytes"] = json!(180);
        }
        let mut plan = index.clone();
        plan["source_only"] = json!(true);
        plan["inherited"] = if matches!(case, "cold-inherited" | "created") {
            index["shards"].clone()
        } else {
            json!({})
        };
        if case == "report-stale-key" {
            plan["inherited"] = index["shards"].clone();
            plan["inherited"]["one"]["key"] = json!("stale");
        }
        if matches!(case, "cold-coherent" | "cold-resume" | "unverified-imports") {
            plan["compiler_dag"] = json!({"coherent":true});
            if case == "cold-resume" {
                index["compiler_imports_verified"] = json!(1);
            }
        }
        for k in ["bytes", "sha256", "version"] {
            plan["shards"]["one"].as_object_mut().unwrap().remove(k);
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
        match case {
            "repartitioned" => {
                plan["targets"]["A"]["shard"] = json!("original");
                plan["shards"] = json!({"original":plan["shards"]["one"]});
            }
            "wrong-member" => index["shards"]["one"]["members"] = json!(["B"]),
            "wrong-fingerprint" => index["shards"]["one"]["fingerprint"] = json!("0".repeat(64)),
            _ => (),
        }
        let data = serde_json::to_vec(&index).unwrap();
        let hash = format!("{:x}", Sha256::digest(&data));
        dir.file("plan", plan.to_string());
        dir.file("data", &data);
        let receipt = &index["shards"][if split { "child" } else { "one" }];
        let mut shard = json!({"id":7,"name":receipt["asset"],"label":fingerprint,"state":"uploaded","size":receipt["bytes"],"digest":format!("sha256:{}",receipt["sha256"].as_str().unwrap())});
        if matches!(case, "gzip" | "truncated") {
            shard["label"] = Value::Null;
            let mut header = vec![0x1f, 0x8b, 8, 8, 0, 0, 0, 0, 0, 0];
            header.extend(fingerprint.bytes());
            if case == "gzip" {
                header.push(0);
            }
            dir.file("header", header);
        }
        let candidate = json!({"name":"candidate-index.json","id":11,"state":"uploaded","size":data.len(),"digest":format!("sha256:{hash}")});
        let release = |tag: &str, rows: &[Value]| json!({"tag_name":tag,"id":10,"assets":rows,"draft":false,"prerelease":false});
        dir.file(
            "prior",
            release(&owner, std::slice::from_ref(&shard)).to_string(),
        );
        if matches!(case, "overflow" | "disputed") {
            let mut extra = shard.clone();
            if case == "disputed" {
                extra["digest"] = json!(format!("sha256:{}", "d".repeat(64)));
            }
            dir.file(
                "refs",
                json!([{"ref":format!("refs/tags/{part}")}]).to_string(),
            );
            dir.file("part", release(&part, &[extra]).to_string());
        }
        let mut entries = if matches!(
            case,
            "created"
                | "overflow"
                | "missing"
                | "resume-missing"
                | "cold-dag-stale"
                | "cold-dag-missing"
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
        if matches!(
            case,
            "resume"
                | "resume-missing"
                | "repartitioned"
                | "wrong-member"
                | "wrong-fingerprint"
                | "unverified-imports"
                | "final"
                | "conflict"
                | "cold-resume"
                | "cold-report-resume"
        ) {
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
    */git/matching-refs/tags/*) [ "$CASE" != cold-inherited ] && [ "$CASE" != cold-resume ] || exit 42
       if [ -f refs ]; then cat refs; else echo '[]'; fi ;;
    */releases/assets/15) cat split ;;
    */releases/assets/7)
        if [ -f header ]; then
            [ "$7" = "Range: bytes=0-74" ]; cat header
        else
            [ "$7" = "Range: bytes=0-$(($(wc -c < physical)-1))" ]; cat physical
        fi ;;
    */git/ref/tags/*) cat reference ;;
    */releases/tags/*-part-2) cat part ;;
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
        : > read-index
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
            .args(["stage-module-index", "plan"])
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
        if case == "resume-missing" {
            assert!(dir.0.join("read-index").is_file());
        }
        assert_eq!(result.stdout, if ok { data } else { vec![] }, "{case}");
        let expected = match case {
            "cold-report-resume" => format!("candidate_sha256={hash}\nreport_sha256={hash}\n"),
            "cold-report" | "report-stale-key" => format!("report_sha256={hash}\n"),
            "resume" | "repartitioned" | "final" | "cold-resume" => {
                format!("candidate_sha256={hash}\n")
            }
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
        ("report-digest", "report", "", false),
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
                if matches!(case, "digest" | "report-digest") {
                    &hash
                } else {
                    &digest
                },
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
        if case == "report-digest" {
            assert!(
                String::from_utf8_lossy(&result.stderr)
                    .contains("report publication requires the verified index digest"),
                "{result:?}"
            );
        }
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

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn restore_inputs() -> [(&'static str, &'static [u8]); 4] {
    [
        ("exact.py", include_bytes!("../exact.py")),
        ("restore.py", include_bytes!("../restore.py")),
        ("report.py", include_bytes!("../report.py")),
        (
            "ModuleArtifactHashes.lean",
            include_bytes!("../ModuleArtifactHashes.lean"),
        ),
    ]
}

#[cfg(not(verus_keep_ghost))]
#[test]
#[ignore = "requires the assembled compiler-cache Release layout"]
fn installed_restore_inputs_match_sources() {
    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY")
        .expect("requires the installed compiler publication binary");
    let bin = std::path::Path::new(&executable).parent().unwrap();
    for (name, source) in restore_inputs() {
        assert!(fs::read(bin.join(name)).unwrap() == source, "{name}");
    }
    let mut files = fs::read_dir(bin)
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect::<Vec<_>>();
    files.sort();
    assert_eq!(
        files,
        [
            "ModuleArtifactHashes.lean",
            "cache.json",
            "exact.py",
            "registry.json",
            "report.py",
            "restore.py",
            "trureturing-compiler-cache",
            "trureturing-compiler-publication",
            "trureturing-report-admission",
        ]
    );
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

    let executable = std::env::var_os("STAGED_PUBLICATION_BINARY")
        .expect("requires the installed compiler publication binary");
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
        // A failed transport or an incomplete HTTP head must never count as a 404.
        if case == "absent" {
            let path = fixture.0.join("catalog.http");
            let complete = fs::read(&path).unwrap();
            fs::remove_file(&path).unwrap();
            for (fault, partial) in [
                ("missing reply", None),
                (
                    "truncated header",
                    Some(b"HTTP/1.1 404 Fixture\r\nContent-Length:"),
                ),
            ] {
                if let Some(bytes) = partial {
                    fs::write(&path, bytes).unwrap();
                }
                let failed = command.output().unwrap();
                assert_eq!(failed.status.code(), Some(1), "{fault}: {failed:?}");
                assert!(failed.stdout.is_empty());
                assert_eq!(failed.stderr, b"GitHub connection interrupted\n");
                assert!(fs::read(&outputs).unwrap().is_empty());
                assert_eq!(
                    fs::read_to_string(&trace).unwrap(),
                    format!("GET {catalog_url}\n")
                );
                fs::remove_file(&trace).unwrap();
            }
            fs::write(path, complete).unwrap();
        }
        let output = command.output().unwrap();
        assert!(!python.exists(), "{case}: unexpected Python observer");
        assert_eq!(
            output.status.code(),
            Some(i32::from(status.is_none())),
            "{case}: {output:?}, request trace: {:?}",
            fs::read_to_string(&trace)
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
            "malformed-index" => "EOF while parsing an object at line 1 column 1\n",
            "duplicate-field" => "kind: duplicate JSON field",
            _ => "",
        };
        if case == "duplicate-field" {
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
