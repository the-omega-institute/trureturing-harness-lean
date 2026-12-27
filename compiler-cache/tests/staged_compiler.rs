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
    checkout::sources(d);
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
      if [ -e tools/lean-inspector-interface/LeanInformationAuditInterface/Contract/Catalog.lean ]; then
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
            "mathlib":index["mathlib"],"compiler_dag":{"environment":checkout::environment(&"a".repeat(40))}});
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
            "mathlib":index["mathlib"],"compiler_dag":{"environment":checkout::environment(&"a".repeat(40))}});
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
    */releases/tags/*-report-part-2) : > read-part; cat part ;;
    */git/matching-refs/tags/*-report-part-)
        if [ "$CASE" = disputed ]; then
            printf '[{"ref":"refs/tags/lean-modules-%s-report-part-2"}]' "$SOURCE"
            exit 0
        fi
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
    let mut conflicting = asset.clone();
    conflicting["digest"] = json!(format!("sha256:{}", "d".repeat(64)));
    d.file(
        "part",
        json!({"tag_name":format!("{tag}-report-part-2"),"draft":false,"assets":[conflicting]})
            .to_string(),
    );
    for case in ["disputed", "recover", "confirmed", "owner"] {
        if case == "confirmed" {
            index["shards"]["A"] = row.clone();
        }
        if case == "owner" {
            index["shards"]["A"]["version"] = json!("../invalid");
        }
        catalog("report", 2, &index, Some(asset.clone()));
        let out = run(case);
        if matches!(case, "disputed" | "owner") {
            assert_eq!(out.status.code(), Some(1), "{case} {out:?}");
            assert!(out.stdout.is_empty());
            if case == "disputed" {
                assert!(d.0.join("read-part").is_file());
            }
        } else {
            assert!(out.status.success(), "{case} {out:?}");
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
