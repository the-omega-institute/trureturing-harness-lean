#![cfg(not(verus_keep_ghost))]
//! Exercise the real cache request path with an in-memory service boundary.
use super::{
    request::dispatch,
    transport::{Failure, Remote, Result},
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    io::{Cursor, Read},
    path::Path,
    sync::Mutex,
};

pub(super) const SOURCE: &str = "ad653c9183be609d7bd58c80280216b288550a80";
fn digest(data: &[u8]) -> String {
    format!("{:x}", Sha256::digest(data))
}

#[derive(Default)]
struct State {
    mode: &'static str,
    entries: BTreeMap<String, Vec<u8>>,
    reserved: BTreeMap<String, Vec<u8>>,
    calls: Vec<Value>,
    interrupted: bool,
}
#[derive(Default)]
pub(super) struct Service(Mutex<State>);
impl Service {
    pub(super) fn seed_catalog(&self, id: &str, source: &str, data: Vec<u8>) {
        let key = format!(
            "lean-report-catalog-v1-{id}-{}-{}-{source}",
            digest(&data),
            data.len()
        );
        assert!(self.0.lock().unwrap().entries.insert(key, data).is_none());
    }
    fn fault(&self, mode: &'static str) {
        let mut state = self.0.lock().unwrap();
        state.mode = mode;
        state.calls.push(json!(["case", mode]));
    }
    fn record(&self, value: Value) {
        self.0.lock().unwrap().calls.push(value);
    }
}
fn version(key: &str) -> String {
    if key.starts_with("lean-compiler-unit-v1-") {
        return digest(b"build/lean-cache/shards/compiler-checkpoints/unit|zstd-without-long|1.0");
    }
    let format = match key.split('-').nth(2).unwrap() {
        "catalog" => "lean-report-catalog-v1/raw-json",
        "unit" => "lean-report-unit-v1/raw-unit-tar.gz",
        "facet" => "lean-report-facet-v1/raw-singleton-tar.gz",
        _ => panic!("unexpected cache family"),
    };
    digest(format.as_bytes())
}
impl Remote for Service {
    fn page(&self, prefix: &str, page: u64) -> Result<Value> {
        let mut state = self.0.lock().unwrap();
        state.calls.push(json!([
            "inventory",
            [
                ["ref", "refs/heads/dev"],
                ["key", prefix],
                ["per_page", "100"],
                ["sort", "created_at"],
                ["direction", "desc"],
                ["page", page.to_string()]
            ]
        ]));
        if state.mode == "403" {
            return Err(Failure::http(403));
        }
        if state.mode == "lane-quota" && prefix == "lean-report-facet-v1-" {
            return Ok(json!({"total_count":19000,"actions_caches":[]}));
        }
        if state.mode == "lane-quota"
            && prefix
                .strip_prefix("lean-report-facet-v1-")
                .and_then(|s| s.strip_suffix('-'))
                .is_some_and(|id| u16::from_str_radix(id, 16).unwrap() >= 16)
        {
            return Err(Failure::http(429));
        }
        let entries = state
            .entries
            .iter()
            .filter(|(key, _)| key.starts_with(prefix));
        let total = entries.clone().count();
        let rows: Vec<_> = entries
            .skip((page as usize - 1) * 100)
            .take(100)
            .map(|(key, data)| {
                let mut row = json!({
                    "key": key, "version":version(key),
                    "ref":"refs/heads/dev","size_in_bytes":data.len()
                });
                match state.mode {
                    "wrong-ref" => row["ref"] = json!("refs/pull/23/merge"),
                    "wrong-version" => row["version"] = json!(digest(b"unknown")),
                    "wrong-size" => row["size_in_bytes"] = json!(data.len() + 1),
                    _ => {}
                }
                row
            })
            .collect();
        Ok(json!({"actions_caches":rows,"total_count":total}))
    }
    fn rpc(&self, method: &'static str, args: Value) -> Result<Value> {
        let mut state = self.0.lock().unwrap();
        state.calls.push(json!([method, args]));
        let key = args["key"].as_str().unwrap();
        assert_eq!(args["version"], version(key));
        if key.starts_with("lean-compiler-unit-v1-") {
            assert_eq!(method, "GetCacheEntryDownloadURL");
            assert_eq!(
                args,
                json!({"key":key,"version":version(key),"restore_keys":[format!("{key}-retry-")]})
            );
            if state.mode == "lookup-retry" && !state.interrupted {
                state.interrupted = true;
                return Err(Failure::http(503));
            }
        }
        match method {
            "GetCacheEntryDownloadURL" => {
                let prefix = args["restore_keys"][0].as_str();
                let Some(real) = state
                    .entries
                    .keys()
                    .find(|k| *k == key || prefix.is_some_and(|p| k.starts_with(p)))
                else {
                    return Ok(json!({"ok":false}));
                };
                if state.mode == "listed-miss" {
                    return Ok(json!({"ok":false}));
                }
                let found = if state.mode == "shadow" && prefix.is_some() {
                    real.replace(SOURCE, &"d".repeat(40))
                } else {
                    real.to_owned()
                };
                Ok(
                    json!({"ok":true,"matchedKey":found,"signedDownloadUrl":format!("https://blob.invalid/{found}")}),
                )
            }
            "CreateCacheEntry" => {
                assert!(!state.entries.contains_key(key));
                assert!(state.reserved.insert(key.to_owned(), vec![]).is_none());
                Ok(json!({"ok":true,"signed_upload_url":format!("https://blob.invalid/{key}")}))
            }
            "FinalizeCacheEntryUpload" => {
                let data = state.reserved.remove(key).unwrap();
                assert_eq!(args["size_bytes"], data.len().to_string());
                assert!(key.ends_with(&format!("-{}-{}-{SOURCE}", digest(&data), data.len())));
                state.entries.insert(key.to_owned(), data);
                if state.mode == "lost-ack" {
                    return Err(Failure::http(409));
                }
                Ok(json!({"ok":true}))
            }
            _ => panic!("unknown RPC"),
        }
    }
    fn get(&self, url: &str) -> Result<Box<dyn Read>> {
        let mut state = self.0.lock().unwrap();
        let key = url.strip_prefix("https://blob.invalid/").unwrap();
        let mut bytes = state.entries[key].clone();
        if state.mode == "damaged" {
            bytes[0] ^= 1;
        }
        state
            .calls
            .push(json!(["download", key, digest(&bytes), bytes.len()]));
        if state.mode == "get-retry" && !state.interrupted {
            state.interrupted = true;
            return Err(Failure::http(503));
        }
        Ok(Box::new(Cursor::new(bytes)))
    }
    fn put(&self, url: &str, size: u64, data: &mut dyn Read) -> Result<()> {
        let mut state = self.0.lock().unwrap();
        let key = url.strip_prefix("https://blob.invalid/").unwrap();
        let mut bytes = vec![];
        data.read_to_end(&mut bytes)?;
        state
            .calls
            .push(json!(["upload", key, digest(&bytes), bytes.len()]));
        if state.mode == "interrupted" && !state.interrupted {
            state.interrupted = true;
            return Err(Failure::http(503));
        }
        assert_eq!(size, bytes.len() as u64);
        *state.reserved.get_mut(key).unwrap() = bytes;
        Ok(())
    }
    fn wait(&self, delay: u64) {
        assert!(delay < 9000);
    }
}

pub(super) fn environment(name: &str) -> String {
    match name{
        "GITHUB_EVENT_NAME"=>"workflow_dispatch",
        "GITHUB_REPOSITORY"=>"the-omega-institute/trureturing",
        "GITHUB_REF"=>"refs/heads/dev",
        "GITHUB_REF_PROTECTED"|"STRATALINT_CACHE_WRITES"=>"true",
        "GITHUB_WORKFLOW_REF"=>"the-omega-institute/trureturing/.github/workflows/report-release-publish.yml@refs/heads/dev",
        _=>"",
    }.into()
}
fn read_json(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}
fn args(root: &Path, operation: &str, request: Value, output: &Path) -> Vec<String> {
    let input = root.join("request.json");
    fs::write(&input, request.to_string()).unwrap();
    vec![
        operation.into(),
        input.to_str().unwrap().into(),
        output.to_str().unwrap().into(),
    ]
}
pub(super) fn row(root: &Path, id: &str, data: &[u8]) -> Value {
    let input = root.join(id);
    fs::write(&input, data).unwrap();
    json!({"path":input,"id":id,"sha256":digest(data),"bytes":data.len(),"source":SOURCE})
}
#[test]
fn report_cache_round_trip() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let remote = Service::default();
    let a = row(root, &digest(b"per-source"), b"catalog");
    let b = row(root, &digest(b"legacy"), b"catalog");
    let c = row(root, &digest(b"unit-input"), b"unit");
    let save = |record: &Value, kind: &str, label: &str, expected: bool| {
        let receipt = root.join(label);
        let req = args(root, &format!("put-{kind}"), json!([record]), &receipt);
        dispatch(&remote, &req, environment).unwrap();
        let actual = read_json(&receipt);
        assert_eq!(
            actual,
            if expected {
                json!([record["id"]])
            } else {
                json!([])
            }
        );
        remote.record(json!(["ack", label, actual]));
    };
    let restore = |record: &Value, kind: &str, label: &str, expected: bool, source: &str| {
        let path = root.join(label);
        let id = record["id"].as_str().unwrap();
        let mut req = args(root, &format!("get-{kind}"), json!([id]), &path);
        if kind == "catalog" {
            req.push(source.into());
        }
        dispatch(&remote, &req, environment).unwrap();
        let actual = read_json(&path.join("hits.json"));
        assert_eq!(
            fs::read_dir(&path).unwrap().count(),
            if expected { 2 } else { 1 }
        );
        if expected {
            assert_eq!(
                fs::read(path.join(format!("{id}.tar.gz"))).unwrap(),
                fs::read(record["path"].as_str().unwrap()).unwrap()
            );
            assert_eq!(
                actual,
                json!({(id):{"sha256":record["sha256"],"bytes":record["bytes"],"source":SOURCE}})
            );
        } else {
            assert_eq!(actual, json!({}));
        }
        remote.record(json!(["restore", label, actual]));
    };
    remote.fault("read-only integration");
    let output = root.join("denied");
    for op in [
        "put-catalog",
        "put-unit",
        "get-unit-assigned",
        "list-catalog-sources",
        "get-assigned",
        "get-catalog-base",
    ] {
        let request = args(root, op, json!({}), &output);
        let failure = dispatch(&remote, &request, |key| match key {
            "GITHUB_REF" => "refs/heads/integration-report-tests".into(),
            "GITHUB_EVENT_NAME" => "push".into(),
            _ => environment(key),
        })
        .unwrap_err();
        assert!(failure.to_string().contains("protected report publisher"));
        assert!(!output.exists());
    }
    assert_eq!(remote.0.lock().unwrap().calls.len(), 1);
    remote.fault("cold");
    restore(&a, "catalog", "empty", false, SOURCE);
    remote.fault("interrupted");
    save(&a, "catalog", "retry", true);
    remote.fault("lost-ack");
    save(&b, "catalog", "conflict", true);
    remote.fault("normal");
    save(&c, "unit", "normal", true);
    save(&a, "catalog", "existing", true);
    restore(&a, "catalog", "source-only", true, SOURCE);
    restore(&b, "catalog", "historical", true, SOURCE);
    restore(&c, "unit", "exact", true, SOURCE);
    remote.fault("shadow");
    restore(&c, "unit", "prefix-shadow", true, SOURCE);
    remote.fault("normal");
    restore(&a, "catalog", "different-source", false, &"e".repeat(40));
    for fault in [
        "wrong-ref",
        "wrong-version",
        "wrong-size",
        "damaged",
        "listed-miss",
        "403",
    ] {
        remote.fault(fault);
        restore(&c, "unit", &format!("unit-{fault}"), false, SOURCE);
        if fault == "403" {
            let path = root.join("catalog-403");
            let req = args(root, "get-catalog", json!([a["id"]]), &path);
            assert_eq!(
                dispatch(&remote, &req, environment).unwrap_err().status,
                Some(403)
            );
            assert_eq!(read_json(&path.join("hits.json")), json!({}));
            remote.record(json!(["publisher-catalog-error", 403]));
        } else {
            restore(&a, "catalog", &format!("catalog-{fault}"), false, SOURCE);
        }
    }
    remote.fault("listed-miss");
    let strict = args(
        root,
        "get-catalog-base",
        json!([a["id"]]),
        &root.join("strict"),
    );
    assert_eq!(
        dispatch(&remote, &strict, environment)
            .unwrap_err()
            .to_string(),
        "Listed protected catalog unavailable"
    );
    remote.fault("damaged");
    save(&c, "unit", "damaged-existing", false);
    remote.fault("recovery");
    restore(&c, "unit", "recovered", true, SOURCE);
    let state = remote.0.lock().unwrap();
    assert_eq!(state.entries.len(), 3);
    assert!(state.reserved.is_empty());
    for (method, count) in [
        ("inventory", 19),
        ("GetCacheEntryDownloadURL", 21),
        ("CreateCacheEntry", 3),
        ("upload", 4),
        ("FinalizeCacheEntryUpload", 3),
    ] {
        assert_eq!(
            state.calls.iter().filter(|call| call[0] == method).count(),
            count,
            "{method}"
        );
    }
}

#[test]
fn assigned_catalog_and_shared_listing_keep_source_binding() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let remote = Service::default();
    let id = digest(b"historical");
    let key = |source: &str| format!("lean-report-catalog-v1-{id}-{}-4-{source}", digest(b"body"));
    for i in 1..=110 {
        remote
            .0
            .lock()
            .unwrap()
            .entries
            .insert(key(&format!("{i:040x}")), b"body".to_vec());
    }
    let sources = [format!("{:040x}", 1), format!("{:040x}", 109)];
    let output = root.join("keys");
    dispatch(
        &remote,
        &args(
            root,
            "list-catalog-sources",
            json!({"id":id,"sources":sources}),
            &output,
        ),
        environment,
    )
    .unwrap();
    let keys = read_json(&output);
    assert_eq!(
        keys,
        json!({(sources[0].as_str()):key(&sources[0]),(sources[1].as_str()):key(&sources[1])})
    );
    let result = root.join("result");
    let mut query = args(
        root,
        "get-catalog-base",
        json!({(id.clone()):key(&sources[1])}),
        &result,
    );
    query.push(sources[0].clone());
    assert!(dispatch(&remote, &query, environment).is_err());
    assert!(!result.exists());
    *query.last_mut().unwrap() = sources[1].clone();
    dispatch(&remote, &query, environment).unwrap();
    assert_eq!(
        fs::read(result.join(format!("{id}.tar.gz"))).unwrap(),
        b"body"
    );
    let state = remote.0.lock().unwrap();
    let calls: Vec<_> = state.calls.iter().map(|v| v[0].as_str().unwrap()).collect();
    assert_eq!(
        calls,
        [
            "inventory",
            "inventory",
            "GetCacheEntryDownloadURL",
            "download"
        ]
    );
    assert_eq!(state.calls[2][1]["key"], key(&sources[1]));
}

#[test]
fn quota_stops_a_final_lane_after_checkpointing_and_preserves_other_readers() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let ids: Vec<_> = (0..129).map(|n| format!("{n:064x}")).collect();
    for lane in ["finalize-lane", "publish", "pull_request"] {
        let remote = Service::default();
        let out = root.join(lane);
        let final_lane = lane == "finalize-lane";
        let mut state = remote.0.lock().unwrap();
        for id in ids.iter().take(if final_lane { 16 } else { 101 }) {
            state.entries.insert(
                format!("lean-report-facet-v1-{id}-{}-1-{SOURCE}", digest(b"x")),
                b"x".to_vec(),
            );
        }
        drop(state);
        remote.fault(if final_lane { "lane-quota" } else { "normal" });
        dispatch(
            &remote,
            &args(root, "get", json!(ids), &out),
            |key| match key {
                "INPUT_OPERATION" => lane.into(),
                "GITHUB_EVENT_NAME" if lane == "pull_request" => lane.into(),
                _ => environment(key),
            },
        )
        .unwrap();
        let state = remote.0.lock().unwrap();
        let count = state.calls.iter().filter(|v| v[0] == "inventory").count();
        let files = read_json(&out.join("hits.json"));
        assert_eq!(
            files.as_object().unwrap().len(),
            if final_lane { 16 } else { 101 }
        );
        match lane {
            "finalize-lane" => {
                assert!((18..=25).contains(&count));
                for id in &ids[..16] {
                    assert_eq!(files[id]["source"], SOURCE);
                    assert_eq!(fs::read(out.join(format!("{id}.tar.gz"))).unwrap(), b"x");
                }
            }
            "pull_request" => assert_eq!(count, 129),
            _ => assert_eq!(count, 2),
        }
    }
}
#[test]
fn mismatched_source_bytes_never_finalize_and_do_not_erase_prior_receipts() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let remote = Service::default();
    let good = row(root, &digest(b"good"), b"valid");
    let bad = row(root, &digest(b"bad"), b"right");
    fs::write(bad["path"].as_str().unwrap(), b"wrong").unwrap();
    let output = root.join("receipt");
    dispatch(
        &remote,
        &args(root, "put-unit", json!([good, bad]), &output),
        environment,
    )
    .unwrap();
    assert_eq!(read_json(&output), json!([good["id"]]));
    let state = remote.0.lock().unwrap();
    assert_eq!(state.entries.len(), 1);
    assert_eq!(state.calls.last().unwrap()[0], "upload");
}

#[test]
fn compiler_lookup_preserves_the_sdk_key_and_protected_destination() {
    use super::request::execute;
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("payload");
    let payload = b"compiler payload";
    let id = digest(b"context-bound compiler ID");
    let sha = digest(payload);
    let size = payload.len().to_string();
    let key = format!("lean-compiler-unit-v1-{id}-{sha}-{size}");
    let args = [
        String::from("compiler-unit"),
        id,
        sha,
        size,
        path.to_str().unwrap().into(),
    ];
    let mut archive = tar::Builder::new(Vec::new());
    let mut h = tar::Header::new_gnu();
    h.set_size(payload.len() as u64);
    h.set_cksum();
    archive
        .append_data(
            &mut h,
            "build/lean-cache/shards/compiler-checkpoints/unit",
            &payload[..],
        )
        .unwrap();
    let blob = zstd::encode_all(archive.into_inner().unwrap().as_slice(), 1).unwrap();

    for (mode, suffix, code) in [
        ("hit", "", 0),
        ("hit", "-retry-0123456789abcdef", 0),
        ("lookup-retry", "", 0),
        ("get-retry", "", 0),
        ("hit", "-retry-0123456789ABCDEF", 4),
        ("hit", "-retry-0123456789abcde", 4),
        ("hit", "-retry-0123456789abcdef0", 4),
        ("listed-miss", "", 4),
        ("damaged", "", 65),
    ] {
        fs::write(&path, b"previous").unwrap();
        let remote = Service::default();
        remote.fault(mode);
        remote
            .0
            .lock()
            .unwrap()
            .entries
            .insert(format!("{key}{suffix}"), blob.clone());
        let (got, diagnostic) = execute(&remote, &args, environment);
        assert_eq!(got, code, "{mode} {suffix} {diagnostic:?}");
        assert_eq!(diagnostic.is_some(), code == 65);
        assert_eq!(
            fs::read(&path).unwrap(),
            if code == 0 { &payload[..] } else { b"previous" }
        );
        assert_eq!(fs::read_dir(temp.path()).unwrap().count(), 1);
        let state = remote.0.lock().unwrap();
        let calls = |verb: &str| state.calls.iter().filter(|v| v[0] == verb).count();
        assert_eq!(
            calls("GetCacheEntryDownloadURL"),
            1 + usize::from(mode == "lookup-retry")
        );
        assert_eq!(state.calls[1][1]["key"], key);
        assert_eq!(
            calls("download"),
            usize::from(code != 4) + usize::from(mode == "get-retry")
        );
    }

    let remote = Service::default();
    for (index, wrong) in [
        (1, "A".repeat(64)),
        (2, "0".repeat(63)),
        (3, "0".into()),
        (3, "016".into()),
        (3, "9007199254740992".into()),
        (3, "16-retry-0123456789abcdef".into()),
    ] {
        let mut bad = args.clone();
        bad[index] = wrong;
        assert_eq!(execute(&remote, &bad, environment).0, 2);
    }
    for event in ["push", "pull_request", ""] {
        assert_eq!(
            execute(&remote, &args, |k| if k == "GITHUB_EVENT_NAME" {
                event.into()
            } else {
                environment(k)
            })
            .0,
            2
        );
    }
    assert!(remote.0.lock().unwrap().calls.is_empty());
    for event in ["workflow_run", "schedule", "workflow_dispatch"] {
        assert_eq!(
            execute(&remote, &args, |k| if k == "GITHUB_EVENT_NAME" {
                event.into()
            } else {
                environment(k)
            })
            .0,
            4
        );
    }
    assert_eq!(remote.0.lock().unwrap().calls.len(), 3);
}
