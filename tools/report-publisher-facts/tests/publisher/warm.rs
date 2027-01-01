//! Exercise the installed inherited compiler session without GitHub access.
#![cfg(not(verus_keep_ghost))]

use super::cases::NAME;
use serde_json::{json, Value};
use std::{
    io::{self, Write},
    net::{Ipv4Addr, TcpListener},
    path::Path,
    process::{Command, Output, Stdio},
};

const COMMAND: &str = "report-inherited-compilers";
const REPO: &str = "the-omega-institute/trureturing";
const OLDER: &str = "lean-modules-bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb-part-2";
const ASSET: &str = "v1.2.3-Pack.tar.gz";

fn run(install: &Path, role: &str, protected: bool, input: &str) -> Output {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    // Trap HTTP connections locally and leave external helpers off PATH.
    let proxy = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    proxy.set_nonblocking(true).unwrap();
    let mut child = Command::new(install.join(NAME))
        .arg(COMMAND)
        .env_clear()
        .current_dir(&root)
        .env("PATH", &root)
        .env("TMPDIR", &root)
        .env(
            "HTTPS_PROXY",
            format!("http://{}", proxy.local_addr().unwrap()),
        )
        .env("GH_TOKEN", "offline-inherited-compiler-test-token")
        .env("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS", "1")
        .env("GITHUB_REPOSITORY", REPO)
        .env("GITHUB_REF", "refs/heads/dev")
        .env("GITHUB_REF_PROTECTED", protected.to_string())
        .env("STRATALINT_CACHE_WRITES", "true")
        .env(
            "GITHUB_WORKFLOW_REF",
            format!("{REPO}/.github/workflows/report-release-publish.yml@refs/heads/dev"),
        )
        .env("GITHUB_EVENT_NAME", "workflow_dispatch")
        .env("INPUT_OPERATION", role)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let sent = child.stdin.take().unwrap().write_all(input.as_bytes());
    let out = child.wait_with_output().unwrap();
    if let Err(error) = sent {
        assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
        assert!(!out.status.success(), "{out:?}");
    }
    assert!(
        matches!(proxy.accept(), Err(error) if error.kind() == io::ErrorKind::WouldBlock),
        "{role} {input}: unexpectedly opened a catalog connection: {out:?}"
    );
    out
}

fn replies(out: &Output, count: usize) {
    if count == 0 {
        assert!(out.stdout.is_empty(), "{out:?}");
        return;
    }
    let stdout = std::str::from_utf8(&out.stdout).unwrap();
    assert!(stdout.ends_with('\n'), "{out:?}");
    assert_eq!(stdout.lines().count(), count, "{out:?}");
    let empty = json!({"physical":[],"members":{},"seeds":{}});
    for line in stdout.lines() {
        assert_eq!(
            serde_json::from_str::<Value>(line).unwrap(),
            empty,
            "{out:?}"
        );
    }
}

fn misses(install: &Path, role: &str, queries: &[Value]) {
    let mut input = String::new();
    for query in queries {
        input.push_str(&query.to_string());
        input.push('\n');
    }
    let out = run(install, role, true, &input);
    assert!(
        out.status.success() && out.stderr.is_empty(),
        "{role} {input}: {out:?}"
    );
    replies(&out, queries.len());
}

fn reject(out: Output, prefix: usize, reason: &str) {
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let stderr = std::str::from_utf8(&out.stderr).unwrap();
    assert!(!stderr.is_empty() && stderr.contains(reason), "{out:?}");
    replies(&out, prefix);
}

pub(super) fn installed(install: &Path) {
    let empty = json!({"deadline_ns":u64::MAX,"shards":{},"inherited":[],"dag":{}});
    let row = json!({
        "group":"Pack","asset":ASSET,"key":ASSET,"artifact_kind":"compiler",
        "members":["D5.A","D5.B","D5.C"],"fingerprint":"a".repeat(64),
        "assembly":"b".repeat(64),"version":OLDER,"sha256":"c".repeat(64),"bytes":1024
    });
    let mut request = empty.clone();
    request["shards"]["Pack"] = json!({
        "asset":ASSET,"key":ASSET,"members":row["members"],
        "fingerprint":row["fingerprint"],"assembly":row["assembly"]
    });
    request["inherited"] = json!([["Pack", row]]);

    let mut absent = request.clone();
    absent["shards"] = json!({});
    absent["inherited"][0][1] = json!({});
    let mut changed_members = request.clone();
    changed_members["shards"]["Pack"]["members"] = json!(["D5.B", "D5.A", "D5.C"]);
    let mut changed_fingerprint = request.clone();
    changed_fingerprint["shards"]["Pack"]["fingerprint"] = json!("d".repeat(64));
    let mut changed_assembly = request.clone();
    changed_assembly["shards"]["Pack"]["assembly"] = json!("e".repeat(64));

    // Reuse one process with the same inherited name and a different plan on each line.
    misses(install, "coordinate", &[]);
    misses(
        install,
        "coordinate",
        &[empty.clone(), absent, changed_members, changed_assembly],
    );
    misses(
        install,
        "publish",
        &[changed_fingerprint.clone(), empty.clone()],
    );
    misses(install, "backfill", &[empty.clone()]);

    let owner = format!("{OLDER}/{ASSET}");
    let mut cold = empty.clone();
    cold["dag"] = json!({
        "coherent":true,
        "units":{
            ("1".repeat(64)):{"members":["D5.A","D5.C"]},
            ("2".repeat(64)):{"members":["D5.B"]}
        },
        "seeds":{
            "owners":{"D5.A":owner,"D5.B":owner,"D5.C":owner},
            "rows":{(owner.as_str()):row}
        }
    });
    let mut warm = cold.clone();
    warm["dag"]["units"] = json!({});
    let mut noncoherent = warm.clone();
    noncoherent["dag"]["coherent"] = json!(false);
    let mut expired_misses = [empty.clone(), changed_fingerprint.clone(), cold.clone()];
    for query in &mut expired_misses {
        query["deadline_ns"] = json!(0);
    }
    misses(install, "coordinate", &expired_misses);
    misses(install, "coordinate", &[cold, noncoherent.clone()]);
    // Backfill skips both eligible seeds and unused seed data.
    let mut no_seed_data = empty.clone();
    no_seed_data["dag"] = json!({"coherent":true});
    misses(
        install,
        "backfill",
        &[warm.clone(), noncoherent.clone(), no_seed_data],
    );
    misses(install, "publish", &[noncoherent]);

    for (role, protected) in [("publish", false), ("reuse", true), ("", true)] {
        reject(
            run(install, role, protected, &empty.to_string()),
            0,
            "protected",
        );
    }

    let mut extra = empty.clone();
    extra["source"] = json!("unexpected");
    let mut missing = empty.clone();
    missing.as_object_mut().unwrap().remove("dag");
    let mut incomplete = empty.clone();
    incomplete["inherited"] = json!([["Pack"]]);
    let mut malformed_shards = empty.clone();
    malformed_shards["shards"] = json!([]);
    let mut malformed_dag = empty.clone();
    malformed_dag["dag"] = json!([]);
    for invalid in [
        "[]".to_owned(),
        "{".to_owned(),
        extra.to_string(),
        missing.to_string(),
        incomplete.to_string(),
        malformed_shards.to_string(),
        malformed_dag.to_string(),
    ] {
        reject(run(install, "publish", true, &invalid), 0, "");
    }

    let mut repeated = empty.clone();
    repeated["inherited"] = json!([["Pack", row], ["Pack", row]]);
    reject(run(install, "publish", true, &repeated.to_string()), 0, "");
    let duplicate_deadline =
        empty
            .to_string()
            .replacen('{', &format!(r#"{{"deadline_ns":{},"#, u64::MAX), 1);
    let duplicate_shard = empty
        .to_string()
        .replace(r#""shards":{}"#, r#""shards":{"Pack":{},"Pack":{}}"#);
    for duplicate in [duplicate_deadline, duplicate_shard] {
        reject(
            run(install, "publish", true, &duplicate),
            0,
            "duplicate JSON field",
        );
    }

    let mut expired = request.clone();
    expired["deadline_ns"] = json!(0);
    reject(
        run(
            install,
            "publish",
            true,
            &format!("{empty}\n{expired}\n{empty}\n"),
        ),
        1,
        "deadline exhausted",
    );

    let mut malformed_row = request.clone();
    malformed_row["inherited"][0][1]
        .as_object_mut()
        .unwrap()
        .remove("members");
    reject(
        run(install, "publish", true, &malformed_row.to_string()),
        0,
        "missing inherited members",
    );

    let mut invalid_version = request;
    invalid_version["inherited"][0][1]["version"] = json!(OLDER.replace("-part-2", "-part-1"));
    reject(
        run(install, "backfill", true, &invalid_version.to_string()),
        0,
        "invalid module Release part",
    );

    // Resolve every eligible seed row before trying the first Release address.
    let bad_version = OLDER.replace("-part-2", "-part-1");
    let bad_owner = format!("{bad_version}/{ASSET}");
    let mut bad_row = row.clone();
    bad_row["version"] = json!(bad_version);
    let mut seed_preflight = empty.clone();
    seed_preflight["dag"] = json!({
        "coherent":true,"units":{},
        "seeds":{
            "owners":{"D5.A":bad_owner,"D5.B":owner},
            "rows":{(bad_owner.as_str()):bad_row}
        }
    });
    reject(
        run(install, "publish", true, &seed_preflight.to_string()),
        0,
        "missing compiler seed row",
    );
    seed_preflight["dag"]["seeds"]["owners"]
        .as_object_mut()
        .unwrap()
        .remove("D5.B");
    reject(
        run(install, "publish", true, &seed_preflight.to_string()),
        0,
        "invalid module Release part",
    );
    seed_preflight["deadline_ns"] = json!(0);
    reject(
        run(install, "publish", true, &seed_preflight.to_string()),
        0,
        "deadline exhausted",
    );

    // An unconfirmed inherited row does not make its members warm.
    warm["dag"]["seeds"]["rows"] = json!({});
    changed_fingerprint["dag"] = warm["dag"].take();
    reject(
        run(install, "publish", true, &changed_fingerprint.to_string()),
        0,
        "missing compiler seed row",
    );
}
