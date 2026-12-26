#![cfg(not(verus_keep_ghost))]
//! Check the actual per-module inputs across selection, failure and retry.
use super::*;
use std::os::unix::fs::MetadataExt;

const RAW: &[u8] = b"claim\r\n\x00\xff";
const FORMAT: &[u8] = b"stratalint-raw-lean-report-v4\n";

fn stamp(path: &Path) -> (u64, i64, i64, i64, i64) {
    let m = path.metadata().unwrap();
    (
        m.ino(),
        m.mtime(),
        m.mtime_nsec(),
        m.ctime(),
        m.ctime_nsec(),
    )
}

pub(super) fn exercise(binary: &Path) {
    let tmp = tempfile::Builder::new()
        .prefix("input cache ")
        .tempdir()
        .unwrap();
    let root = tmp.path().canonicalize().unwrap();
    fixture(&root, "");
    let guard = File::open(root.join("guard")).unwrap();
    fcntl_setfd(&guard, FdFlags::empty()).unwrap();
    let selector = root.join("fixed").join(SELECTOR);
    fs::copy(env::current_exe().unwrap(), &selector).unwrap();
    let dir = root.join("discovery");
    let base = root.join(".lake/build/lean-inspector");
    let inputs = base.join("inputs");
    let fmt = base.join("report-format");
    let a = inputs.join("D5.A.json");
    let b = inputs.join("D5.B.json");
    let names = ["D5.A", "D5.B", "D5.C", "D5.D"];
    for name in &names[1..] {
        fs::write(
            root.join(format!("{}.lean", name.replace('.', "/"))),
            "original",
        )
        .unwrap();
    }
    fs::write(dir.join(SCOPE), facts::graph().to_string()).unwrap();
    fs::create_dir(dir.join("logs")).unwrap();
    fs::write(dir.join("logs/utility-scope.stdout.log"), "[]").unwrap();
    let manifest = root.join("selection");
    fs::write(
        &manifest,
        json!({"schema":"lean-report-fact-selection-v1","keys":{"D5.A":"a".repeat(64)}})
            .to_string(),
    )
    .unwrap();
    let claims = root.join("claim data");
    fs::create_dir(&claims).unwrap();
    let outside = claims.join("outside.lean");
    fs::write(&outside, RAW).unwrap();
    let digest = |data: &[u8]| format!("sha256:{:x}", Sha256::digest(data));
    let mut rows = requested_utilities();
    rows[0]["claimSourceSha256"] = json!(digest(b"original"));
    rows[0]["claimModule"] = json!("Helper");
    rows[0]["claimSourcePath"] = json!("Helper.lean");
    rows[0]["claimSelector"] = json!("λ😃");
    rows[1]["claimSourcePath"] = json!("claim data/outside.lean");
    rows[1]["claimSourceSha256"] = json!(digest(RAW));
    let set = |rows: &Value| fs::write(dir.join(UTILITY), rows.to_string()).unwrap();
    set(&rows);
    let run = |label: &str, prepare: bool, selected: bool, expected: &str| {
        fs::write(root.join("calls"), "").unwrap();
        let mut cmd = Command::new(binary);
        cmd.current_dir(&root)
            .env_clear()
            .env("PATH", root.join("bad"))
            .env("ROOT", &root)
            .env("REPORT_CASE", "facts inputs")
            .env("GIT_COMMON_DIR", "inherited git")
            .env("LEAN_PATH", "chosen")
            .env("GUARD", guard.as_raw_fd().to_string())
            .env("STRATALINT_LEAN_SCOPE_SELECTOR", &selector)
            .arg("protected-facts");
        if label == "case alias" {
            cmd.env("REGISTER_ALIAS", "1");
        }
        if label == "registered format" {
            cmd.env("REGISTER_FORMAT", "1");
        }
        if prepare {
            cmd.arg("--prepare-inputs");
        }
        if selected {
            cmd.env("STRATALINT_REPORT_FACT_SELECTION", &manifest);
        }
        let start = Instant::now();
        let output = cmd.arg("D5.A").arg(&dir).output().unwrap();
        let code = output.status.code().unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        println!(
            "module-inputs {label} exit={code} elapsed={:?}",
            start.elapsed()
        );
        assert_eq!(
            code,
            if expected.is_empty() { 0 } else { 2 },
            "{label}: {stderr}"
        );
        assert_eq!(
            fs::read(root.join("calls")).unwrap(),
            if label == "duplicate" {
                b"".as_slice()
            } else {
                b"C"
            }
        );
        if expected.is_empty() {
            assert!(stderr.is_empty(), "{stderr}");
            serde_json::from_slice::<Value>(&output.stdout).unwrap()
        } else {
            assert!(
                output.stdout.is_empty() && stderr.contains(expected),
                "{label}: {stderr}"
            );
            Value::Null
        }
    };
    let usage = Command::new(binary)
        .current_dir(&root)
        .env_clear()
        .args(["protected-facts", "--prepare-inputs", "D5.A"])
        .output()
        .unwrap();
    assert_eq!(usage.status.code(), Some(64));
    assert!(usage.stdout.is_empty() && usage.stderr.starts_with(b"usage:"));
    let baseline = run("read", false, false, "");
    assert_eq!(baseline["missing"], json!(names));
    assert!(!root.join(".lake").exists());
    fs::write(&outside, b"stale").unwrap();
    run(
        "stale",
        true,
        false,
        "stale authoritative claim source: D5/Z.lean",
    );
    assert!(!root.join(".lake").exists());
    fs::write(&outside, RAW).unwrap();
    assert_eq!(run("cold", true, false, ""), baseline);
    let expected = format!(
        "{{\"claims\": [\"Helper\"], \"source_path\": \"D5/A.lean\", \"utilities\": [{{\"claimGid\": \"a\", \"claimModule\": \"Helper\", \"claimSelector\": \"λ\\uD83D\\uDE03\", \"claimSourcePath\": \"Helper.lean\", \"claimSourceSha256\": \"{}\", \"modulePath\": \"D5/A.lean\", \"resultGid\": \"b\", \"resultModule\": \"D5.A\", \"resultSelector\": \"r\"}}]}}\n",
        digest(b"original")
    );
    assert_eq!(fs::read(&a).unwrap(), expected.as_bytes());
    for name in &names[1..] {
        let text = format!(
            "{{\"claims\": [], \"source_path\": \"{}.lean\", \"utilities\": []}}\n",
            name.replace('.', "/")
        );
        assert_eq!(
            fs::read(inputs.join(format!("{name}.json"))).unwrap(),
            text.as_bytes()
        );
    }
    assert_eq!(fs::read(&fmt).unwrap(), FORMAT);
    assert_eq!(fs::read_dir(&inputs).unwrap().count(), 4);
    let stamps = || [&a, &b, &fmt].map(|p| stamp(p));
    let first = stamps();
    assert_eq!(run("warm", true, false, ""), baseline);
    assert_eq!(first, stamps());
    let declaration = root.join("lean-report-inputs.json");
    let register = |pattern: &str| {
        let mut config = registration();
        config["config_inputs"]["include"]
            .as_array_mut()
            .unwrap()
            .push(json!({"pattern":pattern,"optional":true}));
        fs::write(&declaration, config.to_string()).unwrap();
    };
    register(".lake/build/lean-inspector/report-format");
    fs::write(&fmt, b"original").unwrap();
    run("registered format", true, false, "registered input");
    assert_eq!(fs::read(&fmt).unwrap(), b"original");
    fs::write(&declaration, registration().to_string()).unwrap();
    let recover = || assert_eq!(run("restored", true, false, ""), baseline);
    recover();
    assert_eq!(fs::read(&fmt).unwrap(), FORMAT);
    let upper = inputs.join("D5.A.JSON");
    if upper.exists() {
        fs::rename(&a, &upper).unwrap();
        register(".lake/build/lean-inspector/inputs/*.JSON");
        fs::write(&upper, b"original").unwrap();
        run("case alias", true, false, "registered input");
        assert_eq!(fs::read(&upper).unwrap(), b"original");
        fs::write(&declaration, registration().to_string()).unwrap();
        fs::rename(&upper, &a).unwrap();
        recover();
        let caps = base.join("INPUTS");
        fs::rename(&inputs, &caps).unwrap();
        fs::remove_file(&b).unwrap();
        register(".lake/build/lean-inspector/I*/D5.B.json");
        fs::write(&a, b"preserve").unwrap();
        run("missing under alias", true, false, "registered input");
        assert!(!b.exists());
        assert_eq!(fs::read(&a).unwrap(), b"preserve");
        fs::write(&declaration, registration().to_string()).unwrap();
        recover();
        assert!(b.is_file());
        fs::rename(&caps, &inputs).unwrap();
    }
    register(".lake/build/lean-inspector/inputs/D5.B*.json");
    fs::remove_file(&b).unwrap();
    fs::write(&a, b"preserve").unwrap();
    run("optional glob", true, false, "registered input");
    assert!(!b.exists());
    assert_eq!(fs::read(&a).unwrap(), b"preserve");
    fs::write(&declaration, registration().to_string()).unwrap();
    recover();
    assert_eq!(fs::read(&a).unwrap(), expected.as_bytes());
    fs::write(&a, b"restored").unwrap();
    let prior = root.join("prior");
    fs::hard_link(&a, &prior).unwrap();
    let old = stamp(&a);
    let fixed = inputs.join("D5.A.json.tmp");
    symlink(&prior, &fixed).unwrap();
    fs::write(&fmt, b"old").unwrap();
    let saved = root.join("saved");
    fs::rename(&b, &saved).unwrap();
    fs::create_dir(&b).unwrap();
    run("midway", true, false, "expected regular cache file");
    assert_eq!(fs::read(&a).unwrap(), expected.as_bytes());
    assert_ne!(stamp(&a).0, old.0);
    assert_eq!(fs::read(&prior).unwrap(), b"restored");
    assert!(fixed.is_symlink());
    assert_eq!(fs::read(&fmt).unwrap(), b"old");
    let prefix = stamp(&a);
    fs::remove_dir(&b).unwrap();
    fs::rename(&saved, &b).unwrap();
    recover();
    assert_eq!(stamp(&a), prefix);
    assert_eq!(fs::read(&fmt).unwrap(), FORMAT);
    let stable = stamps();
    let reject = |label: &str, error: &str| {
        run(label, true, false, error);
        assert_eq!(stamps(), stable);
    };
    let invalid = |field: &str, v: &str, error: &str| {
        let mut bad = rows.clone();
        bad[1][field] = json!(v);
        set(&bad);
        reject(v, error);
        set(&rows);
        recover();
    };
    let mut duplicate = rows.clone();
    duplicate.as_array_mut().unwrap().push(rows[1].clone());
    set(&duplicate);
    reject("duplicate", "invalid discovery utility order");
    set(&rows);
    recover();
    invalid(
        "claimSourceSha256",
        &digest(RAW)[7..],
        "stale authoritative",
    );
    invalid("claimSourcePath", "../guard", "unsafe claim path");
    invalid(
        "claimSourcePath",
        "claim data//outside.lean",
        "unsafe claim path",
    );
    invalid("claimSourcePath", "claim data", "claim source");
    symlink("claim data", root.join("linked data")).unwrap();
    invalid("claimSourcePath", "linked data/outside.lean", "symlink");
    fs::rename(&outside, claims.join("real")).unwrap();
    reject("missing", "claim source");
    symlink("real", &outside).unwrap();
    reject("linked", "symlink");
    fs::remove_file(&outside).unwrap();
    fs::rename(claims.join("real"), &outside).unwrap();
    recover();
    assert_eq!(stamps(), stable);
    fs::rename(&inputs, base.join("original-inputs")).unwrap();
    symlink("original-inputs", &inputs).unwrap();
    run("linked inputs", true, false, "cache directory");
    assert!(inputs.is_symlink());
    fs::remove_file(&inputs).unwrap();
    fs::rename(base.join("original-inputs"), &inputs).unwrap();
    recover();
    fs::remove_file(&fmt).unwrap();
    symlink(&outside, &fmt).unwrap();
    run("linked format", true, false, "expected regular cache file");
    assert_eq!(fs::read(&outside).unwrap(), RAW);
    fs::remove_file(&fmt).unwrap();
    recover();
    fs::remove_file(&a).unwrap();
    fs::hard_link(&outside, &a).unwrap();
    run("claim alias", true, false, "aliases a producer input");
    assert_eq!(fs::read(&outside).unwrap(), RAW);
    fs::remove_file(&a).unwrap();
    recover();
    let cache = base.join("report-facts");
    fs::create_dir(&cache).unwrap();
    let file = cache.join("D5.A.json.gz");
    let mut bundle = facts::bundle("D5.A");
    facts::gzip(&file, bundle.to_string());
    fs::write(&a, b"covered").unwrap();
    fs::remove_file(&b).unwrap();
    fs::write(&outside, b"stale").unwrap();
    run("partial stale", true, true, "stale authoritative");
    assert!(!b.exists());
    fs::write(&outside, RAW).unwrap();
    let mut bad = rows.clone();
    bad[0]["claimSourceSha256"] = json!(digest(b"stale"));
    set(&bad);
    run(
        "covered stale",
        true,
        true,
        "stale authoritative claim source: D5/A.lean",
    );
    assert!(!b.exists());
    set(&rows);
    let partial = run("partial", true, true, "");
    assert_eq!(partial["missing"], json!(names[1..]));
    assert_eq!(fs::read(&a).unwrap(), b"covered");
    assert_eq!(
        fs::read(&b).unwrap(),
        b"{\"claims\": [], \"source_path\": \"D5/B.lean\", \"utilities\": []}\n"
    );
    for name in &names[1..] {
        bundle["facts"][name] = facts::fact(name);
    }
    facts::gzip(&file, bundle.to_string());
    fs::write(&fmt, b"skip").unwrap();
    fs::remove_file(&outside).unwrap();
    let before_skip = stamps();
    assert_eq!(run("covered", true, true, "")["missing"], json!([]));
    assert_eq!(stamps(), before_skip);
    assert_eq!(fs::read(&fmt).unwrap(), b"skip");
    fs::write(&outside, RAW).unwrap();
    recover();
    assert_eq!(fs::read(&fmt).unwrap(), FORMAT);
    assert_eq!(fs::read(&a).unwrap(), expected.as_bytes());
    assert_eq!(fs::read_dir(&inputs).unwrap().count(), 5);
}
