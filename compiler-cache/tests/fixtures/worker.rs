#![cfg(not(verus_keep_ghost))]

//! The unit worker supplies the checkpoints consumed by the shard batch.
use super::*;

const HASH: &str = "2097dbbab075d7a5";
const Z_HASH: &str = "ace0123456789def";
const UNITS: &str = "run-compiler-units";
const BATCH: &str = "run-compiler-shard-batch";

fn fault(name: &str) -> bool {
    env::var("FAULT").as_deref() == Ok(name)
}

fn artifact(path: &str) {
    fs::write(path, b"example").unwrap();
    fs::write(format!("{path}.hash"), HASH).unwrap();
}

pub(super) fn build(args: &[&str]) {
    let (target, prefix) = args.split_last().unwrap();
    assert_eq!(
        prefix,
        [
            "tools/scripts/worktree/lean-cache-run.sh",
            "lake",
            "-d",
            "tools/lean-inspector-reg",
            "build"
        ]
    );
    let name = match *target {
        "@leanInspector/+A:olean" => "A",
        "@leanInspector/+B:olean" => "B",
        _ => panic!("unexpected target {target}"),
    };
    append("events", name);
    let root = Path::new(".lake/build");
    if name == "B" {
        let pin = root.join("shared/lib/lean/A.trace");
        assert_eq!(
            fs::read(&pin).unwrap(),
            fs::read(root.join("lib/lean/A.trace")).unwrap()
        );
        if fault("drift") {
            fs::write(pin, r#"{"depHash":"changed","outputs":{}}"#).unwrap();
        }
    }
    fs::create_dir_all(root.join("lib/lean")).unwrap();
    fs::create_dir_all(root.join("ir")).unwrap();
    for ext in ["olean", "ilean"] {
        artifact(&format!(".lake/build/lib/lean/{name}.{ext}"));
    }
    artifact(&format!(".lake/build/ir/{name}.c"));
    let trace = json!({"depHash":"00000000000006bb","outputs":{
        "o":[format!("{HASH}.olean")],"i":format!("{HASH}.ilean"),"c":format!("{HASH}.c")}});
    fs::write(
        root.join(format!("lib/lean/{name}.trace")),
        trace.to_string(),
    )
    .unwrap();
    println!("Lake build output");
}

pub(super) fn plugin(args: &[&str]) {
    assert_eq!(args, ["build", "+B:c.o.export"]);
    append("events", "plugin");
    if fault("plugin") {
        process::exit(17);
    }
    let file = ".lake/build/ir/B.c.o.export";
    artifact(file);
    let trace = json!({"depHash":"00000000000006bb","outputs":format!("{HASH}.o")});
    fs::write(format!("{file}.trace"), trace.to_string()).unwrap();
}

pub(super) fn hashes(reader: &str) {
    assert!(Path::new(reader).ends_with("ModuleArtifactHashes.lean"));
    let req: Value = serde_json::from_reader(io::stdin()).unwrap();
    if let Ok(case) = env::var("REPORT_HASH_CASE") {
        let module = env::current_dir()
            .unwrap()
            .join(".lake/build/lean-inspector/modules");
        assert_eq!(
            fs::canonicalize(Path::new(reader))
                .unwrap()
                .file_name()
                .unwrap(),
            "ModuleArtifactHashes.lean"
        );
        assert_eq!(
            fs::read(reader).unwrap(),
            include_bytes!("../../ModuleArtifactHashes.lean")
        );
        let order: &[&str] = if case.starts_with("pair") {
            &["Z", "A"]
        } else {
            &["A"]
        };
        for (key, extension) in [("files", "zip"), ("traces", "zip.trace")] {
            let files = req[key].as_array().unwrap();
            assert_eq!(files.len(), order.len());
            for (file, name) in files.iter().zip(order) {
                let path = Path::new(file.as_str().unwrap());
                assert!(path.is_absolute());
                assert_eq!(
                    path.canonicalize().unwrap(),
                    module.join(format!("{name}.{extension}"))
                );
            }
        }
        assert_eq!(req["localTraces"], json!([]));
        assert_eq!(req.as_object().unwrap().len(), 3);
        match case.as_str() {
            "error" => {
                eprintln!("invalid Lake trace");
                process::exit(1)
            }
            "missing" => {}
            "extra" => println!("{HASH}\n{HASH}"),
            "changed" => println!("0000000000000000"),
            "valid" => println!("{HASH}"),
            "pair" => print!("{Z_HASH}\r\n{HASH}"),
            "pair-failed" => {
                eprintln!("failed");
                println!("wrong");
                process::exit(1)
            }
            "pair-short-wrong" => println!("{HASH}"),
            "pair-long-wrong" => println!("{HASH}\n{Z_HASH}\n{HASH}"),
            "pair-empty-line" => println!("{Z_HASH}\n\n{HASH}"),
            "pair-wrong-second" => println!("{Z_HASH}\n{Z_HASH}"),
            "pair-short" => println!("{Z_HASH}"),
            "pair-extra" => println!("{Z_HASH}\n{HASH}\n"),
            _ => panic!("unexpected report hash case"),
        }
        return;
    }
    assert_eq!(req["traces"], json!([]));
    let hash = if fault("hash") {
        "0000000000000000"
    } else {
        HASH
    };
    for file in req["files"].as_array().unwrap() {
        assert_eq!(fs::read(file.as_str().unwrap()).unwrap(), b"example");
        println!("{hash}");
    }
    for file in req["localTraces"].as_array().unwrap() {
        let file = file.as_str().unwrap();
        assert!(file.ends_with("ir/B.c.o.export.trace") && Path::new(file).is_file());
        println!("valid");
    }
}

pub(super) fn cache(op: &str, id: &str, args: &[&str]) {
    assert!(id.len() == 64 && id.bytes().all(|b| b.is_ascii_hexdigit()));
    let path = Path::new("cache").join(id);
    match (op, args) {
        ("compiler-cache-lookup", [dest]) => {
            append("events", "lookup");
            if !path.exists() {
                process::exit(4);
            }
            let data = fs::read(path).unwrap();
            let row = json!({"bytes":data.len(),"sha256":digest(&data)});
            fs::write(dest, row.to_string()).unwrap();
        }
        ("compiler-cache-put", [sha, size, source]) => {
            append("events", "put");
            let data = fs::read(source).unwrap();
            assert_eq!(*sha, digest(&data));
            assert_eq!(*size, data.len().to_string());
            if fault("put") {
                eprintln!("unit upload failed");
                process::exit(7);
            }
            fs::File::create_new(path)
                .unwrap()
                .write_all(&data)
                .unwrap();
        }
        ("compiler-cache-get", [sha, size, dest]) => {
            append("events", "get");
            let mut data = fs::read(path).unwrap();
            assert_eq!(*sha, digest(&data));
            assert_eq!(*size, data.len().to_string());
            if fault("corrupt") {
                data[4] ^= 1; // Change gzip mtime without changing the payload or length.
            }
            if fault("changed-toolchain") {
                fs::write("lean-toolchain", "changed").unwrap();
            }
            if fault("changed-input") {
                fs::write("bound-input", "changed").unwrap();
            }
            fs::write(dest, data).unwrap();
        }
        _ => panic!("unexpected unit cache request {op} {args:?}"),
    }
}

fn assets() -> Vec<Value> {
    serde_json::from_slice(&fs::read("worker-assets").unwrap()).unwrap()
}

pub(super) fn stage(args: &[&str]) {
    let ["stage-release-asset", REPO, "1", name, sha, file] = args else {
        panic!("unexpected stager {args:?}")
    };
    let data = fs::read(file).unwrap();
    assert_eq!(*sha, digest(&data));
    let item = if name.starts_with("split-") {
        "split"
    } else {
        Path::new(file).file_name().unwrap().to_str().unwrap()
    };
    append("events", item);
    if fault(item) {
        eprintln!("upload interrupted");
        process::exit(7);
    }
    let mut catalog = assets();
    assert!(catalog.iter().all(|row| row["name"] != *name));
    let id = catalog.len() + 1;
    fs::write(format!("asset-{id}"), &data).unwrap();
    let row = json!({"name":name,"state":"uploaded","id":id,"size":data.len(),
        "digest":format!("sha256:{sha}")});
    catalog.push(row.clone());
    fs::write("worker-assets", serde_json::to_vec(&catalog).unwrap()).unwrap();
    print!("{row}");
}

pub(super) fn release(path: &str, tail: &[&str], tag: &str) {
    if path == format!("releases/tags/{tag}") {
        assert!(tail.is_empty());
        print!(
            "{}",
            json!({"tag_name":tag,"id":1,"draft":false,"prerelease":false,"assets":assets()})
        );
        return;
    }
    let id = path.strip_prefix("releases/assets/").unwrap();
    let file = format!("asset-{id}");
    match tail {
        ["-H", "Accept: application/octet-stream"] => send(&file),
        [
            "-H",
            "Accept: application/octet-stream",
            "-H",
            "Range: bytes=0-74",
        ] => {
            io::stdout()
                .write_all(&fs::read(file).unwrap()[..75])
                .unwrap();
        }
        _ => panic!("unexpected asset request {tail:?}"),
    }
}

fn hash(value: Value) -> String {
    digest(&serde_json::to_vec(&value).unwrap())
}

fn worker(d: &Fixture, op: &str, assignment: Value) -> Command {
    let mut cmd = publication(d, op, "compiler");
    cmd.arg("plan")
        .arg(d.file("assignment", assignment.to_string()))
        .args(["receipts", "result"])
        .env(
            "GITHUB_WORKFLOW_REF",
            format!("{REPO}/.github/workflows/ci-lean-generation-compile.yml@refs/heads/dev"),
        )
        .env("LEAN_COMPILER_UNIT_LOOKUP", "1")
        .env("TRURETURING_COMPILER_SHARD_STAGER", d.0.join("stager"));
    cmd
}

#[track_caller]
fn run(d: &Fixture, cmd: &mut Command, events: &[&str], error: &str) -> Value {
    let log = d.file("events", "");
    let result = d.0.join("result");
    let prior = result
        .try_exists()
        .unwrap()
        .then(|| fs::read(&result).unwrap());
    let out = cmd.output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(if error.is_empty() { 0 } else { 1 }),
        "{out:?}"
    );
    assert_eq!(
        fs::read_to_string(log).unwrap().lines().collect::<Vec<_>>(),
        events,
        "{out:?}"
    );
    for entry in fs::read_dir(d.0.join(".lake")).unwrap() {
        assert_eq!(entry.unwrap().file_name(), "build", "{out:?}");
    }
    if !error.is_empty() {
        assert!(out.stdout.is_empty(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(error),
            "{out:?}"
        );
        if let Some(original) = prior {
            assert_eq!(fs::read(result).unwrap(), original);
        } else {
            assert_eq!(
                fs::symlink_metadata(result).unwrap_err().kind(),
                io::ErrorKind::NotFound
            );
        }
        return Value::Null;
    }
    let bytes = fs::read(&result).unwrap();
    fs::remove_file(result).unwrap();
    if cmd.get_args().next().unwrap() == BATCH {
        assert_eq!(out.stdout, bytes);
    } else {
        assert!(out.stdout.is_empty(), "{out:?}");
    }
    serde_json::from_slice(&bytes).unwrap()
}

fn check_unit(d: &Fixture, row: &Value, name: &str, key: &str, parents: Value) {
    let id = hash(json!(["lean-compiler-checkpoint-v3", key, parents]));
    let bytes = fs::read(d.0.join("cache").join(&id)).unwrap();
    let asset = format!("compiler-unit-{key}.tar.gz");
    assert_eq!(&bytes[10..74], key.as_bytes());
    assert_eq!(
        row,
        &json!({"artifact_kind":"compiler","key":asset,"asset":asset,
        "members":[name],"fingerprint":key,"version":"actions-cache","cache_id":id,
        "sha256":digest(&bytes),"bytes":bytes.len()})
    );
}

// Exercise the same publisher CLI and archive bytes as the Report worker.
// The only external process in this path is the private Rust Lean stand-in.
pub(super) fn report_shard(program: &str) {
    let d = fixture("report-shard");
    let build = d.0.join(".lake/build/lean-inspector");
    for area in ["modules", "judge-inputs", "report-facts"] {
        fs::create_dir_all(build.join(area)).unwrap();
    }
    let source = b"example";
    d.file("A.lean", source);
    let hash = digest(source);
    let claim = b"claim";
    d.file("C.lean", claim);
    let claim_hash = format!("sha256:{}", digest(claim));
    let refutation = format!(
        r#", "utility_refutation": {{"claim_gid": "c", "claim_source_path": "C.lean", "claim_source_sha256": "{claim_hash}", "is_closed_negation": false, "result_gid": "r"}}"#
    );
    let entry = json!({"type":"LeanInformationAudit.Contract.Seal","owner":"A","name":"k"});
    let projection =
        json!({"schema":"stratalint-judge-input-projection-v1","module":"A","inputs":[entry]});
    let proof = json!({"algorithm":"stratalint-judge-input-types-v2","compiler_inputs":HASH,"module":"A","projection":projection});
    let sidecar = build.join("judge-inputs/A.json.classification.json");
    fs::write(&sidecar, proof.to_string()).unwrap();
    let zip = build.join("modules/A.zip");
    let write_zip = |name: &str, projection: &Value, evidence: &str| {
        let zip = build.join(format!("modules/{name}.zip"));
        let raw = format!(
            r#"{{"modules": [{{"declarations": [], "imports": [], "module": "{name}", "source_path": "{name}.lean", "source_sha256": "sha256:{hash}"{evidence}}}], "schema": "stratalint-raw-lean-report-v4"}}"#
        ) + "\n";
        let origin = json!({"module":name,"report_sha256":digest(raw.as_bytes()),"input_projection":projection,
            "producer_sources_sha256":"b".repeat(64),"inspector_executable_sha256":"c".repeat(64)});
        let mut outer = zip::ZipWriter::new(fs::File::create(&zip).unwrap());
        let empty = zip::ZipWriter::new(io::Cursor::new(Vec::new()))
            .finish()
            .unwrap()
            .into_inner();
        for (suffix, body) in [
            ("", raw.as_bytes().to_vec()),
            (".materials.zip", empty),
            (".provenance.json", origin.to_string().into_bytes()),
        ] {
            outer
                .start_file(
                    format!("raw-lean-report.json{suffix}"),
                    zip::write::SimpleFileOptions::default(),
                )
                .unwrap();
            outer.write_all(&body).unwrap();
        }
        outer.finish().unwrap();
    };
    write_zip("A", &projection, &refutation);
    fs::write(zip.with_extension("zip.hash"), HASH).unwrap();
    fs::write(
        zip.with_extension("zip.trace"),
        json!({"outputs":format!("{HASH}.zip"),"depHash":HASH}).to_string(),
    )
    .unwrap();
    let facts = build.join("report-facts/A.json.gz");
    fs::write(&facts, "facts").unwrap();
    let out = d.file("saved.tar.gz", "prior");
    let obligation = json!({"resultModule":"A","modulePath":"A.lean","claimGid":"c",
        "claimSourcePath":"C.lean","claimSourceSha256":claim_hash,"resultGid":"r"});
    let input = d.0.join("input");
    let supply = |utility: &Value| {
        fs::write(&input, json!({
            "root":d.0,"output":out,"members":["A"],"report_facts":["A"],"fingerprint":"d".repeat(64),
            "modules":{"A":{"source":"A.lean","build":"lib/lean","report":true,"report_utility":utility}}
        }).to_string()).unwrap();
    };
    let invoke = |case: &str| {
        program_command(&d, "pack-report-shard", program)
            .env("REPORT_HASH_CASE", case)
            .stdin(fs::File::open(&input).unwrap())
            .output()
            .unwrap()
    };
    let reject = |utility: &Value, message: &str| {
        supply(utility);
        let result = invoke("valid");
        assert_eq!(result.status.code(), Some(1), "{result:?}");
        assert!(result.stdout.is_empty());
        assert_eq!(String::from_utf8(result.stderr).unwrap().trim(), message);
        assert_eq!(fs::read(&out).unwrap(), b"prior");
    };
    reject(&Value::Null, "unexpected report utility evidence: A");
    let mismatch = "report utility differs from its current obligation: A";
    for key in [
        "claimGid",
        "claimSourcePath",
        "claimSourceSha256",
        "resultGid",
    ] {
        let mut bad = obligation.clone();
        bad.as_object_mut().unwrap().remove(key);
        reject(&bad, &format!("'{key}'"));
        for value in [Value::Null, json!(7), json!("different")] {
            bad[key] = value;
            reject(&bad, mismatch);
        }
    }
    let mut suffix = obligation.clone();
    suffix["claimSourcePath"] = json!("C.leam");
    reject(&suffix, mismatch);
    let mut both = obligation.clone();
    both["claimGid"] = json!("x");
    both.as_object_mut().unwrap().remove("resultGid");
    reject(&both, mismatch);
    both.as_object_mut().unwrap().remove("claimGid");
    both["resultGid"] = json!("x");
    reject(&both, "'claimGid'");
    supply(&obligation);
    for (case, message) in [
        ("error", "invalid Lake trace"),
        ("missing", "shorter"),
        ("extra", "longer"),
        ("changed", "differs from its Lake trace"),
    ] {
        let result = invoke(case);
        assert_eq!(result.status.code(), Some(1), "{result:?}");
        assert!(
            result.stdout.is_empty() && String::from_utf8_lossy(&result.stderr).contains(message),
            "{result:?}"
        );
        assert_eq!(fs::read(&out).unwrap(), b"prior");
    }
    let mut wrong_owner = entry.clone();
    wrong_owner["owner"] = json!("B");
    let mut wrong_type = entry.clone();
    wrong_type["type"] = json!("Seal");
    let mut wrong_name = entry.clone();
    wrong_name["name"] = json!([]);
    let missing = json!({"name":"x"});
    let invalid = "contract.discovery:invalid_projection_entry:A";
    let fields = "judge input projection entry has unexpected fields";
    let with_inputs = |inputs: Value| {
        let mut bad = projection.clone();
        bad["inputs"] = inputs;
        bad
    };
    let mut bad_schema = with_inputs(json!([missing]));
    bad_schema["schema"] = json!("unknown");
    let header = "contract.discovery:invalid_projection:A";
    for (bad, message) in [
        (with_inputs(json!([wrong_owner, missing])), invalid),
        (with_inputs(json!([missing, wrong_owner])), fields),
        (with_inputs(json!([entry, entry, missing])), invalid),
        (with_inputs(json!([wrong_type])), invalid),
        (with_inputs(json!([wrong_name])), invalid),
        (with_inputs(json!("not an array")), header),
        (bad_schema, header),
        (json!({}), "judge input projection has unexpected fields"),
    ] {
        write_zip("A", &bad, &refutation);
        let result = invoke("valid");
        assert_eq!(result.status.code(), Some(1), "{result:?}");
        assert!(result.stdout.is_empty(), "{result:?}");
        assert_eq!(
            String::from_utf8(result.stderr).unwrap().trim(),
            message,
            "{bad}"
        );
        assert_eq!(fs::read(&out).unwrap(), b"prior");
    }
    write_zip("A", &projection, &refutation);
    let publish = |evidence: Option<&Value>| {
        let result = invoke("valid");
        assert!(
            result.status.success() && result.stderr.is_empty(),
            "{result:?}"
        );
        let descriptor: Value = serde_json::from_slice(&result.stdout).unwrap();
        let bytes = fs::read(&out).unwrap();
        assert_eq!(descriptor["sha256"], digest(&bytes));
        assert_eq!(descriptor["bytes"], bytes.len());
        assert_eq!(descriptor["artifact_kind"], "report");
        assert_eq!(descriptor["members"], json!(["A"]));
        assert!(descriptor["module_sizes"]["A"].as_u64().unwrap() > 0);
        let mut tar = tar::Archive::new(flate2::read::GzDecoder::new(bytes.as_slice()));
        let mut entries = tar.entries().unwrap();
        let mut manifest = entries.next().unwrap().unwrap();
        assert_eq!(
            manifest.path().unwrap().as_ref(),
            Path::new("shard-members.json")
        );
        let index: Value = serde_json::from_reader(&mut manifest).unwrap();
        assert_eq!(index["A"]["report_facts"], true);
        assert_eq!(index["A"].get("classification"), evidence);
        let paths = index["A"]["paths"].as_array().unwrap();
        assert_eq!(paths.len(), 4);
        for path in paths {
            let name = Path::new(path.as_str().unwrap());
            let mut member = entries.next().unwrap().unwrap();
            assert_eq!(member.path().unwrap().as_ref(), name);
            let mut data = vec![];
            member.read_to_end(&mut data).unwrap();
            assert_eq!(data, fs::read(d.0.join(".lake/build").join(name)).unwrap());
        }
        assert!(entries.next().is_none());
        bytes
    };
    let good = publish(Some(&proof));
    fs::remove_file(&facts).unwrap();
    let failure = invoke("valid");
    assert_eq!(failure.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&failure.stderr).contains("missing or unsafe Report facts"));
    assert_eq!(fs::read(&out).unwrap(), good);
    fs::write(&facts, "facts").unwrap();
    let detached = d.0.join("detached");
    fs::rename(&sidecar, &detached).unwrap();
    let absent = publish(None);
    symlink(&detached, &sidecar).unwrap();
    assert_eq!(publish(None), absent);
    fs::remove_file(&sidecar).unwrap();
    fs::rename(detached, &sidecar).unwrap();
    assert_eq!(publish(Some(&proof)), good);

    // A module without any judge inputs still carries a valid classification.
    let mut empty = proof;
    empty["projection"]["inputs"] = json!([]);
    write_zip("A", &empty["projection"], "");
    supply(&Value::Null);
    fs::write(&sidecar, empty.to_string()).unwrap();
    publish(Some(&empty));

    // Lake sees the first occurrence of each module, before manifest sorting.
    d.file("Z.lean", source);
    let mut z = empty["projection"].clone();
    z["module"] = json!("Z");
    write_zip("Z", &z, "");
    let first = build.join("modules/Z.zip");
    fs::write(first.with_extension("zip.hash"), Z_HASH).unwrap();
    fs::write(
        first.with_extension("zip.trace"),
        json!({"outputs":format!("{Z_HASH}.zip"),"depHash":HASH}).to_string(),
    )
    .unwrap();
    let mut request: Value = serde_json::from_slice(&fs::read(&input).unwrap()).unwrap();
    request["members"] = json!(["Z", "A", "Z"]);
    request["report_facts"] = json!(["A", "A"]);
    request["modules"]["Z"] = json!({"source":"Z.lean","build":"lib/lean","report":true});
    // A module in the inventory is not necessarily a member of this shard.
    request["modules"]["AA"] = request["modules"]["A"].clone();
    for (report, message) in [
        (
            false,
            "report-only archive includes a module without a report",
        ),
        (true, "Report facts must belong to this Report unit"),
    ] {
        let mut bad = request.clone();
        bad["modules"]["Z"]["report"] = json!(report);
        bad["report_facts"] = json!(["A", "AA"]);
        fs::write(&input, bad.to_string()).unwrap();
        let before = fs::read(&out).unwrap();
        let failure = invoke("pair-failed");
        assert_eq!(failure.status.code(), Some(1));
        assert!(failure.stdout.is_empty());
        assert_eq!(failure.stderr, format!("{message}\n").as_bytes());
        assert_eq!(fs::read(&out).unwrap(), before);
    }
    fs::write(&input, request.to_string()).unwrap();
    let saved = invoke("pair");
    assert!(
        saved.status.success() && saved.stderr.is_empty(),
        "{saved:?}"
    );
    let archive = fs::read(&out).unwrap();
    let descriptor: Value = serde_json::from_slice(&saved.stdout).unwrap();
    assert_eq!(descriptor["members"], json!(["A", "Z"]));
    assert_eq!(descriptor["sha256"], digest(&archive));
    let mut tar = tar::Archive::new(flate2::read::GzDecoder::new(archive.as_slice()));
    let mut entries = tar.entries().unwrap();
    let index: Value = serde_json::from_reader(entries.next().unwrap().unwrap()).unwrap();
    assert_eq!(index["A"]["report_facts"], true);
    assert!(index["Z"].get("report_facts").is_none());
    for name in ["A", "Z"] {
        let mut paths = vec![
            format!("lean-inspector/modules/{name}.zip"),
            format!("lean-inspector/modules/{name}.zip.hash"),
            format!("lean-inspector/modules/{name}.zip.trace"),
        ];
        if name == "A" {
            paths.push("lean-inspector/report-facts/A.json.gz".to_owned());
        }
        assert_eq!(index[name]["paths"], json!(paths));
        for path in paths {
            let entry = entries.next().unwrap().unwrap();
            assert_eq!(entry.path().unwrap().as_ref(), Path::new(&path));
        }
    }
    assert!(entries.next().is_none());
    fs::remove_file(&facts).unwrap();
    let mismatch =
        |path: &Path| format!("artifact differs from its Lake trace: {}", path.display());
    for (case, message) in [
        (
            "pair-failed",
            "Lake artifact or report trace verification failed: failed\nwrong\n".into(),
        ),
        ("pair-short-wrong", mismatch(&first)),
        ("pair-long-wrong", mismatch(&first)),
        ("pair-empty-line", mismatch(&zip)),
        ("pair-wrong-second", mismatch(&zip)),
        (
            "pair-short",
            "zip() argument 2 is shorter than argument 1".into(),
        ),
        (
            "pair-extra",
            "zip() argument 2 is longer than argument 1".into(),
        ),
        ("pair", "missing or unsafe Report facts for A".into()),
    ] {
        let result = invoke(case);
        assert_eq!(result.status.code(), Some(1), "{case}: {result:?}");
        assert!(result.stdout.is_empty(), "{case}: {result:?}");
        assert_eq!(result.stderr, format!("{message}\n").as_bytes(), "{case}");
        assert_eq!(fs::read(&out).unwrap(), archive);
    }
    fs::write(&facts, "facts").unwrap();
    let restored = invoke("pair");
    assert!(
        restored.status.success() && restored.stderr.is_empty(),
        "{restored:?}"
    );
    assert_eq!(restored.stdout, saved.stdout);
    assert_eq!(fs::read(&out).unwrap(), archive);
}

pub(super) fn exercise() {
    report_shard(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
    let d = fixture("compiler-workers");
    for name in ["bash", "lake", "stager"] {
        symlink(env::current_exe().unwrap(), d.0.join(name)).unwrap();
    }
    let (version, revision, _) = plan_checkout_source(&d, false);
    let unit = |name, key| {
        hash(json!([
            "lean-compiler-unit-v3",
            "mathlib",
            [[name, key]],
            "ctx"
        ]))
    };
    let (a, b) = (unit("A", "a"), unit("B", "b"));
    let fp = hash(json!([
        ["lean-module-shards-v1", "compiler"],
        "mathlib",
        [["A", "a"], ["B", "b"]]
    ]));
    // The restore bitset for B selects A, the first entry in names.
    let plan = json!({
        "kind":"compiler","version":version,"schema":"lean-module-shards-v1","source":SOURCE,
        "mathlib":"mathlib","mathlib_version":"v4","capacity":1,"inherited":{},"lanes":[["part-1"]],
        "targets":{"A":{"key":"a","shard":"part-1"},"B":{"key":"b","shard":"part-1"}},
        "shards":{"part-1":{"members":["A","B"],"fingerprint":fp,
            "key":"v4-part-1.tar.gz","artifact_kind":"compiler"}},
        "compiler_dag":{
            "coherent":true,"environment":checkout::environment(&revision),"files":{},
            "seeds":{"owners":{},"rows":{}},"names":["A","B"],
            "modules":{"A":["leanInspector","src/A.lean",".",[],true,["shared"],false],
                       "B":["leanInspector","src/B.lean",".",[],false,[],true]},
            "units":{
                (&a):{"members":["A"],"roots":["A"],"context":"ctx","deps":[],"restore":"eAEDAAAAAAE="},
                (&b):{"members":["B"],"roots":["B"],"context":"ctx","deps":[a],"restore":"eAFjBAAAAgAC"}
            }
        }
    });
    fs::create_dir(d.0.join("cache")).unwrap();
    let build = d.0.join(".lake/build");
    fs::create_dir_all(&build).unwrap();
    d.file("plan", plan.to_string());
    d.file("worker-assets", "[]");
    d.file("receipts", "{}");
    let units = || worker(&d, UNITS, json!([a, b]));
    run(
        &d,
        units().env("GITHUB_EVENT_NAME", "push"),
        &[],
        "protected dev",
    );
    run(
        &d,
        &mut worker(&d, UNITS, json!([b])),
        &[],
        "missing prerequisites",
    );
    let occupied = d.file("result", "previous");
    run(&d, &mut units(), &[], "assignment output already exists");
    fs::remove_file(occupied).unwrap();
    assert_eq!(fs::read_dir(&build).unwrap().count(), 0);

    let mut overlap = plan.clone();
    overlap["compiler_dag"]["modules"]["A"][5] = json!(["."]);
    d.file("plan", overlap.to_string());
    run(
        &d,
        &mut units(),
        &["lookup", "A"],
        "overlaps ordinary build",
    );
    d.file("plan", plan.to_string());
    for (fault, events, error) in [
        ("hash", &["lookup", "A"][..], "differs from Lake"),
        ("put", &["lookup", "A", "put"], "unit upload failed"),
    ] {
        run(&d, units().env("FAULT", fault), events, error);
    }
    assert_eq!(fs::read_dir(d.0.join("cache")).unwrap().count(), 0);

    fs::remove_dir_all(&build).unwrap();
    let rows = run(
        &d,
        &mut units(),
        &["lookup", "A", "put", "lookup", "B", "plugin", "put"],
        "",
    );
    assert_eq!(rows.as_object().unwrap().len(), 2);
    check_unit(&d, &rows[&a], "A", &a, json!([]));
    check_unit(
        &d,
        &rows[&b],
        "B",
        &b,
        json!([[a, rows[&a]["cache_id"], rows[&a]["sha256"]]]),
    );
    d.file("receipts", rows.to_string());
    assert_eq!(run(&d, &mut units(), &[], ""), rows);
    let mut changed = rows.clone();
    changed[&a]["sha256"] = json!("0".repeat(64));
    d.file("receipts", changed.to_string());
    run(
        &d,
        &mut units(),
        &[],
        "checkpoint differs from selected prerequisites",
    );

    // A completed transfer must not authorize a stale layout. Exercise both
    // live inputs after the initial plan check, before installing the shard.
    let mut bound = plan.clone();
    bound["compiler_dag"]["files"] = json!({"bound-input":digest(b"original")});
    d.file("plan", bound.to_string());
    let input = d.file("bound-input", "original");
    let toolchain = d.0.join("lean-toolchain");
    for (fault, path, expected) in [
        (
            "changed-toolchain",
            &toolchain,
            "compiler environment differs from plan",
        ),
        (
            "changed-input",
            &input,
            "compiler input differs from plan: bound-input",
        ),
    ] {
        let original = fs::read(path).unwrap();
        fs::remove_dir_all(&build).unwrap();
        d.file("receipts", json!({(&a):rows[&a]}).to_string());
        run(
            &d,
            worker(&d, UNITS, json!([b])).env("FAULT", fault),
            &["get"],
            expected,
        );
        assert!(!build.exists());
        fs::write(path, original).unwrap();
        fs::create_dir(&build).unwrap();
    }
    d.file("plan", plan.to_string());

    // The next job has only A's receipt. Neither failure may publish B.
    d.file("receipts", json!({(&a):rows[&a]}).to_string());
    for (fault, error) in [
        ("plugin", "assigned plugin build failed"),
        ("drift", "Lake changed a pinned compiler prerequisite"),
    ] {
        fs::remove_dir_all(&build).unwrap();
        run(
            &d,
            worker(&d, UNITS, json!([b]))
                .env("LEAN_COMPILER_UNIT_LOOKUP", "0")
                .env("FAULT", fault),
            &["get", "B", "plugin"],
            error,
        );
    }

    fs::remove_dir_all(&build).unwrap();
    fs::create_dir_all(build.join("lib/lean")).unwrap();
    let stale = d.file(".lake/build/lib/lean/A.olean", "stale");
    let sibling = d.file(".lake/build/lib/lean/C.olean", "sibling");
    d.file("receipts", "{}");
    assert_eq!(
        run(&d, &mut units(), &["lookup", "get", "lookup", "get"], ""),
        rows
    );
    assert_eq!(fs::read(stale).unwrap(), b"example");
    assert_eq!(fs::read(sibling).unwrap(), b"sibling");
    for path in ["shared/ir/A.c", "ir/B.c.o.export"] {
        assert_eq!(fs::read(build.join(path)).unwrap(), b"example");
    }
    fs::remove_dir_all(&build).unwrap();
    shards(&d, &rows, &a, &b, &fp);
}

fn shards(d: &Fixture, rows: &Value, a: &str, b: &str, fp: &str) {
    let batch = || worker(d, BATCH, json!([0]));
    let build = d.0.join(".lake/build");
    run(d, &mut batch(), &[], "missing receipts for compiler shard");
    d.file("receipts", rows.to_string());
    run(
        d,
        batch().env("STRATALINT_CACHE_WRITES", "false"),
        &[],
        "protected dev",
    );
    run(
        d,
        batch().env("FAULT", "corrupt"),
        &["get"],
        "invalid compiler cache payload",
    );
    assert!(!build.exists());
    let catalog = d.0.join("worker-assets");
    assert_eq!(fs::read(&catalog).unwrap(), b"[]");

    // Stop after publishing the split and its first child. Retry from a clean build.
    run(
        d,
        batch().env("FAULT", "B.tar.gz"),
        &["get", "get", "split", "A.tar.gz", "B.tar.gz"],
        "upload interrupted",
    );
    let partial: Value = serde_json::from_slice(&fs::read(&catalog).unwrap()).unwrap();
    assert_eq!(partial.as_array().unwrap().len(), 2);
    let assembly = hash(json!([
        fp,
        [["A", rows[a]["sha256"]], ["B", rows[b]["sha256"]]]
    ]));
    let id = hash(json!(["part-1", fp, assembly]));
    let split = json!({"group":"part-1","fingerprint":fp,"assembly":assembly,"layout":{"A":["A"],"B":["B"]}});
    assert_eq!(partial[0]["name"], format!("split-{id}.json"));
    assert_eq!(
        fs::read(d.0.join("asset-1")).unwrap(),
        serde_json::to_vec(&split).unwrap()
    );
    // A different archive at B's immutable address must survive a retry unchanged.
    let mut conflict = partial.clone();
    let mut foreign = partial[1].clone();
    foreign["name"] = json!(shard_asset("B", "b", &rows[b]).0);
    foreign["id"] = json!(3);
    conflict.as_array_mut().unwrap().push(foreign);
    let other = fs::read(d.0.join("asset-2")).unwrap();
    let third = d.file("asset-3", &other);
    d.file("worker-assets", conflict.to_string());
    fs::remove_dir_all(&build).unwrap();
    run(
        d,
        &mut batch(),
        &["get"],
        "immutable compiler asset conflict",
    );
    assert_eq!(fs::read(&third).unwrap(), other);
    assert_eq!(fs::read_to_string(&catalog).unwrap(), conflict.to_string());
    fs::remove_file(third).unwrap();
    d.file("worker-assets", partial.to_string());
    fs::remove_dir_all(&build).unwrap();
    let done = json!({"lanes":[0]});
    assert_eq!(run(d, &mut batch(), &["get", "B.tar.gz"], ""), done);
    assert!(!build.join("lib/lean/A.olean").exists());
    assert_eq!(fs::read(build.join("ir/B.c.o.export")).unwrap(), b"example");
    let saved: Value = serde_json::from_slice(&fs::read(&catalog).unwrap()).unwrap();
    assert_eq!(saved.as_array().unwrap().len(), 3);
    assert_eq!(saved[0], partial[0]);
    assert_eq!(saved[1], partial[1]);
    for (index, name, input, key) in [(1, "A", "a", a), (2, "B", "b", b)] {
        let row = &rows[key];
        let (asset, fp) = shard_asset(name, input, row);
        let data = fs::read(d.0.join(format!("asset-{}", index + 1))).unwrap();
        assert_eq!(saved[index]["name"], asset);
        assert_eq!(saved[index]["size"], data.len());
        assert_eq!(saved[index]["digest"], format!("sha256:{}", digest(&data)));
        assert_eq!(&data[10..74], fp.as_bytes());
        let mut tar = tar::Archive::new(flate2::read::GzDecoder::new(data.as_slice()));
        let mut entries = tar.entries().unwrap();
        let first = entries.next().unwrap().unwrap();
        assert_eq!(first.path().unwrap().to_str(), Some("shard-members.json"));
        let manifest: Value = serde_json::from_reader(first).unwrap();
        assert_eq!(manifest.as_object().unwrap().len(), 1);
        assert_eq!(
            manifest[name]["compiler_assembly"],
            json!({"group":name,"origins":{(key):[row["cache_id"],row["sha256"],row["bytes"]]}})
        );
    }
    fs::remove_dir_all(&build).unwrap();
    assert_eq!(run(d, &mut batch(), &[], ""), done);
    assert!(!build.exists());
}

fn shard_asset(name: &str, input: &str, row: &Value) -> (String, String) {
    let fp = hash(json!([
        ["lean-module-shards-v1", "compiler"],
        "mathlib",
        [[name, input]]
    ]));
    let assembly = hash(json!([fp, [[name, row["sha256"]]]]));
    let id = hash(json!([format!("v4-{name}.tar.gz"), assembly]));
    (format!("compiler-shard-{id}.tar.gz"), fp)
}
