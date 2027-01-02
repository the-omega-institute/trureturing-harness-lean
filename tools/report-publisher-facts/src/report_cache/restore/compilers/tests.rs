#![cfg(test)]
use super::*;
use flate2::{write::GzEncoder, Compression};
use sha2::{Digest, Sha256};
use std::io::Write;

fn module(name: &str) -> Value {
    json!({"source":format!("{name}.lean"),"build":".","package":"trureturing",
        "extra_builds":[],"shared_builds":[], "plugin_input":false,"conditional_backends":false})
}

#[test]
fn scope_roots_dependencies_and_support_have_separate_receipts() -> Result<()> {
    let inventory = json!({
        "targets":{
            "A":{"deps":["B"],"key":"report","compiler_input":"a","report_inputs":["C","D","X"]},
            "B":{"deps":[],"key":"b"}, "C":{"deps":["B"],"key":"c"},
            "D":{"deps":["E"],"key":"d"}, "E":{"deps":[],"key":"e"},
        },
        "reported":{"A":"alias"}, "scope_roots":["C"],
        "modules":{"A":module("A"), "B":module("B"), "C":module("C"), "D":module("D"), "E":module("E")}
    });
    let names = |input: &[&str]| input.iter().map(|n| n.to_string()).collect::<Names>();
    let scope = Scope::resolve(&inventory, vec!["A".into(), "A".into(), "absent".into()])?;
    assert_eq!(scope.wanted, names(&["A", "B", "C"]));
    assert_eq!(scope.reports, names(&["A"]));
    assert_eq!(scope.supporting, names(&["D", "E"]));
    let index = json!({"source":"base","targets":{
        "A":{"key":"old-report","compiler_input":"a","shard":"second","report_inputs":["C"]},
        "B":{"key":"b","shard":"first"}, "C":{"key":"stale","shard":"second"},
        "D":{"key":"old","shard":"third"} }});
    let requests = batches(&scope, &inventory, &index, true)?;
    assert_eq!(
        requests.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
        ["second", "first", "third"]
    );
    assert_eq!(requests[0].request.members, ["A", "C"]);
    assert_eq!(requests[0].request.lake_seeds, names(&["C"]));
    assert_eq!(requests[2].request.lake_seeds, names(&["D"]));
    let requests = batches(&scope, &inventory, &index, false)?;
    assert_eq!(requests.len(), 2);
    assert_eq!(requests[0].request.members, ["A"]);
    let hits = Hits {
        exact: names(&["A", "B"]),
        seeded: names(&["C", "D"]),
    };
    let stats = scope.stats(&index, true, &hits, None)?;
    assert_eq!(
        serde_json::to_string(&stats)?,
        r#"{"requested":3,"source":"base","compiler_seeded":1,"supporting_compilers_requested":2,"supporting_compilers_restored":0,"supporting_compilers_seeded":1,"compiler_restored":2}"#
    );
    Ok(())
}

#[test]
fn seeds_require_a_portable_module_and_compatible_plan_with_a_key() -> Result<()> {
    for pull in [false, true] {
        for current in [false, true] {
            assert_eq!(seed_job(pull, current), pull && current);
        }
    }
    for i in 0..32 {
        let eligible = portable(i & 1 == 1, i & 2 != 0, i & 4 != 0, i & 8 != 0, i & 16 != 0);
        assert_eq!(
            choose(true, false, true, eligible),
            if i == 1 { Choice::Seed } else { Choice::Skip }
        );
        assert_eq!(choose(true, true, false, eligible), Choice::Exact);
        assert_eq!(choose(false, false, true, eligible), Choice::Skip);
        assert_eq!(choose(true, false, false, eligible), Choice::Skip);
    }
    let index = json!({"source":"base","version":"v"});
    let scope = Scope {
        wanted: Names::new(),
        supporting: Names::new(),
        reports: Names::new(),
    };
    let stats = scope.stats(&index, true, &Hits::default(), None)?;
    assert_eq!(
        serde_json::to_string(&stats)?,
        r#"{"requested":0,"source":"base","compiler_seeded":0}"#
    );
    let stats = scope.stats(&index, true, &Hits::default(), Some("fallback".into()))?;
    assert_eq!(
        serde_json::to_string(&stats)?,
        r#"{"requested":0,"source":"base","compiler_seeded":0,"compiler_restored":0,"report_error":"fallback"}"#
    );
    Ok(())
}

#[test]
fn legacy_plan_requires_missing_v2_and_unverified_imports() -> Result<()> {
    let root = tempfile::tempdir()?;
    let mut index = json!({"version":"v","source":"source"});
    for verified in [true, false] {
        index["compiler_imports_verified"] = json!(verified);
        let mut reads = Vec::new();
        assert!(!compatible(root.path(), &index, |tag, name| {
            assert_eq!(tag, "v");
            reads.push(name.to_owned());
            Ok(None)
        })?);
        assert_eq!(reads[0], "compiler-plan-v2.json");
        if verified {
            assert_eq!(reads.len(), 1)
        } else {
            assert_eq!(reads[1], "compiler-plan-v1.json")
        }
    }
    assert!(compatible(root.path(), &index, |_, name| {
        assert_eq!(name, "compiler-plan-v2.json");
        Ok(Some(json!({"source":"different","version":"v"})))
    })
    .is_err());
    Ok(())
}

const HASH: &str = "0123456789abcdef";

fn fixture(extra: bool, bitcode: bool) -> Result<(Value, Vec<u8>)> {
    let mut files = BTreeMap::new();
    let mut outputs =
        json!({"o":[format!("{HASH}.olean")],"i":format!("{HASH}.ilean"),"c":format!("{HASH}.c")});
    let mut names = vec!["lib/lean/A.olean", "lib/lean/A.ilean", "ir/A.c"];
    if bitcode {
        outputs["b"] = json!(format!("{HASH}.bc"));
        names.push("ir/A.bc");
    }
    for name in names {
        files.insert(name.to_string(), b"content".to_vec());
        files.insert(format!("{name}.hash"), HASH.as_bytes().to_vec());
    }
    files.insert(
        "lib/lean/A.trace".to_string(),
        serde_json::to_vec(&json!({"outputs":outputs}))?,
    );
    if extra {
        for (path, data) in files.clone() {
            files.insert(format!("rich/{path}"), data);
        }
    }
    let mut manifest = json!({"A":{"build":".","paths":files.keys().collect::<Vec<_>>()}});
    if extra {
        manifest["A"]["extra_builds"] = json!(["rich"]);
    }
    let mut tar = tar::Builder::new(GzEncoder::new(Vec::new(), Compression::default()));
    let first = (
        "shard-members.json".to_owned(),
        serde_json::to_vec(&manifest)?,
    );
    for (path, data) in std::iter::once(first).chain(files) {
        let mut header = tar::Header::new_gnu();
        header.set_size(data.len() as u64);
        header.set_mode(0o644);
        header.set_cksum();
        tar.append_data(&mut header, path, data.as_slice())?;
    }
    let data = tar.into_inner()?.finish()?;
    let row = json!({"members":["A"],"bytes":data.len(),"sha256":format!("{:x}",Sha256::digest(&data)),
        "version":"v","asset":"s.tar.gz","artifact_kind":"compiler"});
    Ok((row, data))
}

#[test]
fn scoped_seed_checks_trace_and_artifact_digests_before_installing_only_the_primary_variant(
) -> Result<()> {
    let root = tempfile::tempdir()?;
    let dest = root.path().join("build");
    let request = RestoreRequest {
        members: vec!["A".into()],
        candidates: false,
        lake_seeds: ["A".to_owned()].into_iter().collect(),
    };
    let modules = json!({"A":module("A")});
    let (row, data) = fixture(true, false)?;
    for (status, hash) in [
        ("invalid", HASH),
        ("valid", "0000000000000000"),
        ("valid", HASH),
    ] {
        let scratch = tempfile::tempdir_in(root.path())?;
        let mut file = tempfile::tempfile()?;
        file.write_all(&data)?;
        let result = Shard {
            row: &row,
            request: &request,
            modules: &modules,
            dest: &dest,
            scratch: scratch.path(),
        }
        .install_scoped(
            file,
            |files, traces| {
                assert_eq!(files.len(), 3);
                assert_eq!(traces.len(), 1);
                assert!(traces[0].ends_with("lib/lean/A.trace"));
                assert!(files
                    .iter()
                    .all(|f| fs::read(f).is_ok_and(|b| b == b"content")));
                Ok(vec![
                    hash.to_owned(),
                    hash.to_owned(),
                    hash.to_owned(),
                    status.into(),
                ])
            },
            || Ok(()),
        );
        if status == "invalid" || hash != HASH {
            assert!(result.is_err());
            assert!(!dest.exists());
        } else {
            assert!(result?.restored.contains("A"));
            assert!(!dest.join("rich").exists());
        }
    }
    Ok(())
}

#[test]
fn exact_compilers_are_idempotent_and_never_overwrite_local_conflicts() -> Result<()> {
    let root = tempfile::tempdir()?;
    let dest = root.path().join(".lake/build/lib/lean/A.olean");
    let (row, data) = fixture(false, false)?;
    let mut index = json!({"kind":"compiler","shards":{"s":row}});
    let mut batch = Batch {
        name: "s".into(),
        request: RestoreRequest {
            members: vec!["A".into()],
            candidates: false,
            lake_seeds: Names::new(),
        },
        modules: json!({"A":module("A")}),
    };
    let read = |b: &Batch, index: &Value, data: &[u8]| -> Result<Hits> {
        let mut hits = Hits::default();
        b.recover(root.path(), index, &mut hits, &mut None, |_, mut file| {
            file.write_all(data)?;
            Ok(false)
        })?;
        Ok(hits)
    };
    assert!(read(&batch, &index, b"bad").is_err());
    assert!(!dest.exists());
    for _ in 0..2 {
        assert!(read(&batch, &index, &data)?.exact.contains("A"));
    }
    assert_eq!(fs::read(&dest)?, b"content");
    fs::write(&dest, b"local")?;
    assert!(read(&batch, &index, &data)?.exact.is_empty());
    assert_eq!(fs::read(&dest)?, b"local");
    let (row, data) = fixture(false, true)?;
    index["shards"]["s"] = row;
    batch.request.lake_seeds.insert("A".into());
    assert!(read(&batch, &index, &data)?.seeded.is_empty());
    assert!(!root.path().join(".lake/build/ir/A.bc").exists());
    Ok(())
}

#[test]
fn incomplete_published_rows_cannot_authorize_hits_or_seeds() -> Result<()> {
    let inventory = json!({"targets":{"A":{"deps":[],"key":"a"}},"modules":{"A":module("A")}});
    let scope = Scope::resolve(&inventory, vec!["A".into()])?;
    for row in [
        json!({"shard":"s"}),
        json!({"compiler_input":"a","shard":"s"}),
    ] {
        let index = json!({"targets":{"A":row}});
        for seeds in [false, true] {
            assert!(batches(&scope, &inventory, &index, seeds).is_err());
        }
    }
    Ok(())
}
