#![cfg(not(verus_keep_ghost))]
use super::native::Assignment;
use crate::{
    archives, inputs,
    report_cache::reuse::{Lane, Result},
};
use serde_json::{json, Value};
use std::{collections::BTreeMap, fs, path::Path};

const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const MATHLIB: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
const RELEASE: &str = "v4.29.0";
const WRITE: &str = "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc";
const READ: &str = "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd";
const OWN: &str = "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee";
const SIBLING: &str = "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff";

fn fixture() -> Result<(Value, Value)> {
    let owner = inputs::shard_row(json!([
        MATHLIB,
        format!("{RELEASE}-Own.tar.gz"),
        [["A", OWN]]
    ]))?;
    let published = inputs::shard_row(json!([
        MATHLIB,
        "published-alias",
        [["A", OWN], ["B", SIBLING]]
    ]))?;
    let unit = inputs::unit_row(json!([
        WRITE,
        [WRITE, READ, 1],
        MATHLIB,
        [["A", OWN]],
        null
    ]))?;
    let read = inputs::unit_row(json!([
        READ,
        [READ, WRITE, 2],
        MATHLIB,
        [["B", SIBLING]],
        null
    ]))?;
    let execution = json!({
        "layout":{"schema":"report-progress-v1","layout_kind":"compiler-owners","source":SOURCE,
            "mathlib":MATHLIB,"mathlib_version":RELEASE,"lanes":[],
            "groups":{"G":{"members":{"A":OWN,"B":SIBLING}}}},
        "parent":{"run":5,"attempt":2},
        "lanes":[{"modules":["A"],"owners":["Own"],"source_shards":["Earlier"],
            "unit_ids":{(WRITE):unit["id"]},"read_units":[READ],"legacy":["A"],"previous":[],
            "addresses":{(read["id"].as_str().unwrap()):"address"}}],
        "reuse":{"modules":{"A":["src/A.lean",".","helper"],"B":null},
            "shards":{"Own":owner,"Earlier":published},"cached":{},"units":{(WRITE):unit,(READ):read}}
    });
    let compiler = json!({"schema":"lean-module-shards-v1","kind":"compiler","source":SOURCE,
        "mathlib":MATHLIB,"mathlib_version":RELEASE,"version":format!("lean-modules-{SOURCE}"),
        "targets":{"A":{}}, "compiler_dag":{"units":{(WRITE):{"members":["A","Skip"]},(READ):{"members":["B"]}}}});
    Ok((execution, compiler))
}

fn request<'a>(root: &'a Path, execution: &'a Value, compiler: &'a Value) -> Assignment<'a> {
    Assignment {
        root,
        execution,
        compiler,
        source: SOURCE,
        run: 5,
        attempt: 2,
        lane: 0,
    }
}

fn prepare(root: &Path, execution: &Value, compiler: &Value) -> Result<Lane> {
    request(root, execution, compiler).checked(|_| Ok(json!(SOURCE)), |_, _| Ok(()))
}

#[test]
fn binds_checkout_and_durable_layout_before_projecting_one_lane() -> Result<()> {
    let root = tempfile::tempdir()?;
    fs::write(
        root.path().join("lake-manifest.json"),
        json!({"packages":[{"name":"mathlib","rev":MATHLIB,"inputRev":RELEASE}]}).to_string(),
    )?;
    let (mut execution, compiler) = fixture()?;
    execution["lanes"] = Value::Array(vec![execution["lanes"][0].clone(); 64]);
    let mut req = request(root.path(), &execution, &compiler);
    req.lane = 63;
    let mut matched = false;
    let lane = req.checked(
        |value| {
            assert_eq!(
                value,
                json!([root.path(), SOURCE, MATHLIB, RELEASE, [63, 64]])
            );
            archives::publication_with(value, |checkout, args| {
                assert_eq!(checkout, root.path());
                match args {
                    ["rev-parse", "--verify", "HEAD"] => Ok(format!("{SOURCE}\n").into_bytes()),
                    ["status", "--porcelain=v1", "--untracked-files=all", "--", ..] => {
                        Ok(Vec::new())
                    }
                    other => panic!("unexpected git request {other:?}"),
                }
            })
        },
        |tag, layout| {
            assert_eq!(tag, format!("lean-modules-{SOURCE}-report"));
            assert_eq!(layout, &execution["layout"]);
            matched = true;
            Ok(())
        },
    )?;
    assert!(matched);
    assert_eq!(
        (lane.source.as_str(), lane.lane, lane.width),
        (SOURCE, 63, 64)
    );
    assert_eq!(lane.scope, execution["lanes"][63]);
    assert_eq!(lane.modules, json!({"A":["src/A.lean",".","helper"]}));
    assert_eq!(lane.targets, json!({"A":{"key":OWN}}));
    assert_eq!(
        lane.plan,
        json!({"kind":"report","source_only":true,"mathlib":MATHLIB,
        "version":format!("lean-modules-{SOURCE}-report"),
        "shards":{"Own":execution["reuse"]["shards"]["Own"]},
        "source_shards":{"Earlier":execution["reuse"]["shards"]["Earlier"]},
        "report_units":execution["reuse"]["units"]})
    );
    Ok(())
}

#[test]
fn rejects_unbound_requests_before_reading_durable_assets() -> Result<()> {
    let root = tempfile::tempdir()?;
    let (execution, compiler) = fixture()?;
    for (pointer, value) in [
        ("/layout/schema", json!("other")),
        ("/layout/layout_kind", json!("other")),
        ("/layout/source", json!(MATHLIB)),
        ("/parent/run", json!(6)),
        ("/parent/attempt", json!(1)),
        ("/parent", json!({"run":5,"attempt":2,"extra":0})),
        ("/lanes", json!([])),
        ("/lanes", Value::Array(vec![Value::Null; 65])),
    ] {
        let mut bad = execution.clone();
        *bad.pointer_mut(pointer).unwrap() = value;
        assert!(
            request(root.path(), &bad, &compiler)
                .checked(|_| panic!(), |_, _| panic!())
                .is_err(),
            "{pointer}"
        );
    }
    for field in [
        "mathlib",
        "mathlib_version",
        "kind",
        "version",
        "schema",
        "source",
    ] {
        let mut bad = compiler.clone();
        bad[field] = json!("other");
        assert!(
            request(root.path(), &execution, &bad)
                .checked(|_| panic!(), |_, _| panic!())
                .is_err(),
            "{field}"
        );
    }
    let req = || request(root.path(), &execution, &compiler);
    assert!(req()
        .checked(|_| Ok(json!(MATHLIB)), |_, _| panic!())
        .is_err());
    assert!(req()
        .checked(|_| Err("dirty checkout".into()), |_, _| panic!())
        .is_err());
    assert!(req()
        .checked(|_| Ok(json!(SOURCE)), |_, _| Err("layout mismatch".into()))
        .is_err());
    Ok(())
}

#[test]
fn checks_the_exact_assignment_and_all_published_siblings() -> Result<()> {
    let root = tempfile::tempdir()?;
    let (execution, compiler) = fixture()?;
    for (pointer, value) in [
        ("/lanes/0/modules", json!([])),
        ("/lanes/0/modules", json!(["A", "A"])),
        ("/lanes/0/modules", json!(["A", "Missing"])),
        ("/layout/groups/G/members/A", json!("bad")),
        ("/reuse/modules/A", json!(["../src/A.lean", ".", null])),
        ("/reuse/modules/A", json!(["src//A.lean", ".", null])),
        ("/reuse/modules/A", json!(["src/./A.lean", ".", null])),
        ("/reuse/modules/A", json!([".", ".", null])),
        ("/reuse/modules/A", json!(["src/A.lean", "build/", null])),
        ("/reuse/modules/A", json!(["src/A.lean", "/build", null])),
        ("/reuse/modules/A", json!(["src/A.lean", "."])),
        ("/reuse/shards/Own/key", json!("arbitrary-report")),
        ("/reuse/shards/Own/fingerprint", json!(SIBLING)),
        ("/layout/groups/G/members/B", json!(OWN)),
        (
            "/reuse/shards/Earlier",
            inputs::shard_row(json!([MATHLIB, "disjoint", [["B", SIBLING]]]))?,
        ),
        ("/lanes/0/unit_ids", json!({(WRITE):READ})),
        (
            "/lanes/0/unit_ids",
            json!({(READ):execution["reuse"]["units"][READ]["id"]}),
        ),
    ] {
        let mut bad = execution.clone();
        *bad.pointer_mut(pointer).unwrap() = value;
        assert!(prepare(root.path(), &bad, &compiler).is_err(), "{pointer}");
    }
    let mut bad = execution.clone();
    bad["reuse"].as_object_mut().unwrap().remove("units");
    assert!(prepare(root.path(), &bad, &compiler).is_err());
    for cached in [Value::Null, json!(false), json!("")] {
        bad = execution.clone();
        bad["reuse"]["cached"] = cached;
        assert!(prepare(root.path(), &bad, &compiler).is_err());
    }
    bad["reuse"].as_object_mut().unwrap().remove("cached");
    assert!(prepare(root.path(), &bad, &compiler).is_err());
    bad["reuse"]["cached"] = json!(["A"]);
    prepare(root.path(), &bad, &compiler)?;
    let mut bad = compiler.clone();
    bad["targets"] = json!({});
    assert!(prepare(root.path(), &execution, &bad).is_err());
    let mut bad = compiler.clone();
    bad["compiler_dag"]["units"][READ]["members"] = json!(["A"]);
    assert!(prepare(root.path(), &execution, &bad).is_err());
    Ok(())
}

#[test]
fn binds_each_physical_owner_once_and_accepts_historical_compiler_keys() -> Result<()> {
    let root = tempfile::tempdir()?;
    let (mut execution, compiler) = fixture()?;
    execution["lanes"][0]
        .as_object_mut()
        .unwrap()
        .remove("source_shards");
    for key in [format!("{MATHLIB}-Own.tar.gz"), format!("{MATHLIB}-Own")] {
        execution["reuse"]["shards"]["Own"] =
            inputs::shard_row(json!([MATHLIB, key, [["A", OWN]]]))?;
        assert_eq!(
            prepare(root.path(), &execution, &compiler)?.plan["source_shards"],
            json!({})
        );
    }
    execution["lanes"][0]["owners"] = json!(["Own", "Overlap"]);
    execution["reuse"]["shards"]["Overlap"] =
        inputs::shard_row(json!([MATHLIB, format!("{MATHLIB}-Overlap"), [["A", OWN]]]))?;
    assert!(prepare(root.path(), &execution, &compiler).is_err());
    Ok(())
}

#[test]
fn fact_graph_verifies_only_writes_and_binds_external_parents_to_the_producer() -> Result<()> {
    let root = tempfile::tempdir()?;
    let (mut execution, compiler) = fixture()?;
    fs::create_dir(root.path().join("Meta"))?;
    let pin = root.path().join("Meta/tools-release.json");
    fs::write(&pin, json!({"sha256":WRITE}).to_string())?;
    let graph = BTreeMap::from([
        ("A".into(), ["B".into()].into()),
        ("B".into(), Default::default()),
    ]);
    let (keys, _) = inputs::fact_inputs(
        &Some(WRITE.into()),
        &graph,
        &graph,
        &BTreeMap::from([("A".into(), OWN.into()), ("B".into(), SIBLING.into())]),
    )?;
    let row = inputs::unit_row(json!([WRITE,[WRITE,READ,1],MATHLIB,[["A",OWN]],{"A":keys["A"]}]))?;
    execution["lanes"][0]["unit_ids"][WRITE] = row["id"].clone();
    execution["reuse"]["units"][WRITE] = row;
    execution["reuse"]["fact_parents"] = json!({"A":{"B":keys["B"]},"Other":null});
    assert_eq!(
        prepare(root.path(), &execution, &compiler)?.plan["fact_graph"],
        json!([keys,{"A":["B"]}])
    );
    fs::remove_file(pin)?;
    assert!(prepare(root.path(), &execution, &compiler).is_err());
    execution["reuse"]["fact_parents"] = json!({});
    assert!(prepare(root.path(), &execution, &compiler).is_err());
    Ok(())
}
