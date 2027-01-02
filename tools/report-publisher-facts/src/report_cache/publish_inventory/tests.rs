#![cfg(not(verus_keep_ghost))]

use super::{native::inherited, prepare, Inventory};
use crate::{
    compiler_receipts::runtime::physical_row,
    observer_io::fingerprint,
    report_cache::{asset_transport_tests::scripted, evidence::History, reuse::Result},
};
use serde_json::{json, Value};
use std::time::{Duration, Instant};

type Response = (String, &'static str, Value);

fn deadline() -> Instant {
    Instant::now() + Duration::from_secs(60)
}

fn volumes(plan: &Value) -> Response {
    let tag = plan["version"].as_str().unwrap();
    (
        format!("git/matching-refs/tags/{tag}-part-"),
        "200 OK",
        json!([]),
    )
}

fn release(plan: &Value, assets: Value) -> Response {
    let tag = plan["version"].as_str().unwrap();
    (
        format!("releases/tags/{tag}"),
        "200 OK",
        json!({"id":7, "tag_name":tag, "draft":false, "prerelease":true, "assets":assets}),
    )
}

fn full<'a>(inventory: &'a Inventory, name: &str) -> &'a Value {
    let small = &inventory.available[name];
    let row = &inventory.rows[small["_index"].as_u64().unwrap() as usize];
    for (key, value) in small.as_object().unwrap() {
        if key != "_index" {
            assert_eq!(&row[key], value);
        }
    }
    row
}

struct Fixture {
    plan: Value,
    entries: Value,
    origins: Value,
    physical: Value,
    key: String,
    id: String,
}

fn fixture() -> Result<Fixture> {
    let source = "a".repeat(40);
    let mathlib = "b".repeat(40);
    let context = "c".repeat(64);
    let members = json!(["D5.A", "D5.B"]);
    let inputs = json!([["D5.A", "1".repeat(64)], ["D5.B", "2".repeat(64)]]);
    let key = fingerprint(&json!(["lean-compiler-unit-v3", mathlib, inputs, context]))?;
    let id = fingerprint(&json!(["lean-compiler-checkpoint-v3", key, []]))?;
    let unit_sha = "d".repeat(64);
    let sha = "e".repeat(64);
    let entries = json!({&id:{"version":"actions-cache","sha256":unit_sha,"bytes":23}});
    let mut plan = json!({
        "source":source,"version":format!("lean-modules-{source}"),
        "mathlib":mathlib,"mathlib_version":"v4.29.0","kind":"compiler",
        "schema":"lean-module-shards-v1", "inherited":{}, "shards":{},
        "targets":{"D5.A":{"key":"1".repeat(64),"shard":"D5.All"},"D5.B":{"key":"2".repeat(64),"shard":"D5.All"}},
        "compiler_dag":{"coherent":true,"seeds":{"owners":{},"rows":{}},
          "units":{&key:{"members":members,"deps":[],"context":context}}}
    });
    let mut row = physical_row(&plan, "D5.All", &members)?;
    row["asset"] = row["key"].clone();
    plan["shards"]["D5.All"] = row.clone();
    let assembly = fingerprint(&json!([
        row["fingerprint"],
        [["D5.A", unit_sha], ["D5.B", unit_sha]]
    ]))?;
    let name = fingerprint(&json!([row["key"], assembly]))?;
    let origin = json!({"group":"D5.All","members":members,"origins":{&key:[id,unit_sha,23]}});
    let origins = json!({&sha:origin, "unused":false});
    let physical = json!({"name":format!("compiler-shard-{name}.tar.gz"), "state":"uploaded",
        "id":5, "digest":format!("sha256:{sha}"), "size":301});
    Ok(Fixture {
        plan,
        entries,
        origins,
        physical,
        key,
        id,
    })
}

#[test]
fn invalid_handshake_precedes_reads_and_empty_assignment_disables_units() -> Result<()> {
    for snapshot in [
        json!({"entries":[]}),
        json!({"gaps":[0],"entries":{}}),
        json!({"entries":{"A":{"version":"actions-cache"}}}),
        json!(true),
    ] {
        assert!(prepare(
            &json!({"compiler_origins":{},"unit_inventory":snapshot}),
            deadline()
        )
        .is_err());
    }
    assert!(prepare(&json!({}), deadline()).is_err());
    for empty in [json!(null), json!({}), json!([]), json!(false)] {
        let state = prepare(
            &json!({"compiler_origins":{},"unit_inventory":empty}),
            deadline(),
        )?;
        assert!(!state.snapshot());
    }
    Ok(())
}

#[test]
fn only_a_snapshot_can_replace_unavailable_physical_observations() -> Result<()> {
    let f = fixture()?;
    for with_units in [false, true] {
        for code in [
            "500 Internal Server Error",
            "502 Bad Gateway",
            "503 Service Unavailable",
            "504 Gateway Timeout",
            "408 Request Timeout",
        ] {
            let (mut reader, done) = scripted([(volumes(&f.plan).0, code, json!({}))]);
            let mut execution = json!({"compiler_origins":{}});
            if with_units {
                execution["unit_inventory"] = json!({"entries":f.entries,"gaps":[2]});
            }
            let state = prepare(&execution, deadline())?;
            assert_eq!(state.snapshot(), with_units);
            let result = state.inventory(&f.plan, &mut reader);
            done();
            if with_units && !code.starts_with("408") {
                let inv = result?;
                assert!(inv.physical.is_empty());
                assert_eq!(inv.receipts.len(), 1);
                assert_eq!(inv.receipts[0].0, f.key);
                let row = full(&inv, "D5.A");
                assert_eq!(row["cache_id"], f.id);
                assert_eq!(row["members"], json!(["D5.A", "D5.B"]));
                assert!(std::ptr::eq(row, full(&inv, "D5.B")));
            } else {
                assert!(result.is_err(), "{with_units} / {code}");
            }
        }
    }
    Ok(())
}

#[test]
fn assigned_origins_skip_manifest_download_but_still_bind_the_current_plan_and_assembly(
) -> Result<()> {
    let f = fixture()?;
    for cached in [false, true] {
        let mut execution = json!({"compiler_origins":f.origins});
        if cached {
            execution["unit_inventory"] = json!({"entries":f.entries});
        }
        let (mut reader, done) = scripted([
            volumes(&f.plan),
            release(&f.plan, json!([f.physical])),
            volumes(&f.plan),
            release(&f.plan, json!([])),
        ]);
        let inv = prepare(&execution, deadline())?.inventory(&f.plan, &mut reader)?;
        done();
        assert_eq!(inv.physical.len(), 1);
        let row = full(&inv, "D5.A");
        assert!(std::ptr::eq(row, full(&inv, "D5.B")));
        assert_eq!(row, &inv.physical[0].1);
        assert_eq!(row["sha256"], "e".repeat(64));
        assert_eq!(row["origins"][&f.key], json!([f.id, "d".repeat(64), 23]));
        assert_eq!(inv.receipts.len(), 1);
        assert_eq!(inv.receipts[0].1["physical"], json!([row]));
    }
    let (mut reader, done) = scripted([volumes(&f.plan), release(&f.plan, json!([f.physical]))]);
    let mut changed = f.plan;
    changed["targets"]["D5.B"]["key"] = json!("4".repeat(64));
    let execution = json!({"compiler_origins":f.origins,"unit_inventory":{"entries":f.entries}});
    assert!(prepare(&execution, deadline())?
        .inventory(&changed, &mut reader)
        .is_err());
    done();
    Ok(())
}

#[test]
fn source_partials_overwrite_inherited_rows_only_on_the_legacy_path() -> Result<()> {
    let mut plan = fixture()?.plan;
    plan.as_object_mut().unwrap().remove("compiler_dag");
    let planned = &plan["shards"]["D5.All"];
    let asset = json!({"name":planned["asset"],"state":"uploaded","id":3,"size":99,
        "digest":format!("sha256:{}","8".repeat(64)),"label":planned["fingerprint"]});
    plan["inherited"]["D5.All"] = planned.clone();
    plan["inherited"]["D5.All"]["sha256"] = json!("7".repeat(64));
    for current in [false, true] {
        let mut calls = 0;
        let reply = inherited(&plan, |group, row| {
            assert_eq!(group, "D5.All");
            assert_eq!(row, &plan["inherited"]["D5.All"]);
            calls += 1;
            Ok(true)
        })?;
        assert_eq!(calls, 2);
        let assets = if current { json!([asset]) } else { json!([]) };
        let (mut reader, done) = scripted([
            volumes(&plan),
            release(&plan, json!([])),
            volumes(&plan),
            release(&plan, assets),
        ]);
        let inv = prepare(&json!({"compiler_origins":{}}), deadline())?.current(
            &plan,
            &mut reader,
            reply,
        )?;
        done();
        assert!(inv.receipts.is_empty());
        assert_eq!(inv.physical.len(), 1);
        let expected = if current {
            "8".repeat(64)
        } else {
            "7".repeat(64)
        };
        assert_eq!(inv.physical[0].1["sha256"], expected);
        assert_eq!(full(&inv, "D5.A"), &inv.physical[0].1);
    }
    Ok(())
}

#[test]
fn warm_owner_and_members_can_change_between_reads_while_seeds_keep_their_row() -> Result<()> {
    let mut plan = fixture()?.plan;
    let mut owner = plan["shards"]["D5.All"].clone();
    owner["sha256"] = json!("7".repeat(64));
    owner["bytes"] = json!(91);
    owner["version"] = plan["version"].clone();
    plan["inherited"]["D5.All"] = owner.clone();
    let seed = json!({"asset":"seed.tar.gz", "members":["D5.C","D5.D"], "version":plan["version"],
        "sha256":"8".repeat(64), "bytes":73});
    plan["compiler_dag"]["seeds"] = json!({
       "owners":{"D5.A":"absent","D5.C":"seed","D5.D":"seed"},
       "rows":{"seed":seed},
    });
    let asset = |row: &Value| {
        json!({"name":row["asset"],"state":"uploaded","size":row["bytes"],
            "digest":format!("sha256:{}",row["sha256"].as_str().unwrap())})
    };
    for first in [false, true] {
        let missing = release(&plan, json!([]));
        let present = release(&plan, json!([asset(&owner)]));
        let seed_read = release(&plan, json!([asset(&seed)]));
        let reads = if first {
            [present, missing, seed_read]
        } else {
            [missing, present, seed_read]
        };
        let (mut catalogs, done) = scripted(reads);
        let reply = inherited(&plan, |group, row| catalogs.confirmed(true, group, row))?;
        done();
        let (mut reader, done) = scripted([volumes(&plan), release(&plan, json!([]))]);
        let inv = prepare(&json!({"compiler_origins":{}}), deadline())?.current(
            &plan,
            &mut reader,
            reply,
        )?;
        done();
        assert_eq!(!inv.physical.is_empty(), first);
        if first {
            assert_eq!(inv.physical[0].1, owner);
            assert!(inv.available.get("D5.A").is_none());
        } else {
            assert_eq!(full(&inv, "D5.A"), &owner);
            assert!(std::ptr::eq(full(&inv, "D5.A"), full(&inv, "D5.B")));
        }
        assert_eq!(full(&inv, "D5.C"), &seed);
        assert!(std::ptr::eq(full(&inv, "D5.C"), full(&inv, "D5.D")));
    }
    Ok(())
}

#[test]
fn missing_release_id_is_fatal_even_with_a_valid_assignment() -> Result<()> {
    let f = fixture()?;
    let mut page = release(&f.plan, json!([]));
    page.2.as_object_mut().unwrap().remove("id");
    let (mut reader, done) = scripted([volumes(&f.plan), page]);
    let execution = json!({"compiler_origins":{}, "unit_inventory":{"entries":f.entries}});
    let result = prepare(&execution, deadline())?.inventory(&f.plan, &mut reader);
    done();
    let error = result
        .err()
        .ok_or("accepted an incomplete Release catalog")?;
    assert!(error.to_string().contains("Release ID"));
    Ok(())
}

#[test]
fn duplicate_assets_replace_at_the_first_position_before_state_and_origin_checks() -> Result<()> {
    let f = fixture()?;
    let mut discarded = f.physical.clone();
    discarded["digest"] = json!("");
    let mut removed = f.physical.clone();
    removed["state"] = json!("new");
    let mut replacement = f.physical.clone();
    replacement["size"] = json!(315);
    let other = json!({"name":"ignored","state":"uploaded"});
    let page = release(&f.plan, json!([discarded, other, replacement]));
    let (reader, done) = scripted([page.clone()]);
    assert_eq!(
        reader.compiler_assets(f.plan["version"].as_str().unwrap())?,
        vec![replacement, other]
    );
    done();
    let (mut reader, done) = scripted([
        volumes(&f.plan),
        page,
        volumes(&f.plan),
        release(&f.plan, json!([])),
        volumes(&f.plan),
        release(&f.plan, json!([f.physical, removed])),
    ]);
    let execution = json!({"compiler_origins":f.origins});
    let inv = prepare(&execution, deadline())?.inventory(&f.plan, &mut reader)?;
    assert_eq!(full(&inv, "D5.A")["bytes"], 315);
    let inv = prepare(&execution, deadline())?.inventory(&f.plan, &mut reader)?;
    assert!(inv.physical.is_empty() && inv.receipts.is_empty());
    done();
    Ok(())
}
