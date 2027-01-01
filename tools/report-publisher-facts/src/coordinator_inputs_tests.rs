#![cfg(not(verus_keep_ghost))]

use crate::{
    coordinator_inputs::{discover, Releases},
    coordinator_wave::Exchange,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Rows = BTreeMap<String, Value>;
type Read = (&'static str, Value, Result<Value>);
const DEADLINE: u64 = 120_125_000_000;
const INVENTORY: &str = "report-compiler-inventory";
const INHERITED: &str = "report-inherited-compilers";
const HEAD: &str = "2026-01-01T00:00:00Z";

// Both readers consume one script. Unexpected, skipped and reordered reads fail.
struct Reader<'a>(&'a RefCell<VecDeque<Read>>);

impl Exchange for Reader<'_> {
    fn deadline_ns(&self) -> u64 {
        DEADLINE
    }

    fn request(&mut self, verb: &str, input: &Value) -> Result<Value> {
        let (expected, payload, reply) = self.0.borrow_mut().pop_front().expect("unexpected read");
        assert_eq!(verb, expected);
        assert_eq!(*input, payload, "{verb}");
        reply
    }
}

impl Releases for Reader<'_> {
    fn checkpoints(&mut self, plan: &Value) -> Result<Vec<Value>> {
        Ok(serde_json::from_value(self.request("checkpoints", plan)?)?)
    }

    fn splits(&mut self, ready: &Value) -> Result<Rows> {
        Ok(serde_json::from_value(self.request("splits", ready)?)?)
    }

    fn noncoherent(&mut self, plan: &Value) -> Result<Rows> {
        Ok(serde_json::from_value(self.request("noncoherent", plan)?)?)
    }

    fn origins(&self) -> Value {
        panic!("discovery must not export the origin cache")
    }
}

fn replay(plan: &Value, reads: Vec<Read>) -> Result<Value> {
    let script = RefCell::new(VecDeque::from(reads));
    let targets = json!({
        "D5.A":{"key":"3".repeat(64),"report_inputs":["D5.A"]},
        "D5.B":{"key":"4".repeat(64),"report_inputs":["D5.A","D5.B"]},
    });
    let result = discover(
        plan,
        &targets,
        DEADLINE,
        &mut Reader(&script),
        &mut Reader(&script),
    );
    assert!(
        script.borrow().is_empty(),
        "missing reads: {:?}",
        script.borrow()
    );
    let inputs = result?;
    Ok(json!({"available":inputs.available, "paired":inputs.paired,
              "receipts":inputs.receipts, "snapshot":inputs.snapshot}))
}

fn digest(value: Value) -> String {
    format!("{:x}", Sha256::digest(serde_json::to_vec(&value).unwrap()))
}

fn shard(group: &str, inputs: Value) -> Value {
    let key = format!("v4.29.0-{group}.tar.gz");
    let members: Vec<_> = inputs.as_array().unwrap().iter().map(|p| &p[0]).collect();
    let fingerprint = digest(json!([
        ["lean-module-shards-v1", "compiler"],
        "a".repeat(40),
        inputs
    ]));
    json!({"key":key,"asset":key,"members":members,"artifact_kind":"compiler","fingerprint":fingerprint})
}

fn pair_a() -> Value {
    let key = "v4.29.0-D5.A.tar.gz-report";
    json!({"D5.A":{"key":key,"asset":key,"members":["D5.A"],"artifact_kind":"report",
        "fingerprint":"18a6e1a735e0c51a564adaa7848d5dd6d58e5702e2d3a1b176a6cfd98cd00ee9"}})
}

fn scoped(plan: &Value) -> Value {
    let mut scoped = plan.clone();
    scoped["source_only"] = json!(true);
    scoped
}

fn inherited(plan: &Value, reply: Value) -> Read {
    let rows: Vec<_> = plan["inherited"].as_object().unwrap().iter().collect();
    let request = json!({"shards":plan["shards"],"inherited":rows,"deadline_ns":DEADLINE,
        "dag":plan.get("compiler_dag").cloned().unwrap_or_else(||json!({}))});
    (INHERITED, request, Ok(reply))
}

fn empty() -> Value {
    json!({"physical":[],"members":{},"seeds":{}})
}

fn snapshot() -> Read {
    (
        INVENTORY,
        json!("snapshot"),
        Ok(json!({"entries":{},"head":HEAD,"after":null,"gaps":[2]})),
    )
}

fn base() -> Value {
    let source = "b".repeat(40);
    let shard = shard(
        "D5.All",
        json!([["D5.A", "1".repeat(64)], ["D5.B", "2".repeat(64)]]),
    );
    json!({"schema":"lean-module-shards-v1","mathlib":"a".repeat(40),"mathlib_version":"v4.29.0",
        "kind":"compiler","source":source,"version":format!("lean-modules-{source}"),
        "targets":{"D5.A":{"key":"1".repeat(64),"shard":"D5.All"},
                   "D5.B":{"key":"2".repeat(64),"shard":"D5.All"}},
        "shards":{"D5.All":shard},"inherited":{}})
}

// The child's key sorts before its parent's. Output must follow dependencies.
struct Dag {
    plan: Value,
    entries: Value,
    receipts: Value,
}

fn dag() -> Dag {
    let mut plan = base();
    let mut entries = json!({});
    let mut receipts = vec![];
    let mut units = json!({});
    let mut deps = json!([]);
    let mut parents = json!([]);
    let context = "9".repeat(64);
    for (name, sha) in [("D5.A", "5".repeat(64)), ("D5.B", "6".repeat(64))] {
        let inputs = json!([[name, plan["targets"][name]["key"]]]);
        let key = digest(json!([
            "lean-compiler-unit-v3",
            plan["mathlib"],
            inputs,
            context
        ]));
        let id = digest(json!(["lean-compiler-checkpoint-v3", key, parents]));
        let asset = format!("compiler-unit-{key}.tar.gz");
        let mut row = json!({"asset":asset,"key":asset,"fingerprint":key,
            "members":[name],"artifact_kind":"compiler"});
        units[&key] = row.clone();
        units[&key]["deps"] = deps;
        units[&key]["context"] = json!(context);
        let entry = json!({"sha256":sha,"bytes":23,"version":"actions-cache"});
        row.as_object_mut()
            .unwrap()
            .extend(entry.as_object().unwrap().clone());
        row["cache_id"] = json!(id);
        receipts.push(json!([key, row]));
        entries[&id] = entry;
        parents = json!([[key, id, sha]]);
        deps = json!([key]);
    }
    plan["compiler_dag"] = json!({"coherent":true,"units":units,"seeds":{"rows":{},"owners":{}}});
    Dag {
        plan,
        entries,
        receipts: json!(receipts),
    }
}

#[test]
fn polls_replace_entries_and_only_explicit_gaps_while_preserving_scan_times() -> Result<()> {
    let Dag {
        plan,
        entries,
        receipts,
    } = dag();
    for gaps in [None, Some(json!([])), Some(json!([3]))] {
        let mut changes = json!({"entries":entries,"head":"2026-01-01T00:00:01Z","after":HEAD});
        if let Some(value) = &gaps {
            changes["gaps"] = value.clone();
        }
        let output = replay(
            &plan,
            vec![
                snapshot(),
                inherited(&plan, empty()),
                ("checkpoints", scoped(&plan), Ok(json!([]))),
                (INVENTORY, json!("poll"), Ok(changes)),
            ],
        )?;
        assert_eq!(
            output,
            json!({"available":["D5.A","D5.B"],"paired":{},"receipts":receipts,
            "snapshot":{"head":HEAD,"after":null,"gaps":gaps.unwrap_or_else(||json!([2])),"entries":entries}})
        );
    }
    Ok(())
}

#[test]
fn malformed_inventory_stops_on_the_responsible_read() {
    let plan = dag().plan;
    let missing = json!({"head":HEAD, "after":null, "gaps":[2]});
    let result = replay(&plan, vec![(INVENTORY, json!("snapshot"), Ok(missing))]).unwrap_err();
    assert_eq!(result.to_string(), "missing compiler inventory");
    for invalid in [json!({}), json!({"entries":[]})] {
        assert!(replay(
            &plan,
            vec![
                snapshot(),
                inherited(&plan, empty()),
                ("checkpoints", scoped(&plan), Ok(json!([]))),
                (INVENTORY, json!("poll"), Ok(invalid)),
            ],
        )
        .is_err());
    }
}

#[test]
fn eviction_and_changed_parent_bytes_disqualify_stale_descendants() -> Result<()> {
    let Dag {
        plan,
        entries,
        receipts,
    } = dag();
    let parent = receipts[0][1]["cache_id"].as_str().unwrap();
    for evicted in [true, false] {
        let mut polled = entries.clone();
        let mut expected = json!([receipts[0]]);
        if evicted {
            polled.as_object_mut().unwrap().remove(parent);
            expected = json!([]);
        } else {
            polled[parent]["sha256"] = json!("7".repeat(64));
            expected[0][1]["sha256"] = polled[parent]["sha256"].clone();
        }
        let output = replay(
            &plan,
            vec![
                (
                    INVENTORY,
                    json!("snapshot"),
                    Ok(json!({"entries":entries,"head":HEAD,"after":HEAD,"gaps":[]})),
                ),
                inherited(&plan, empty()),
                ("checkpoints", scoped(&plan), Ok(json!([]))),
                (INVENTORY, json!("poll"), Ok(json!({"entries":polled}))),
            ],
        )?;
        assert_eq!(output["receipts"], expected);
        assert_eq!(
            output["snapshot"],
            json!({"entries":polled,"head":HEAD,"after":HEAD,"gaps":[]})
        );
        assert_eq!(
            output["available"],
            if evicted { json!([]) } else { json!(["D5.A"]) }
        );
        assert_eq!(output["paired"], json!({}));
    }
    Ok(())
}

fn assemble(mut row: Value, outputs: Value) -> Value {
    let assembly = digest(json!([row["fingerprint"], outputs]));
    let id = digest(json!([row["key"], assembly]));
    row["assembly"] = json!(assembly);
    row["asset"] = json!(format!("compiler-shard-{id}.tar.gz"));
    row
}

#[test]
fn physical_receipt_pairs_only_under_the_persisted_split() -> Result<()> {
    let Dag {
        plan,
        mut entries,
        mut receipts,
    } = dag();
    let mut ready = scoped(&plan);
    let a = &receipts[0][1];
    let first = json!(["D5.A", a["sha256"]]);
    ready["shards"]["D5.All"] = assemble(
        plan["shards"]["D5.All"].clone(),
        json!([first, ["D5.B", receipts[1][1]["sha256"]]]),
    );
    let mut part = assemble(
        shard("D5.A", json!([["D5.A", "1".repeat(64)]])),
        json!([first]),
    );
    part["group"] = json!("D5.A");
    part["version"] = plan["version"].clone();
    part["bytes"] = json!(100);
    part["sha256"] = json!("8".repeat(64));
    part["origins"] =
        json!({(receipts[0][0].as_str().unwrap()):[a["cache_id"],a["sha256"],a["bytes"]]});
    entries[a["cache_id"].as_str().unwrap()]["sha256"] = json!("7".repeat(64));
    receipts[0][1]["physical"] = json!([part]);
    let split = json!({"D5.All":{"D5.A":["D5.A"],"D5.B":["D5.B"]}});
    for (layout, paired) in [(split, pair_a()), (json!({}), json!({}))] {
        let output = replay(
            &plan,
            vec![
                snapshot(),
                inherited(&plan, empty()),
                ("checkpoints", scoped(&plan), Ok(json!([part]))),
                (INVENTORY, json!("poll"), Ok(json!({"entries":entries}))),
                ("splits", ready.clone(), Ok(layout)),
            ],
        )?;
        assert_eq!(output["available"], json!(["D5.A", "D5.B"]));
        assert_eq!(output["paired"], paired);
        assert_eq!(output["receipts"], receipts);
    }
    Ok(())
}

#[test]
fn historic_split_uses_matching_physical_rows_without_inventory_reads() -> Result<()> {
    let plan = base();
    let mut row = shard("D5.A", json!([["D5.A", "1".repeat(64)]]));
    row["version"] = plan["version"].clone();
    row["sha256"] = json!("8".repeat(64));
    row["bytes"] = json!(100);
    let output = replay(
        &plan,
        vec![
            inherited(&plan, empty()),
            ("noncoherent", scoped(&plan), Ok(json!({"D5.A":row}))),
        ],
    )?;
    assert_eq!(
        output,
        json!({"available":["D5.A"],"paired":pair_a(),"receipts":[],"snapshot":{}})
    );
    Ok(())
}

#[test]
fn historical_partial_replaces_the_inherited_owner_and_all_member_digests() -> Result<()> {
    let mut plan = base();
    let mut old = plan["shards"]["D5.All"].clone();
    old["sha256"] = json!("8".repeat(64));
    old["bytes"] = json!(100);
    old["version"] = json!(format!("lean-modules-{}", "c".repeat(40)));
    plan["inherited"] = json!({"D5.All":old});
    let reply =
        json!({"physical":["D5.All"],"members":{"D5.A":"D5.All","D5.B":"D5.All"},"seeds":{}});
    let legacy = format!("{}-D5.All", "a".repeat(40));
    let mut latest = old.clone();
    latest["sha256"] = json!("7".repeat(64));
    latest["version"] = plan["version"].clone();
    latest["key"] = json!(legacy);
    latest["asset"] = json!(format!("{legacy}.tar.gz"));
    for (rows, key) in [
        (json!({}), &old["key"]),
        (json!({"D5.All":latest}), &latest["key"]),
    ] {
        let output = replay(
            &plan,
            vec![
                inherited(&plan, reply.clone()),
                ("noncoherent", scoped(&plan), Ok(rows)),
            ],
        )?;
        let key = format!("{}-report", key.as_str().unwrap());
        let paired = json!({"D5.All":{"key":key,"asset":key,"members":["D5.A","D5.B"],
            "artifact_kind":"report",
            "fingerprint":"9fbf032af0332a9e3004ca77dea0590f58974c99e43b7ef8551eb4be348f670c"}});
        assert_eq!(
            output,
            json!({"available":["D5.A","D5.B"],"paired":paired,"receipts":[],"snapshot":{}})
        );
    }
    Ok(())
}

#[test]
fn inherited_groups_members_and_seeds_can_differ_between_reads() -> Result<()> {
    let mut plan = base();
    let mut old = shard(
        "D5.All",
        json!([["D5.A", "1".repeat(64)], ["D5.B", "2".repeat(64)]]),
    );
    old["version"] = json!(format!("lean-modules-{}", "c".repeat(40)));
    old["sha256"] = json!("8".repeat(64));
    old["bytes"] = json!(100);
    plan["inherited"] = json!({"D5.All":old});
    let mut seed = shard("D5.B", json!([["D5.B", "2".repeat(64)]]));
    seed["version"] = json!(format!("lean-modules-{}", "d".repeat(40)));
    seed["sha256"] = json!("7".repeat(64));
    seed["bytes"] = json!(99);
    plan["compiler_dag"] = json!({"coherent":true,"units":{},
        "seeds":{"owners":{"D5.B":"prior"},"rows":{"prior":seed}}});
    let reply = json!({"physical":["D5.All"],"members":{"D5.A":"D5.All"},"seeds":{"D5.B":"prior"}});
    let result = replay(
        &plan,
        vec![
            snapshot(),
            inherited(&plan, reply),
            ("checkpoints", scoped(&plan), Ok(json!([]))),
            (INVENTORY, json!("poll"), Ok(json!({"entries":{}}))),
        ],
    )?;
    assert_eq!(result["available"], json!(["D5.A", "D5.B"]));
    assert_eq!(result["paired"], json!({}));
    assert_eq!(result["receipts"], json!([]));
    for invalid in [
        json!({"physical":["D5.All","D5.All"],"members":{},"seeds":{}}),
        json!({"physical":["missing"],"members":{},"seeds":{}}),
        json!({"physical":[],"members":{"D5.A":"missing"},"seeds":{}}),
        json!({"physical":[],"members":{},"seeds":{"D5.B":"missing"}}),
        json!({"physical":[],"members":{"D5.B":"D5.All"},"seeds":{"D5.B":"prior"}}),
    ] {
        let err = replay(&plan, vec![snapshot(), inherited(&plan, invalid)]).unwrap_err();
        assert_eq!(
            err.to_string(),
            "invalid report-inherited-compilers response"
        );
    }
    Ok(())
}

#[test]
fn reader_failures_stop_before_the_next_observation() {
    let plan = dag().plan;
    let failure = || Err("reader failed".into());
    let mut reads = vec![
        snapshot(),
        inherited(&plan, empty()),
        ("checkpoints", scoped(&plan), Ok(json!([]))),
        (INVENTORY, json!("poll"), Ok(json!({"entries":{}}))),
    ];
    while let Some((verb, input, _)) = reads.pop() {
        let mut prefix: Vec<_> = reads
            .iter()
            .map(|(v, i, r)| (*v, i.clone(), Ok(r.as_ref().unwrap().clone())))
            .collect();
        prefix.push((verb, input, failure()));
        assert_eq!(
            replay(&plan, prefix).unwrap_err().to_string(),
            "reader failed"
        );
    }
    let plan = base();
    let err = replay(
        &plan,
        vec![
            inherited(&plan, empty()),
            ("noncoherent", scoped(&plan), failure()),
        ],
    )
    .unwrap_err();
    assert_eq!(err.to_string(), "reader failed");
}
