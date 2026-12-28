use super::{allocate, decode_shares, Share};
use crate::{profile, Dag};
use serde_json::{json, Value};
use std::collections::BTreeMap;

fn key(slot: usize) -> String {
    format!("{slot:064x}")
}

fn plan(rows: Vec<Value>) -> Dag {
    let units: BTreeMap<_, _> = rows
        .into_iter()
        .enumerate()
        .map(|(slot, row)| (key(slot), row))
        .collect();
    named_plan(&units)
}

fn named_plan(units: &impl serde::Serialize) -> Dag {
    let bytes = serde_json::to_vec(&json!({"compiler_dag":{"units":units}})).unwrap();
    serde_json::from_slice::<crate::Plan>(&bytes)
        .unwrap()
        .compiler_dag
}

fn compile(slot: usize) -> Value {
    json!({"kind":"compile","module":format!("D5.Example{slot}"),"backend":"product","deps":[]})
}

fn names(prefix: &str, count: usize) -> Vec<String> {
    (0..count).map(|i| format!("{prefix}{i}")).collect()
}

fn audit(slot: usize, count: usize) -> Value {
    let owners = names("D5.Owner", count);
    json!({"kind":"audit","module":format!("D5.Example{slot}"),"backend":"product","deps":[],
           "basis":[],"owners":owners,"comparisons":["strict","hosted"]})
}

fn share(seconds: u32, stage: u8) -> Share {
    Share {
        seconds,
        stage,
        deferred: false,
    }
}

#[test]
fn final_wave_deduplicates_overlapping_imports_before_allocation() {
    let mut rows = vec![compile(0), compile(1), audit(2, 0), audit(3, 0)];
    for row in &mut rows[2..] {
        row["owners"] = json!(["D5.A", "D5.B"]);
        row["basis"] = json!(["OmegaInit.Core"]);
    }
    let groups = vec![vec![key(0), key(1)], vec![key(2), key(3)]];
    let assigned = allocate(
        plan(rows),
        1200.0,
        vec![vec![], vec![], groups.clone()],
        |request| {
            // Each backend imports one basis and the same two distinct owners. Load is 3 + 3 + 3.
            assert_eq!(
                serde_json::to_value(request)?,
                json!({
                    "seconds":1200,"minimum_batch_size":8,"displaced_stage":2,
                    "waves":[[],[],[
                        {"id":"2-0","size":2,"load":0,"stage":0,"tail_weight":0},
                        {"id":"2-1","size":2,"load":9,"stage":0,"tail_weight":0}
                    ]]
                })
            );
            Ok(BTreeMap::from([
                ("2-0".into(), share(282, 0)),
                ("2-1".into(), share(918, 0)),
            ]))
        },
    )
    .unwrap();
    assert_eq!(assigned.len(), 2);
    for (i, (id, row)) in assigned.iter().enumerate() {
        assert_eq!(id, &format!("2-{i}"));
        assert_eq!(row.wave, 2);
        assert_eq!(row.keys, groups[i]);
        assert_eq!(row.seconds, [282, 918][i]);
        assert_eq!(row.audit_stage, None);
        assert!(!row.deferred);
    }
}

#[test]
fn hosted_audits_select_stages_before_the_scheduler_replies() {
    let dag = plan(vec![compile(0), audit(1, 39), compile(2), audit(3, 70)]);
    let groups = (0..4).map(|slot| vec![key(slot)]).collect();
    let assigned = allocate(dag, 7200.0, vec![vec![], vec![], groups], |request| {
        assert_eq!(request.seconds, 7200);
        assert_eq!(
            serde_json::to_value(&request.waves)?,
            json!([[],[],[
                {"id":"2-0","size":1,"load":0,"stage":0,"tail_weight":0},
                {"id":"2-1","size":1,"load":117,"stage":1,"tail_weight":0},
                {"id":"2-2","size":1,"load":0,"stage":0,"tail_weight":0},
                {"id":"2-3","size":1,"load":210,"stage":2,"tail_weight":0}
            ]])
        );
        Ok(BTreeMap::from([
            ("2-0".into(), share(42, 0)),
            ("2-1".into(), share(2558, 1)),
            ("2-2".into(), share(43, 0)),
            ("2-3".into(), share(4557, 2)),
        ]))
    })
    .unwrap();
    assert_eq!(assigned.len(), 4);
    for (slot, (id, row)) in assigned.iter().enumerate() {
        assert_eq!(id, &format!("2-{slot}"));
        assert_eq!(row.keys, [key(slot)]);
        assert_eq!(row.wave, 2);
        assert_eq!(row.seconds, [42, 2558, 43, 4557][slot]);
        assert_eq!(row.audit_stage, [None, Some(1), None, Some(2)][slot]);
        assert!(!row.deferred);
    }
}

#[test]
fn distinct_ordered_bases_and_comparisons_keep_separate_owner_sets() {
    let mut first = audit(0, 2);
    first["basis"] = json!(["A", "B"]);
    let mut second = audit(1, 2);
    second["basis"] = json!(["B", "A"]);
    second["comparisons"] = json!(["hosted"]);
    let mut overlap = first.clone();
    overlap["comparisons"] = json!(["hosted"]);
    overlap["owners"] = json!(["D5.Owner1", "D5.Owner2", "D5.Owner2"]);
    let dag = plan(vec![first, second, overlap]);
    let row = profile(&[key(0), key(1), key(2)], &dag.units).unwrap();
    // Hosted [A,B] has three distinct owners. Strict [A,B] and hosted [B,A]
    // each have two. Adding both basis entries gives 5 + 4 + 4 + max(5,4,4).
    assert_eq!((row.load, row.audit_stage, row.tail_weight), (18, 0, 0));
}

fn workspaces() -> (Value, Value) {
    let mut d5 = audit(0, 65);
    d5["backend"] = json!("both");
    let mut reg = d5.clone();
    reg["module"] = json!("Reg.Example1");
    reg["owners"] = json!(names("Reg.Owner", 65));
    (d5, reg)
}

#[test]
fn heavy_audits_need_distinct_workspaces_for_tail_weight() {
    let (first, mut second) = workspaces();
    for (module, backend, tail) in [
        ("Reg.Example1", "both", 392),
        ("D5.Example1", "both", 0),
        ("D5.Example1", "reference", 392),
    ] {
        second["module"] = json!(module);
        second["backend"] = json!(backend);
        let dag = plan(vec![first.clone(), second.clone()]);
        let row = profile(&[key(0), key(1)], &dag.units).unwrap();
        // Two separate heavy workspaces contribute 195 each plus two keys.
        assert_eq!(
            (row.load, row.audit_stage, row.tail_weight),
            (390, 2, tail),
            "{module} {backend}"
        );
    }
}

#[test]
fn empty_groups_are_legal_but_a_comparison_requires_owners() {
    let empty = json!({"kind":"audit","module":"D5.Link","backend":"product"});
    let mut missing = empty.clone();
    missing["comparisons"] = json!(["hosted"]);
    let dag = plan(vec![empty, audit(1, 0), missing, compile(3)]);
    for keys in [vec![], vec![key(0)], vec![key(1)], vec![key(3), key(0)]] {
        let row = profile(&keys, &dag.units).unwrap();
        assert_eq!((row.load, row.audit_stage, row.tail_weight), (0, 0, 0));
    }
    let waves = vec![vec![], vec![], vec![vec![key(0)], vec![key(2)]]];
    let err = allocate(dag, 1200.0, waves, |_| {
        panic!("invalid plan reached the scheduler")
    })
    .err()
    .unwrap();
    assert!(err.to_string().contains("missing owners"));
    let workers = allocate(plan(vec![]), 0.5, vec![vec![], vec![], vec![]], |_| {
        panic!("empty waves reached the scheduler")
    })
    .unwrap();
    assert!(workers.is_empty());
}

fn keys(batch: &str) -> Vec<String> {
    batch.split_whitespace().map(str::to_owned).collect()
}

fn examples() -> Value {
    let (d5, reg) = workspaces();
    let mut owners = names("Owner", 82);
    owners.extend_from_within(..);
    json!({
        "compile": compile(0), "reg": reg, "d5": d5,
        "hosted": {"kind":"audit","module":"Hosted","backend":"product","deps":[],
                   "basis":names("Basis", 32),"owners":owners,"comparisons":["hosted"]},
        "paired": audit(1, 27), "single": audit(2, 45),
        "border": {"kind":"audit","module":"Border","backend":"product","deps":[],
                   "basis":["X"],"owners":names("T", 89),"comparisons":["hosted"]},
        "p15": audit(3, 15), "p16": audit(4, 16),
        "base": {"kind":"audit","module":"Core","backend":"both","basis_only":true,
                 "owners":[],"comparisons":["hosted"]},
        "same": {"kind":"audit","module":"Other","backend":"both","basis":["Core"],
                 "owners":["Owner"],"comparisons":["hosted"]}
    })
}

#[test]
fn profiles_count_basis_only_imports_and_stage_distinct_environments() {
    let mut units = examples();
    for (id, basis) in [("order1", ["A", "B"]), ("order2", ["B", "A"])] {
        units[id] = units["same"].clone();
        units[id]["basis"] = json!(basis);
    }
    let dag = named_plan(&units);
    for (batch, expected) in [
        ("compile", (0, 0, 0)),
        ("hosted", (228, 1, 0)),
        ("paired", (81, 0, 0)),
        ("hosted paired", (282, 2, 0)),
        ("base same", (4, 0, 0)),
        ("order1 order2", (9, 0, 0)),
        ("single", (135, 1, 0)),
        ("border p15", (210, 1, 0)),
        ("border p16", (212, 2, 0)),
    ] {
        let row = profile(&keys(batch), &dag.units).unwrap();
        assert_eq!(
            (row.load, row.audit_stage, row.tail_weight),
            expected,
            "{batch}"
        );
    }
    let missing = keys("missing");
    let err = profile(&missing, &dag.units).err().unwrap();
    assert_eq!(err.to_string(), "unknown unit missing");
    let waves = vec![vec![], vec![], vec![keys("base"), missing]];
    let rejected = allocate(dag, 600.0, waves, |_| panic!("scheduled an unknown unit"));
    assert!(rejected.is_err());
}

#[test]
fn whole_seconds_and_batch_identity_survive_an_unordered_reply() {
    let waves = vec![
        vec![keys("compile")],
        vec![],
        vec![keys("hosted"), keys("paired")],
    ];
    let assigned = allocate(named_plan(&examples()), 601.5, waves, |request| {
        assert_eq!(request.seconds, 601);
        decode_shares(
            br#"{
                "2-1":{"seconds":159,"stage":0,"deferred":false},
                "2-0":{"seconds":439,"stage":1,"deferred":false},
                "0-0":{"seconds":3,"stage":0,"deferred":false}
            }"#,
        )
    })
    .unwrap();
    assert_eq!(
        serde_json::to_value(assigned).unwrap(),
        json!([
            ["0-0", {"wave":0,"keys":["compile"],"seconds":3}],
            ["2-0", {"wave":2,"keys":["hosted"],"seconds":439,"audit_stage":1}],
            ["2-1", {"wave":2,"keys":["paired"],"seconds":159}]
        ])
    );
}

// Phase 3 denotes the deferred batch. Only its flag travels on the wire.
fn phases(units: &Value, groups: &[Vec<String>], scheduled: &[u8]) -> Vec<u8> {
    assert_eq!(groups.len(), scheduled.len());
    let waves = vec![vec![], vec![], groups.to_vec()];
    let assigned = allocate(named_plan(units), 600.0, waves, |request| {
        if scheduled[0] == 3 {
            assert_eq!(request.waves[2][0].tail_weight, 392);
        }
        let seconds = 600 / scheduled.len() as u32;
        Ok(scheduled
            .iter()
            .enumerate()
            .map(|(slot, &phase)| {
                let mut row = share(seconds, if phase == 3 { 0 } else { phase });
                row.deferred = phase == 3;
                (format!("2-{slot}"), row)
            })
            .collect())
    })
    .unwrap();
    assert_eq!(assigned.len(), groups.len());
    assert_eq!(
        assigned.iter().map(|(_, row)| row.seconds).sum::<u32>(),
        600
    );
    assigned
        .iter()
        .enumerate()
        .map(|(slot, (id, row))| {
            assert_eq!(id, &format!("2-{slot}"));
            assert_eq!(row.wave, 2);
            assert_eq!(row.keys, groups[slot]);
            if row.deferred {
                assert_eq!(row.audit_stage, None);
                3
            } else {
                row.audit_stage.unwrap_or(0)
            }
        })
        .collect()
}

#[test]
fn strict_only_batches_wait_for_independent_peers_at_sixty_units() {
    let mut units = examples();
    let strict = names("strict", 121);
    for (i, id) in strict.iter().enumerate() {
        units[id.as_str()] = json!({
            "kind":"audit","module":format!("D5.S{i}"),"backend":"both","deps":[],
            "owners":[format!("Q{i}")],"comparisons":["strict"]
        });
    }
    let mut peers = vec![
        keys("reg d5"),
        keys("border p16"),
        keys("hosted"),
        keys("paired"),
    ];
    assert_eq!(phases(&units, &peers, &[3, 2, 1, 0]), [3, 2, 1, 0]);
    for (count, expected) in [(59, [2, 0]), (60, [1, 2]), (61, [1, 2])] {
        let groups = [keys("border p16"), strict[..count].to_vec()];
        assert_eq!(phases(&units, &groups, &[2, 0]), expected, "{count}");
    }
    // Strict reordering first moves the opener to two and the hosted peer to one.
    let groups = [
        keys("hosted"),
        strict[..60].to_vec(),
        keys("compile single"),
    ];
    assert_eq!(phases(&units, &groups, &[2, 0, 1]), [0, 2, 1]);
    // Compile staging can also remove the last opener.
    units["other"] = compile(7);
    let mut compiled = strict[..32].to_vec();
    compiled.push("other".into());
    let groups = [keys("single compile"), keys("hosted"), compiled];
    assert_eq!(phases(&units, &groups, &[1, 1, 0]), [1, 0, 2]);

    let scheduled = [3, 2, 1, 0, 2, 0];
    peers.extend([strict[..59].to_vec(), strict[59..117].to_vec()]);
    assert_eq!(phases(&units, &peers, &scheduled), scheduled);
    peers[4] = strict[..61].to_vec();
    peers[5] = strict[61..].to_vec();
    assert_eq!(phases(&units, &peers, &scheduled), [3, 1, 1, 0, 2, 2]);

    peers.remove(3);
    units["p16"]["deps"] = json!(["hosted"]);
    assert_eq!(phases(&units, &peers, &[3, 2, 1, 2, 0]), [3, 2, 1, 2, 2]);
    units["p16"]["deps"] = json!(["strict61"]);
    assert_eq!(phases(&units, &peers, &[3, 2, 1, 2, 0]), [3, 2, 1, 2, 0]);
    units["p16"].as_object_mut().unwrap().remove("deps");
    assert_eq!(phases(&units, &peers, &[3, 2, 1, 2, 0]), [3, 2, 1, 2, 0]);
}

#[test]
fn only_compilation_with_direct_hosted_clients_on_an_empty_basis_stays_in_stage_one() {
    let mut units = examples();
    units["base"]["deps"] = json!([]);
    units["p15"]["comparisons"] = json!(["strict"]);
    units["p16"]["comparisons"] = json!(["hosted"]);
    for i in 1..=4 {
        units[format!("c{i}")] = compile(i);
    }
    let mut groups = [
        keys("compile single"),
        keys("p16 c1"),
        keys("c2 base"),
        keys("hosted c3"),
        keys("c4 p15 border"),
        keys("paired"),
    ];
    assert_eq!(phases(&units, &groups[..2], &[1; 2]), [1; 2]);
    assert_eq!(phases(&units, &groups[2..], &[1; 4]), [1; 4]);
    let split = [keys("compile"), keys("single"), keys("p16 c1")];
    assert_eq!(phases(&units, &split, &[1, 1, 2]), [1, 1, 2]);
    let mut expected = [1, 1, 0, 0, 0, 0];
    for _ in 0..groups.len() {
        assert_eq!(phases(&units, &groups, &[1; 6]), expected, "{groups:?}");
        groups.rotate_left(1);
        expected.rotate_left(1);
    }
}

#[test]
fn opening_peers_requires_an_independent_wave_without_an_opener() {
    let mut units = examples();
    let groups = [
        keys("compile single"),
        keys("hosted"),
        keys("border p16"),
        keys("reg d5"),
    ];
    let scheduled = [1, 1, 2, 3];
    assert_eq!(phases(&units, &groups, &scheduled), [1, 0, 2, 3]);
    let open = [1, 1, 0, 3];
    assert_eq!(phases(&units, &groups, &open), open);

    // A dependency outside the two stage-one batches blocks the whole wave.
    units["reg"]["deps"] = json!(["p16"]);
    assert_eq!(phases(&units, &groups, &scheduled), scheduled);
    units["reg"].as_object_mut().unwrap().remove("deps");
    assert_eq!(phases(&units, &groups, &scheduled), scheduled);
}

#[test]
fn invalid_scheduler_replies_reject_the_entire_allocation() {
    let one = r#"{"seconds":1,"stage":0,"deferred":false}"#;
    let tail = r#"{"seconds":1,"stage":0,"deferred":true}"#;
    let pair = |a: &str, b: &str| format!(r#"{{"0-0":{a},"0-1":{b}}}"#);
    let run = |reply: &str, budget| {
        let waves = vec![vec![keys("compile"), keys("empty")]];
        let units = json!({
            "compile":compile(0),"empty":{"kind":"audit","module":"D5.Link","backend":"product"}
        });
        allocate(named_plan(&units), budget, waves, |_| {
            decode_shares(reply.as_bytes())
        })
    };
    let valid = pair(one, one);
    assert!(run(&valid, 2.0).is_ok());
    assert!(run(&valid, 3.0).is_err());
    for reply in [
        format!(r#"{{"0-0":{one},"0-0":{one},"0-1":{one}}}"#),
        format!(r#"{{"0-0":{one}}}"#),
        format!(r#"{{"0-0":{one},"0-1":{one},"other":{one}}}"#),
        pair(tail, tail),
        pair(one, r#"{"seconds":0,"stage":0,"deferred":false}"#),
        pair(one, r#"{"seconds":3,"stage":0,"deferred":false}"#),
        pair(one, r#"{"seconds":1,"stage":1,"deferred":false}"#),
    ] {
        assert!(run(&reply, 2.0).is_err(), "{reply}");
    }
}
