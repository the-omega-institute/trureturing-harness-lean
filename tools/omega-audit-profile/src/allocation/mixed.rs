use super::*;
use serde_json::json;

fn audit(name: &str, comparisons: &[&str]) -> serde_json::Value {
    json!({"kind":"audit","module":name,"backend":"both","comparisons":comparisons,
           "owners":[name],"deps":[]})
}

fn hosted(n: usize) -> Vec<serde_json::Value> {
    (0..n)
        .map(|i| audit(&format!("D5.M{i}"), &["strict", "hosted"]))
        .collect()
}

fn stages(rows: Vec<serde_json::Value>, peer: u8, strict: bool) -> (Option<u8>, Option<u8>) {
    let mut units = serde_json::Map::new();
    let mut groups = Vec::new();
    for (idx, batch) in [
        rows,
        (0..60)
            .map(|i| {
                audit(
                    &format!("D5.S{i}"),
                    if strict { &["strict"] } else { &["hosted"] },
                )
            })
            .collect(),
    ]
    .into_iter()
    .enumerate()
    {
        let mut keys = Vec::new();
        for (i, row) in batch.into_iter().enumerate() {
            let key = format!("batch{idx}_{i}");
            units.insert(key.clone(), row);
            keys.push(key);
        }
        groups.push(keys);
    }
    let dag = serde_json::from_str(&json!({"units":units}).to_string()).unwrap();
    let assigned = allocate(dag, 130.0, vec![vec![], vec![], groups.clone()], |req| {
        assert_eq!(req.waves[2].len(), 2);
        Ok([peer, 0]
            .into_iter()
            .enumerate()
            .map(|(i, stage)| {
                (
                    format!("2-{i}"),
                    Share {
                        seconds: 65,
                        stage,
                        deferred: false,
                    },
                )
            })
            .collect())
    })
    .unwrap();
    for ((_, batch), keys) in assigned.iter().zip(groups) {
        assert_eq!(batch.keys, keys);
        assert_eq!(batch.seconds, 65);
        assert!(!batch.deferred);
    }
    (assigned[0].1.audit_stage, assigned[1].1.audit_stage)
}

#[test]
fn mixed_compile_and_hosted_preserve_the_large_group() {
    for n in [59, 60, 61] {
        let mut batch = hosted(n);
        batch.push(json!({"kind":"compile","deps":[]}));
        assert_eq!(
            stages(batch, 2, true),
            (Some(if n == 59 { 1 } else { 2 }), Some(2))
        );
    }
}

#[test]
fn distinct_strict_comparisons_preserve_the_large_hosted_group() {
    let mut batch = hosted(60);
    assert_eq!(stages(batch.clone(), 2, true), (Some(1), Some(2)));
    batch[2]["basis"] = json!(["Base"]);
    assert_eq!(stages(batch.clone(), 2, true), (Some(2), Some(2)));
    batch[2]["comparisons"] = json!(["hosted"]);
    assert_eq!(stages(batch, 2, true), (Some(1), Some(2)));
}

#[test]
fn repeated_names_basis_only_and_compiler_inputs_are_not_additional_clients() {
    let mut batch = hosted(59);
    batch.push(batch[0].clone());
    let mut base = audit("D5.Base", &["hosted"]);
    base["basis_only"] = json!(true);
    batch.push(base);
    batch.push(json!({"kind":"compile","deps":[]}));
    assert_eq!(stages(batch, 2, true), (Some(1), Some(2)));
}

#[test]
fn original_stage_is_preserved_when_reordering_is_ineligible() {
    let mut batch = hosted(60);
    assert_eq!(stages(batch.clone(), 2, false), (Some(2), None));
    batch.push(json!({"kind":"compile","deps":[]}));
    assert_eq!(stages(batch.clone(), 0, true), (None, Some(2)));
    batch[0]["deps"] = json!(["batch1_3"]);
    assert_eq!(stages(batch.clone(), 2, true), (Some(2), None));
    batch[0].as_object_mut().unwrap().remove("deps");
    assert_eq!(stages(batch, 2, true), (Some(2), None));
}

#[test]
fn comparison_width_is_per_backend() {
    let mut batch = hosted(60);
    batch.push(json!({"kind":"compile","deps":[]}));
    batch[0]["backend"] = json!("single");
    assert_eq!(stages(batch, 2, true), (Some(1), Some(2)));
}

#[test]
fn repeated_strict_groups_and_basis_only_records_do_not_create_a_second_comparison() {
    let mut batch = hosted(60);
    let mut extra = audit("D5.Port", &["strict"]);
    extra["basis"] = json!(["X"]);
    extra["basis_only"] = json!(true);
    batch.push(extra);
    assert_eq!(stages(batch, 2, true), (Some(1), Some(2)));
}

#[test]
fn finite_allowance_is_positive_and_capped() {
    for n in [0.5_f64, 1.0, 7200.0] {
        assert!(policy::admitted_allowance(n.to_bits()));
    }
    for n in [
        0.0_f64,
        -0.0,
        -1.0,
        7200.0_f64.next_up(),
        f64::INFINITY,
        f64::NAN,
    ] {
        assert!(!policy::admitted_allowance(n.to_bits()));
    }
}

fn compiled_strict(empty: usize, based: usize) -> Vec<serde_json::Value> {
    let mut rows = vec![json!({"kind":"compile","deps":[]})];
    for i in 0..based + empty {
        let mut row = audit(&format!("D5.C{i}"), &["strict"]);
        if i < based {
            row["basis"] = json!([format!("D5.Base{}", i % 2)]);
        }
        rows.push(row);
    }
    rows
}

#[test]
fn compiled_strict_groups_cross_the_threshold_separately_and_empty_basis_wins() {
    for (empty, based, expected) in [
        (31, 0, None),
        (32, 0, Some(2)),
        (33, 0, Some(2)),
        (0, 31, None),
        (0, 32, Some(1)),
        (0, 60, Some(1)),
        (31, 31, None),
        (31, 32, Some(1)),
        (32, 33, Some(2)),
    ] {
        assert_eq!(
            stages(compiled_strict(empty, based), 0, false),
            (expected, None),
            "{empty} empty, {based} nonempty"
        );
    }
}

#[test]
fn only_distinct_direct_strict_modules_on_one_backend_count() {
    let mut rows = compiled_strict(31, 0);
    rows[1]["owners"] = json!(["D5.C0", "D5.Imported"]);
    rows.push(rows[1].clone());
    let mut base = audit("D5.Base", &["strict"]);
    base["basis_only"] = json!(true);
    let mut other = audit("D5.Other", &["strict"]);
    other["backend"] = json!("reference");
    rows.extend([
        base,
        other,
        audit("D5.Pair", &["strict", "hosted"]),
        audit("D5.Hosted", &["hosted"]),
        audit("D5.Repeated", &["strict", "strict"]),
    ]);
    assert_eq!(stages(rows.clone(), 0, false), (None, None));
    rows.push(audit("D5.Last", &["strict"]));
    assert_eq!(stages(rows, 0, false), (Some(2), None));
}

#[test]
fn compile_promotion_requires_independence_and_a_zero_share_stage() {
    let mut rows = compiled_strict(32, 0);
    rows[1]["deps"] = json!(["batch0_0"]);
    assert_eq!(stages(rows.clone(), 0, true), (Some(2), Some(2)));
    assert_eq!(stages(rows.clone(), 1, true), (Some(1), Some(2)));
    assert_eq!(stages(rows.clone(), 2, true), (Some(1), Some(2)));
    assert_eq!(stages(compiled_strict(0, 32), 2, false), (Some(2), None));
    rows[1]["deps"] = json!(["batch1_3"]);
    assert_eq!(stages(rows.clone(), 0, true), (None, None));
    rows[1].as_object_mut().unwrap().remove("deps");
    assert_eq!(stages(rows.clone(), 0, true), (None, None));
    rows[1]["deps"] = json!([]);
    rows.remove(0);
    assert_eq!(stages(rows, 0, true), (None, Some(2)));
}

#[test]
fn compile_promotion_leaves_earlier_waves_deferred_work_and_large_peers_alone() {
    let mut tail = compiled_strict(0, 32);
    for root in ["Reg", "D5"] {
        let mut row = audit(&format!("{root}.Tail"), &["strict", "hosted"]);
        let owners: Vec<_> = (0..32).map(|i| format!("{root}.Owner{i}")).collect();
        row["owners"] = json!(owners);
        tail.push(row);
    }
    let mut units = serde_json::Map::new();
    let mut group = |rows: Vec<serde_json::Value>| {
        rows.into_iter()
            .map(|row| {
                let key = format!("unit{}", units.len());
                units.insert(key.clone(), row);
                key
            })
            .collect::<Vec<_>>()
    };
    let waves = vec![
        vec![],
        vec![group(compiled_strict(32, 0))],
        vec![
            group(compiled_strict(32, 0)),
            group(hosted(64)),
            group(tail),
        ],
    ];
    let dag = serde_json::from_str(&json!({"units":units}).to_string()).unwrap();
    let assigned = allocate(dag, 100.0, waves, |request| {
        assert_eq!(request.waves[2][0].stage, 0);
        assert_eq!(request.waves[2][1].stage, 2);
        assert!(request.waves[2][2].tail_weight > 0);
        decode_shares(
            br#"{
                "1-0":{"seconds":10,"stage":0,"deferred":false},
                "2-0":{"seconds":20,"stage":0,"deferred":false},
                "2-1":{"seconds":30,"stage":2,"deferred":false},
                "2-2":{"seconds":40,"stage":0,"deferred":true}
            }"#,
        )
    })
    .unwrap();
    let observed: Vec<_> = assigned
        .iter()
        .map(|(id, row)| (id.as_str(), row.seconds, row.audit_stage, row.deferred))
        .collect();
    assert_eq!(
        observed,
        [
            ("1-0", 10, None, false),
            ("2-0", 20, Some(2), false),
            ("2-1", 30, Some(2), false),
            ("2-2", 40, None, true),
        ]
    );
}
