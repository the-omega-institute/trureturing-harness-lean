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
