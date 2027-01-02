#![cfg(not(verus_keep_ghost))]
use super::super::reuse::{Names, Result};
use super::{Builder, Inspection, Plan};
use serde_json::{json, Value};
use std::collections::BTreeMap;

fn names(values: &[&str]) -> Names {
    values.iter().map(|n| (*n).to_owned()).collect()
}

#[derive(Default)]
struct Inspector {
    preparations: Vec<(Names, usize)>,
    installs: Vec<(Names, Names)>,
    inspections: Vec<(Names, Names)>,
    evictions: BTreeMap<usize, &'static str>,
    outdated: Names,
    fail: Option<&'static str>,
}

impl Builder for Inspector {
    fn prepare(&mut self, dependencies: &Names, reports: usize) -> Result<()> {
        self.preparations.push((dependencies.clone(), reports));
        if self.fail == Some("prepare") {
            return Err("prepare".into());
        }
        Ok(())
    }

    fn install(
        &mut self,
        available: &Value,
        dependencies: &Names,
        reports: &Names,
    ) -> Result<Option<String>> {
        self.installs.push((dependencies.clone(), reports.clone()));
        if dependencies.iter().any(|d| available.get(d).is_none()) {
            return Err("lost input".into());
        }
        if self.fail == Some("install") {
            return Err("install".into());
        }
        Ok(self
            .evictions
            .get(&self.installs.len())
            .map(|id| (*id).to_owned()))
    }

    fn materialize(&mut self, reports: &Names, inputs: &Names) -> Result<Inspection> {
        self.inspections.push((reports.clone(), inputs.clone()));
        if self.fail == Some("inspect") {
            return Err("inspect".into());
        }
        Ok(if reports.is_disjoint(&self.outdated) {
            Inspection::Built
        } else {
            Inspection::PrebuiltMiss
        })
    }
}

fn targets() -> Value {
    json!({
        "A": {"report_inputs":["A","A"], "deps":["D"]},
        "B": {"report_inputs":["B","D"], "deps":[]},
        "C": {"report_inputs":["C"], "deps":[]},
        "D": {"report_inputs":["D"], "deps":["A"]},
        "Unrelated": {"deps":["Unknown"]}
    })
}

#[test]
fn prepares_the_closed_union_once_but_inspects_only_direct_inputs() -> Result<()> {
    let targets = targets();
    let plan = Plan::new(&targets)?;
    let mut worker = Inspector::default();
    let mut rows = json!({"A":{}, "B":{}});
    let requested = names(&["A", "B", "C"]);
    assert!(plan
        .generate(&mut rows, &requested, &mut worker)?
        .is_empty());
    assert!(worker.preparations.is_empty());
    rows["D"] = json!({});
    let partial = plan.generate(&mut rows, &requested, &mut worker)?;
    assert_eq!(partial, names(&["A", "B"]));
    assert_eq!(worker.preparations, [(names(&["A", "B", "D"]), 2)]);
    rows["C"] = json!({});
    let single = names(&["A"]);
    assert_eq!(plan.generate(&mut rows, &single, &mut worker)?, single);
    assert_eq!(worker.installs[1], (names(&["A", "D"]), single.clone()));
    assert_eq!(worker.inspections[1], (single.clone(), single));
    assert_eq!(
        plan.generate(&mut rows, &requested, &mut worker)?,
        requested
    );
    assert_eq!(worker.preparations[2], (names(&["A", "B", "C", "D"]), 3));
    Ok(())
}

#[test]
fn evicts_the_whole_cache_id_and_retries_only_unaffected_siblings() -> Result<()> {
    let mut worker = Inspector::default();
    worker.evictions.insert(1, "lost");
    let mut rows =
        json!({"A":{}, "B":{}, "C":{}, "D":{"cache_id":"lost"}, "extra":{"cache_id":"lost"}});
    let plan = targets();
    let plan = Plan::new(&plan)?;
    let all = names(&["A", "B", "C"]);
    let c = names(&["C"]);
    assert_eq!(plan.generate(&mut rows, &all, &mut worker)?, c);
    assert_eq!(rows, json!({"A":{}, "B":{}, "C":{}}));
    assert_eq!(
        worker.installs,
        [(names(&["A", "B", "C", "D"]), all), (c.clone(), c.clone())]
    );
    assert_eq!(worker.inspections, [(c.clone(), c)]);
    Ok(())
}

#[test]
fn unknown_eviction_cannot_remove_a_row_or_retry() -> Result<()> {
    let mut worker = Inspector::default();
    worker.evictions.insert(1, "outside");
    let mut rows = json!({"C":{}, "other":{"cache_id":"outside"}});
    let before = rows.clone();
    let error = Plan::new(&targets())?
        .generate(&mut rows, &names(&["C"]), &mut worker)
        .unwrap_err();
    assert_eq!(error.to_string(), "outside");
    assert_eq!(rows, before);
    assert!(worker.inspections.is_empty());
    assert_eq!(worker.installs.len(), 1);
    Ok(())
}

#[test]
fn a_prebuilt_miss_splits_odd_batches_left_first_and_stops_on_one_report() -> Result<()> {
    let bad = names(&["B"]);
    let mut worker = Inspector {
        outdated: bad.clone(),
        ..Inspector::default()
    };
    let mut rows = json!({"A":{}, "B":{}, "C":{}, "D":{}});
    let all = names(&["A", "B", "C"]);
    let built = Plan::new(&targets())?.generate(&mut rows, &all, &mut worker)?;
    assert_eq!(built, names(&["A", "C"]));
    assert_eq!(
        worker
            .inspections
            .into_iter()
            .map(|(group, _)| group)
            .collect::<Vec<_>>(),
        [all, names(&["A"]), names(&["B", "C"]), bad, names(&["C"])]
    );
    Ok(())
}

#[test]
fn losing_a_shared_input_after_a_split_stops_the_waiting_half() -> Result<()> {
    let mut worker = Inspector::default();
    worker.evictions.insert(2, "lost");
    worker.outdated.insert("A".into());
    let mut rows = json!({"A":{}, "B":{}, "D":{"cache_id":"lost"}});
    let error = Plan::new(&targets())?
        .generate(&mut rows, &names(&["A", "B"]), &mut worker)
        .unwrap_err();
    assert_eq!(error.to_string(), "lost input");
    assert_eq!(worker.installs.len(), 3);
    assert_eq!(worker.inspections.len(), 1);
    assert_eq!(rows, json!({"A":{}, "B":{}}));
    Ok(())
}

#[test]
fn invalid_plans_and_unrecognized_errors_cannot_split_a_batch() -> Result<()> {
    assert!(Plan::new(&json!({"A":{}})).is_err());
    let targets = targets();
    let plan = Plan::new(&targets)?;
    let mut rows = json!({"A":{}, "B":{}, "C":{}, "D":{}});
    for input in ["Unrelated", "Absent"] {
        let mut worker = Inspector::default();
        assert!(plan
            .generate(&mut rows, &names(&[input]), &mut worker)
            .is_err());
        assert!(worker.preparations.is_empty());
    }
    for stage in ["prepare", "install", "inspect"] {
        let mut worker = Inspector {
            fail: Some(stage),
            ..Inspector::default()
        };
        let error = plan
            .generate(&mut rows, &names(&["A", "B"]), &mut worker)
            .unwrap_err();
        assert_eq!(error.to_string(), stage);
        assert_eq!(worker.preparations.len(), 1);
        assert_eq!(worker.installs.len(), usize::from(stage != "prepare"));
        assert_eq!(worker.inspections.len(), usize::from(stage == "inspect"));
    }
    Ok(())
}

#[test]
fn an_eviction_does_not_shift_later_batches_and_the_retry_limit_is_tight() -> Result<()> {
    let mut targets = json!({});
    let mut rows = json!({});
    let mut all = Names::new();
    for index in 0..129 {
        let name = format!("R{index:03}");
        targets[&name] = json!({"deps":[], "report_inputs":[&name]});
        rows[&name] = json!({"cache_id": if index % 64 == 0 { "lost" } else { "available" }});
        all.insert(name);
    }
    let plan = Plan::new(&targets)?;
    let mut worker = Inspector {
        outdated: all.clone(),
        ..Inspector::default()
    };
    assert!(plan.generate(&mut rows, &all, &mut worker)?.is_empty());
    assert_eq!(worker.installs.len(), 127 + 127 + 1);
    assert_eq!(worker.inspections.len(), 127 + 127 + 1);

    let mut worker = Inspector::default();
    worker.evictions.insert(1, "lost");
    let built = plan.generate(&mut rows, &all, &mut worker)?;
    assert_eq!(&all - &built, names(&["R000", "R064", "R128"]));
    assert_eq!(worker.preparations, [(all, 129)]);
    assert_eq!(worker.installs.len(), 3);
    assert_eq!(worker.inspections.len(), 2);
    assert_eq!(worker.inspections[0].0.len(), 63);
    assert!(worker.inspections[0].0.contains("R063"));
    assert_eq!(worker.inspections[1].0.len(), 63);
    assert!(worker.inspections[1].0.contains("R065"));
    Ok(())
}

#[test]
fn a_nested_failure_preserves_only_previous_work_and_successful_retries() {
    use super::{generate_batch, Attempt, Driver};
    use std::collections::BTreeSet;

    struct Script;
    impl Driver<u8, &'static str> for Script {
        fn attempt(
            &mut self,
            batch: &[u8],
        ) -> std::result::Result<Attempt<u8, &'static str>, &'static str> {
            match batch {
                [0, 1, 2, 3, 4, 5, 6, 7] | [4, 5, 6, 7] => Ok(Attempt::PrebuiltMiss),
                [0, 1, 2, 3] => Ok(Attempt::Evicted(BTreeSet::from([2]), "lost")),
                [0, 1, 3] => Ok(Attempt::Built),
                [4, 5] => Err("cancelled"),
                _ => panic!("unexpected retry or attempted work after failure: {batch:?}"),
            }
        }
    }

    let mut built = BTreeSet::from([9]);
    let batch = [0, 1, 2, 3, 4, 5, 6, 7];
    assert_eq!(
        generate_batch(&mut Script, &batch, &mut built),
        Some(Err("cancelled"))
    );
    assert_eq!(built, BTreeSet::from([0, 1, 3, 9]));
}

#[test]
fn the_driver_is_never_started_for_empty_or_oversized_requests() {
    struct NoLaunch;
    impl super::Driver<u8, ()> for NoLaunch {
        fn attempt(&mut self, _: &[u8]) -> std::result::Result<super::Attempt<u8, ()>, ()> {
            panic!("no installation expected")
        }
    }
    let mut built = std::collections::BTreeSet::from([5]);
    assert_eq!(
        super::generate_batch(&mut NoLaunch, &[], &mut built),
        Some(Ok(()))
    );
    assert_eq!(
        super::generate_batch(&mut NoLaunch, &[7; 65], &mut built),
        None
    );
    assert_eq!(built, std::collections::BTreeSet::from([5]));
}
