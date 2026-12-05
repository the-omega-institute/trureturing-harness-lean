#[cfg(verus_keep_ghost)]
use crate::policy::{admits_lane, admits_mathlib, admits_member, lane_shards};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
fn fixture_expectations(lanes: &Vec<u64>)
    requires lanes@ == seq![4u64, 9u64],
{
    let case_1 = admits_lane(0, 2, true, true, true, true, true);
    assert(case_1);
    let case_2 = admits_lane(0, 2, true, true, false, true, true);
    assert(!case_2);
    let case_3 = admits_lane(2, 2, true, true, true, true, true);
    assert(!case_3);

    let chosen = lane_shards(lanes, 1);
    assert(chosen matches Some(shards) && *shards == 9);
    let absent = lane_shards(lanes, 2);
    assert(absent is None);

    let case_4 = admits_mathlib(true, true);
    assert(case_4);
    let case_5 = admits_mathlib(true, false);
    assert(!case_5);
    let case_6 = admits_member(true, true);
    assert(case_6);
    let case_7 = admits_member(false, true);
    assert(!case_7);
    let case_8 = admits_member(true, false);
    assert(!case_8);
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use serde_json::{json, Value};
    use std::process::{Command, Output, Stdio};

    const SOURCE: &str = "1234567890123456789012345678901234567890";

    fn run(arguments: &[&str], value: &Value) -> Output {
        let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-final-report-seed"))
            .args(arguments)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        serde_json::to_writer(child.stdin.take().unwrap(), value).unwrap();
        child.wait_with_output().unwrap()
    }

    fn plan() -> Value {
        json!({
            "kind": "report",
            "schema": "lean-module-shards-v1",
            "source": SOURCE,
            "version": format!("lean-modules-{SOURCE}-report"),
            "compiler_version": format!("lean-modules-{SOURCE}"),
            "lanes": [["first", "second"], [], ["other"]],
            "shards": {
                "first": {"members": ["D5.Z", "D5.A"]},
                "second": {"members": ["D5.A"]},
                "other": {"members": ["D5.Other"]},
            },
        })
    }

    #[test]
    fn exact_lane_and_empty_lane() {
        for (lane, names) in [("0", json!(["D5.A", "D5.Z"])), ("1", json!([]))] {
            let output = run(&["--select", SOURCE, lane], &plan());
            assert!(output.status.success(), "{output:?}");
            assert_eq!(
                serde_json::from_slice::<Value>(&output.stdout).unwrap(),
                names
            );
        }
    }

    #[test]
    fn rejects_a_foreign_plan_or_invalid_lane() {
        for field in ["kind", "schema", "source", "version", "compiler_version"] {
            let mut changed = plan();
            changed[field] = json!("wrong");
            let output = run(&["--select", SOURCE, "0"], &changed);
            assert!(!output.status.success(), "{field}");
            assert!(output.stdout.is_empty());
        }
        for lane in ["-1", "3", "other"] {
            let output = run(&["--select", SOURCE, lane], &plan());
            assert!(!output.status.success(), "{lane}");
            assert!(output.stdout.is_empty());
        }
    }

    #[test]
    fn requires_checkout_mathlib_and_each_requested_input_key() {
        let revision = json!({"revision": SOURCE, "version": "v4.35.0"});
        assert!(run(&["--verify-mathlib"], &json!([revision, revision]))
            .status
            .success());
        let changed = json!({"revision": SOURCE, "version": "v4.34.0"});
        assert!(!run(&["--verify-mathlib"], &json!([revision, changed]))
            .status
            .success());
        for (has_report_inputs, key, accepted) in [
            (true, "current", true),
            (false, "current", false),
            (true, "old", false),
        ] {
            let members = json!([{"planned": key, "current": "current", "has_report_inputs": has_report_inputs}]);
            assert_eq!(
                run(&["--verify-targets"], &members).status.success(),
                accepted
            );
        }
    }
}
