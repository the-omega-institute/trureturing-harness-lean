//! Exercise the durable owner layout through the installed publisher.
#![cfg(not(verus_keep_ghost))]

use super::cases::invoke;
use serde_json::{json, Value};
use std::path::Path;

const COMMAND: &str = "report-owner-layout";
const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const MATHLIB: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
const VERSION: &str = "v1.2.3";
const INITIAL_DIGEST: &str = "a5fe2861d685c3e4c1533f8cc1246c9906daae458726d6610692b8825894e775";
const RETRY_DIGEST: &str = "b51412d8a27867d4544c5fb86a3340942fc94e853f6f5ab25ec12b6857789024";

fn accept(install: &Path, request: Value) -> Value {
    let output = invoke(install, COMMAND, request.to_string().as_bytes());
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "{request}: {output:?}"
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

fn failure(install: &Path, input: &[u8]) -> String {
    let output = invoke(install, COMMAND, input);
    assert!(
        output.status.code().is_some_and(|code| code != 0) && output.stdout.is_empty(),
        "{input:?}: {output:?}"
    );
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(!stderr.trim().is_empty(), "{input:?}");
    stderr
}

fn reject(install: &Path, request: Value, expected: &str) {
    let stderr = failure(install, request.to_string().as_bytes());
    let diagnostic = stderr
        .trim_end()
        .strip_prefix("report-owner-layout: ")
        .unwrap_or_else(|| stderr.trim_end());
    assert_eq!(diagnostic, expected, "{request}");
}

fn reject_keys(install: &Path, targets: &Value) {
    for (field, value) in [
        ("key", json!("F".repeat(64))),
        ("key", json!("short")),
        ("report_inputs", json!(["Reg.Claim"])),
        ("report_inputs", json!(["D5.B", "Reg.Missing"])),
    ] {
        let mut bad = targets.clone();
        bad["D5.B"][field] = value;
        reject(
            install,
            json!(["keys", bad]),
            "invalid exact report inputs: D5.B",
        );
    }
    let mut bad = targets.clone();
    bad["D5.B"]["report_inputs"] = json!("D5.B");
    failure(install, json!(["keys", bad]).to_string().as_bytes());
    failure(install, br#"["keys",{}] ["keys",{}]"#);
}

fn saved_layouts(install: &Path, targets: &Value, keys: &Value, current: &Value) {
    let check = |layout: &Value| json!(["check", layout, SOURCE, MATHLIB, targets]);
    let reuse = |layout: &Value| json!(["reuse", layout, SOURCE, MATHLIB, targets, VERSION]);
    let agreed = json!(true);
    let pinned = "report group differs from the pinned inputs: D5.A";
    let lanes = "report lanes must assign every group exactly once";
    let header = "invalid report progress source, mathlib or original compiler plan digest";
    let parent = "invalid recorded compiler run or attempt";
    let membership = "invalid report progress group or membership";
    let mut changed = targets.clone();
    changed["D5.A"]["key"] = json!("3".repeat(64));
    reject(
        install,
        json!(["reuse", current, SOURCE, MATHLIB, changed, VERSION]),
        pinned,
    );

    for (field, value, diagnostic) in [
        ("source", json!("f".repeat(40)), header),
        ("mathlib", json!("f".repeat(40)), header),
        ("compiler_plan_digest", json!("f".repeat(63)), header),
        ("compiler_parent", json!(null), parent),
        ("compiler_parent", json!({"run":0,"attempt":2}), parent),
        ("compiler_parent", json!({"run":123,"attempt":true}), parent),
        ("compiler_parent", json!({"run":123,"attempt":2.0}), parent),
        (
            "compiler_parent",
            json!({"run":123,"attempt":2,"other":1}),
            parent,
        ),
        ("lanes", json!([["D5.A", "D5.A"]]), lanes),
        ("lanes", json!([["D5.A"]]), lanes),
        (
            "lanes",
            json!([["D5.A", "D5.B"], []]),
            "invalid report progress groups or worker lanes",
        ),
    ] {
        let mut bad = current.clone();
        bad[field] = value;
        reject(install, check(&bad), diagnostic);
    }

    let mut rescheduled = current.clone();
    rescheduled["lanes"] = json!([["D5.B", "D5.A"]]);
    assert_eq!(accept(install, check(&rescheduled)), agreed);

    let mut bad = current.clone();
    bad["groups"]["D5.B"] = current["groups"]["D5.A"].clone();
    reject(install, check(&bad), pinned);
    bad["groups"]["D5.B"] = json!({"members":{}});
    reject(install, check(&bad), membership);
    bad["groups"] = json!({"D5.A": current["groups"]["D5.A"]});
    bad["lanes"] = json!([["D5.A"]]);
    reject(
        install,
        check(&bad),
        "report groups omit pinned inputs: D5.B",
    );
    bad["groups"] = json!({"D5/A": current["groups"]["D5.A"]});
    bad["lanes"] = json!([["D5/A"]]);
    reject(install, check(&bad), membership);

    // The historical fingerprint covers both members even when they share one archive.
    let fingerprint = "4fa3d06a58892c5afa378053e0aa783cea333b9012e24e53dd25b1b0534b06a5";
    let legacy = json!({
        "schema": "report-progress-v1",
        "source": SOURCE,
        "mathlib": MATHLIB,
        "compiler_plan_digest": INITIAL_DIGEST,
        "compiler_parent": {"run":123,"attempt":2},
        "groups": {
            "D5.A-early-1": {
                "members": keys,
                "fingerprint": fingerprint,
                "asset": format!("early-report-{fingerprint}.tar.gz")
            }
        },
        "lanes": [["D5.A-early-1"]]
    });
    let wrong_fingerprint = "f".repeat(64);
    for (field, value) in [
        ("fingerprint", json!(wrong_fingerprint)),
        (
            "asset",
            json!(format!("early-report-{wrong_fingerprint}.tar.gz")),
        ),
    ] {
        let mut bad = legacy.clone();
        bad["groups"]["D5.A-early-1"][field] = value;
        let diagnostic = "report group differs from its fingerprint or asset: D5.A-early-1";
        reject(install, check(&bad), diagnostic);
        reject(install, reuse(&bad), diagnostic);
    }
    assert_eq!(accept(install, check(&legacy)), agreed);
    let mut extended = legacy.clone();
    extended["mathlib_version"] = (0..130).fold(Value::Null, |value, _| Value::Array(vec![value]));
    extended["groups"]["D5.A-early-1"]["extension"] = extended["mathlib_version"].clone();
    let mut extra = current.clone();
    extra["groups"]["D5.A"]["asset"] = extended["mathlib_version"].clone();
    extra["metadata"] = extended["mathlib_version"].clone();
    let mut annotated = targets.clone();
    annotated["D5.B"]["extra"] = extended["mathlib_version"].clone();
    assert_eq!(
        accept(
            install,
            json!(["reuse", extra, SOURCE, MATHLIB, annotated, VERSION])
        ),
        agreed
    );
    assert_eq!(accept(install, check(&extended)), agreed);
    extended["groups"]["D5.A-early-1"]["fingerprint"] = json!(wrong_fingerprint);
    reject(
        install,
        check(&extended),
        "report group differs from its fingerprint or asset: D5.A-early-1",
    );
    let mut legacy_with_version = legacy;
    legacy_with_version["mathlib_version"] = json!(VERSION);
    reject(
        install,
        reuse(&legacy_with_version),
        "invalid report owner layout",
    );

    let mut wrong_version = current.clone();
    wrong_version["mathlib_version"] = json!("v1.2.4");
    assert_eq!(accept(install, check(&wrong_version)), agreed);
    reject(
        install,
        reuse(&wrong_version),
        "invalid report owner layout",
    );
    wrong_version
        .as_object_mut()
        .unwrap()
        .remove("mathlib_version");
    reject(
        install,
        reuse(&wrong_version),
        "invalid report owner layout",
    );
}

pub(super) fn installed(install: &Path) {
    let [a, b, compiler_a, compiler_b, claim] = ["1", "2", "4", "5", "6"].map(|d| d.repeat(64));
    let targets = json!({
        "D5.A": {"key":a,"compiler_input":compiler_a,"deps":[],"report_inputs":["D5.A"]},
        "D5.B": {"key":b,"compiler_input":compiler_b,"deps":["D5.A"],"report_inputs":["D5.B","Reg.Claim"]},
        "Reg.Claim": {"key":claim,"deps":[]}
    });
    let keys = json!({"D5.A":a,"D5.B":b});
    assert_eq!(accept(install, json!(["keys", targets])), keys);
    assert_eq!(accept(install, json!(["keys", {}])), json!({}));
    reject_keys(install, &targets);

    let compiler = json!({
        "schema":"lean-module-shards-v1",
        "source":SOURCE,
        "kind":"compiler",
        "inherited":{},
        "version":format!("lean-modules-{SOURCE}"),
        "mathlib":MATHLIB,
        "source_only":true,
        "mathlib_version":VERSION,
        "targets":{
            "D5.A":{"key":compiler_a,"deps":[],"shard":"D5.A"},
            "D5.B":{"key":compiler_b,"deps":["D5.A"],"shard":"D5.B"},
            "Reg.Claim":{"key":claim,"deps":[],"shard":"Reg.Claim"}
        },
        "shards":{
            "D5.A":{"members":["D5.A"]},
            "D5.B":{"members":["D5.B"]},
            "Reg.Claim":{"members":["Reg.Claim"]}
        }
    });
    let build =
        |plan: &Value, workers, attempt| json!(["build", plan, targets, workers, 123, attempt]);
    let expected = |digest, attempt, groups: Value, lanes: Value| {
        json!({
            "schema":"report-progress-v1",
            "layout_kind":"compiler-owners",
            "source":SOURCE,
            "mathlib":MATHLIB,
            "mathlib_version":VERSION,
            "compiler_plan_digest":digest,
            "compiler_parent":{"run":123,"attempt":attempt},
            "groups":groups,
            "lanes":lanes
        })
    };
    let current = accept(install, build(&compiler, 2, 2));
    assert_eq!(
        current,
        expected(
            INITIAL_DIGEST,
            2,
            json!({"D5.A":{"members":{"D5.A":a}},"D5.B":{"members":{"D5.B":b}}}),
            json!([["D5.A"], ["D5.B"]]),
        )
    );
    assert_eq!(
        accept(install, json!(["check", current, SOURCE, MATHLIB, targets])),
        json!(true),
    );

    for bad in [Value::Null, json!(42), json!("")] {
        let mut invalid = compiler.clone();
        invalid["mathlib_version"] = bad.clone();
        reject(
            install,
            build(&invalid, 2, 2),
            "missing compiler plan mathlib version",
        );
        let mut saved = current.clone();
        saved["mathlib_version"] = bad.clone();
        reject(
            install,
            json!(["reuse", saved, SOURCE, MATHLIB, targets, bad]),
            "invalid report owner layout",
        );
    }

    let mut many = compiler.clone();
    let mut reports = json!({});
    for i in 0..257 {
        let name = format!("D5.Group{i}");
        reports[&name] =
            json!({"key":a,"compiler_input":compiler_a,"deps":[],"report_inputs":[name]});
        many["targets"][&name] = json!({"key":compiler_a,"deps":[],"shard":name});
        many["shards"][&name] = json!({"members":[name]});
    }
    let full = accept(install, json!(["build", many, reports, 256, 123, 1]));
    assert_eq!(full["lanes"].as_array().unwrap().len(), 256);
    assert_eq!(
        accept(
            install,
            json!(["reuse", full, SOURCE, MATHLIB, reports, VERSION])
        ),
        json!(true),
    );
    reject(
        install,
        json!(["build", many, reports, 257, 123, 1]),
        "invalid report owner name or worker count",
    );

    let mut retry = compiler.clone();
    retry["shards"] = json!({"combined":{"members":["Reg.Claim","D5.B","D5.A"]}});
    for row in retry["targets"].as_object_mut().unwrap().values_mut() {
        row["shard"] = json!("combined");
    }
    retry["compiler_dag"] = json!({"coherent":true,"units":{},"seeds":{
        "owners":{"D5.A":"recovered","D5.B":"recovered","Reg.Claim":"recovered"},
        "rows":{"recovered":{"asset":"completed.tar.gz"}}
    }});
    let fresh = accept(install, build(&retry, 2, 3));
    assert_eq!(
        fresh,
        expected(
            RETRY_DIGEST,
            3,
            json!({"combined":{"members":keys}}),
            json!([["combined"]]),
        )
    );
    assert_eq!(
        accept(
            install,
            json!([
                "reuse",
                current,
                fresh["source"],
                fresh["mathlib"],
                targets,
                fresh["mathlib_version"]
            ]),
        ),
        json!(true),
    );
    saved_layouts(install, &targets, &keys, &current);

    let mut bad_name = retry.clone();
    bad_name["shards"] = json!({"bad/name":{"members":["D5.A","D5.B"]}});
    for name in ["D5.A", "D5.B"] {
        bad_name["targets"][name]["shard"] = json!("bad/name");
    }
    reject(
        install,
        build(&bad_name, 2, 3),
        "invalid report owner name or worker count",
    );

    let mut wrong_owner = retry.clone();
    wrong_owner["targets"]["D5.B"]["shard"] = json!("D5.B");
    reject(
        install,
        build(&wrong_owner, 2, 3),
        "compiler owner differs from its target",
    );
    wrong_owner["shards"] = json!({"combined":{"members":["Reg.Claim","D5.A"]}});
    reject(
        install,
        build(&wrong_owner, 2, 3),
        "compiler owners omit report targets",
    );

    let compiler_only = json!({"Reg.Claim":targets["Reg.Claim"]});
    let mut empty_plan = compiler;
    empty_plan["targets"] = json!({"Reg.Claim":empty_plan["targets"]["Reg.Claim"]});
    empty_plan["shards"] = json!({"Reg.Claim":empty_plan["shards"]["Reg.Claim"]});
    let empty = accept(
        install,
        json!(["build", empty_plan, compiler_only, 0, 123, 2]),
    );
    assert_eq!(
        empty,
        expected(
            "8de0d3e680fe462bc05324d099aaa21502eff46ae11433d9b9a2a6e90f58be3c",
            2,
            json!({}),
            json!([]),
        ),
    );
    assert_eq!(
        accept(
            install,
            json!(["reuse", empty, SOURCE, MATHLIB, compiler_only, VERSION])
        ),
        json!(true),
    );
}
