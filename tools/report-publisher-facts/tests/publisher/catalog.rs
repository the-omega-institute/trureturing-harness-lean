#![cfg(not(verus_keep_ghost))]

use super::cases::{invoke, lines};
use serde_json::{json, Value};
use std::path::Path;

const MERGE: &str = "report-merge-catalog";

pub(super) fn check(install: &Path) {
    let [source, mathlib, prior, older] = ["1", "2", "9", "3"].map(|s| s.repeat(40));
    let [ka, kb, kc, kab] = &["f", "c", "d", "b"].map(|s| s.repeat(64));
    let [x, y, z, fact, stale] = ["1", "2", "3", "4", "5"].map(|s| s.repeat(64));
    let targets = json!({"A":[x,true],"B":[y,true],"C":[z,true],"Internal":[null,false]});
    let keys = json!({"A":x,"B":y,"C":z});
    let facts = json!({"A":fact});

    // Use the installed row producer, including its legacy identity without facts.
    let receipt = json!(["8".repeat(64), "7".repeat(64), u64::MAX]);
    let row = |key: &str, members: Value, inputs: Value| {
        let request = json!(["report-unit-row", [key, receipt, mathlib, members, inputs]]);
        let mut rows = lines(
            install,
            "report-archive-checks",
            request.to_string().as_bytes(),
        );
        assert_eq!(rows.len(), 1);
        let row = rows.pop().unwrap();
        assert!(row["id"].is_string());
        row
    };
    let a = row(ka, json!([["A", x]]), Value::Null);
    let b = row(kb, json!([["B", y]]), Value::Null);
    let c = row(kc, json!([["C", z]]), Value::Null);
    let ab = row(kab, json!([["A", x], ["B", y]]), facts.clone());
    let upgraded = row(ka, json!([["A", x]]), facts.clone());
    let present = json!([a["id"], b["id"], c["id"], ab["id"], upgraded["id"]]);

    let check = |request: &Value, expected: &Value| {
        let out = invoke(install, MERGE, request.to_string().as_bytes());
        assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
        let wire = String::from_utf8(out.stdout).unwrap();
        assert_eq!(&serde_json::from_str::<Value>(&wire).unwrap(), expected);
        wire
    };
    let reject = |input: &str| {
        let out = invoke(install, MERGE, input.as_bytes());
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(out.stdout.is_empty());
    };
    // Object equality loses insertion order. These unit keys occur only as field names.
    let ordered = |wire: String, first: &str, second: &str| {
        assert!(wire.find(first).unwrap() < wire.find(second).unwrap());
    };
    let empty = json!({"schema":"lean-report-catalog-v1","source":source,"mathlib":mathlib,
                       "units":{},"keys":{}});
    let start = json!([source, mathlib, [], targets, null, [], {}, {}, []]);
    check(&start, &empty);

    // Sparse native rows remain catalogued. Only live rows supersede raw coverage.
    let mut current = start.clone();
    current[2] = json!([[ka, a], [kb, b]]);
    let mut native = empty.clone();
    native["units"] = json!({(ka):a,(kb):b});
    native["keys"] = json!({"A":x,"B":y});
    ordered(check(&current, &native), ka, kb);
    current[4] = json!([native["keys"], [[prior, [[kab, ab]]]]]);
    current[5] = json!([a["id"], ab["id"]]);
    let mut overlap = native.clone();
    overlap["inherited"] = json!([[prior, {(kab):ab}]]);
    check(&current, &overlap);
    current[5] = present.clone();
    check(&current, &native);
    current[6] = facts.clone();
    check(&current, &overlap);
    current[6] = json!({"A":stale});
    check(&current, &native);

    // The same key cannot replace an existing native row, even for a fresh fact.
    current[4] = json!([native["keys"], [[source, [[ka, upgraded]]]]]);
    current[6] = facts.clone();
    current[7] = json!({(ka):["A"]});
    overlap["inherited"] = json!([[source,{(ka):upgraded}]]);
    check(&current, &overlap);
    current[2] = json!([[ka, upgraded], [kb, b]]);
    current[4] = json!([native["keys"], [[prior, [[kab, ab]]]]]);
    let mut live = native.clone();
    live["units"][ka.as_str()] = upgraded.clone();
    check(&current, &live);

    // Confirmed upgrades win before the previous native and inherited groups.
    // Keep separate groups even when an upgrade shares the previous origin.
    let mut history = start.clone();
    history[4] = json!([keys, [[prior, [[ka, a], [kb, b]]], [older, [[kc, c]]]]]);
    history[5] = present.clone();
    history[6] = facts.clone();
    history[8] = json!([[prior, [[ka, upgraded]]]]);
    let mut retained = empty.clone();
    retained["keys"] = keys.clone();
    retained["inherited"] = json!([[prior,{(ka):upgraded}],[prior,{(kb):b}],[older,{(kc):c}]]);
    check(&history, &retained);
    history[4][0]["A"] = json!(stale);
    check(&history, &retained);
    history[4][0]["A"] = json!(x);
    history[5] = json!([a["id"], b["id"], c["id"]]);
    retained["inherited"] = json!([[prior,{(ka):a,(kb):b}],[older,{(kc):c}]]);
    ordered(check(&history, &retained), ka, kb);

    // Recover a missing native receipt only for the exact current report plan.
    let mut retry = start.clone();
    retry[2] = json!([[kc, c]]);
    retry[4] = json!([native["keys"], [[source, [[kab, ab]]]]]);
    retry[5] = present.clone();
    retry[7] = json!({(kab):["B","Internal","A"]});
    let mut recovered = empty.clone();
    recovered["keys"] = keys.clone();
    recovered["units"] = json!({(kc):c,(kab):ab});
    ordered(check(&retry, &recovered), kc, kab);
    recovered["units"] = json!({(kc):c});
    recovered["inherited"] = json!([[source,{(kab):ab}]]);
    retry[3]["Internal"] = json!([stale, true]);
    check(&retry, &recovered);
    retry[7] = json!({});
    check(&retry, &recovered);
    retry[7] = json!({(kab):["A","B"]});
    retry[4][1][0][0] = json!(prior);
    recovered["inherited"][0][0] = json!(prior);
    check(&retry, &recovered);

    // One changed or absent sibling disqualifies the whole unit before validation.
    let carry = |rows: Value| {
        json!([
            source,
            mathlib,
            [],
            targets,
            [keys, [[prior, rows]]],
            present,
            {},
            {},
            []
        ])
    };
    let valid = carry(json!([[kab, ab]]));
    let mut corrupt = ab.clone();
    corrupt["compiler_receipt"][2] = json!(0);
    let mut broken = carry(json!([[kab, corrupt]]));
    reject(&broken.to_string());
    for mut skipped in [valid.clone(), broken.clone()] {
        skipped[3]["B"] = json!([stale, true]);
        check(&skipped, &empty);
        skipped[3]["B"] = json!([null, false]);
        check(&skipped, &empty);
        skipped[3].as_object_mut().unwrap().remove("B");
        check(&skipped, &empty);
    }
    // The first stale member excludes even a row with an unreadable suffix.
    let mut stale_first = valid.clone();
    stale_first[4][0] = json!({"A": stale});
    stale_first[4][1][0][1][0][1]["facts"] = json!([]);
    check(&stale_first, &empty);
    let mut unbound = valid.clone();
    unbound[4][0] = json!({"A": x});
    reject(&unbound.to_string());
    stale_first[4][0] = keys.clone();
    reject(&stale_first.to_string());
    broken[5] = json!([]);
    check(&broken, &empty);
    broken[5] = present.clone();
    broken[2] = json!([[ka, a], [kb, b]]);
    check(&broken, &native);

    // Recompute raw and fact coverage after every row, including within one group.
    let mut covered = carry(json!([[kab, ab], [kb, b], [ka, upgraded]]));
    covered[6] = facts.clone();
    let mut whole = empty.clone();
    whole["keys"] = native["keys"].clone();
    whole["inherited"] = json!([[prior,{(kab):ab}]]);
    check(&covered, &whole);

    // A useful row must reproduce its complete identity on either input path.
    let mut invalid = a.clone();
    invalid["facts"] = json!({});
    let mut changed = ab.clone();
    changed["compiler_receipt"][2] = json!(1);
    for pair in [json!([ka, ab]), json!([ka, invalid]), json!([kab, changed])] {
        let mut bad = carry(json!([pair]));
        reject(&bad.to_string());
        bad[8] = json!([[prior, [pair]]]);
        bad[4] = Value::Null;
        reject(&bad.to_string());
    }
    let mut rebound = valid.clone();
    rebound[3]["B"][0] = json!(stale);
    rebound[4][0]["B"] = json!(stale);
    reject(&rebound.to_string());
    reject(
        &valid
            .to_string()
            .replace(&u64::MAX.to_string(), &(1u128 << 64).to_string()),
    );
    reject(&format!("{start}\n{start}"));
    check(&valid, &whole);
    discovery(install);
}

fn discovery(install: &Path) {
    const DISCOVER: &str = "report-discover-units";
    let check = |request: &Value, expected: Value| {
        let replies = lines(install, DISCOVER, request.to_string().as_bytes());
        assert_eq!(replies, [expected], "{request}");
    };
    let reject = |input: &str| {
        let out = invoke(install, DISCOVER, input.as_bytes());
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(out.stdout.is_empty());
    };
    let [x, y, z] = ["1", "2", "3"].map(|s| s.repeat(64));
    let [p, q, other] = ["f", "e", "d"].map(|s| s.repeat(64));
    let [first, second, third, fourth, fifth] = ["4", "5", "6", "7", "8"].map(|s| s.repeat(64));
    let recorded = json!({"A":x,"B":y,"C":z,"D":x,"E":y,"Orphan":x});
    let local = json!({"A":x,"C":null,"D":z,"E":y,"Extra":x,"Orphan":x});
    let groups = json!([
        [
            [other, null, ["D", "Unused"]],
            [p, first, ["A", "D"]],
            [q, second, ["A"]]
        ],
        [[q, fourth, ["A", "C"]], [p, third, ["B", "C", "E"]]],
        [[p, fifth, ["B", "E"]]]
    ]);
    let wanted = ["E", "D", "A", "E", "Extra", "Orphan"];
    let mut request = json!([true, wanted, recorded, local, groups, null]);
    let empty = json!({"matches":[],"rows":[]});

    // A stale sibling keeps the row visible for validation. An untouched row
    // neither needs a recorded sibling key nor triggers a checkout.
    check(
        &request,
        json!({"matches":["A"],"rows":[[0,1,null],[0,2,q]]}),
    );
    request[0] = json!(false);
    check(&request, json!({"missing":["B","C"]}));

    // Supplemental input is final, even if an entire match has no usable row.
    request[5] = json!({});
    check(
        &request,
        json!({"matches":["A","E"],"rows":[
            [0,1,null],[0,2,q],[1,0,null],[1,1,null],[2,0,null]
        ]}),
    );
    request[5] = json!({"B":y});
    check(
        &request,
        json!({"matches":["A","E"],"rows":[
            [0,1,null],[0,2,q],[1,0,null],[1,1,null],[2,0,p]
        ]}),
    );
    // Only accepted rows reserve a compiler key. Later archives use their IDs.
    request[5] = json!({"B":y,"C":z});
    check(
        &request,
        json!({"matches":["A","E"],"rows":[
            [0,1,null],[0,2,q],[1,0,fourth],[1,1,p],[2,0,fifth]
        ]}),
    );
    // Checkout can invalidate A and repair D without changing the initial matches.
    request[5] = json!({"A":z,"B":y,"C":z,"D":x});
    check(
        &request,
        json!({"matches":["A","E"],"rows":[
            [0,1,null],[0,2,null],[1,0,null],[1,1,p],[2,0,fifth]
        ]}),
    );

    request[5] = Value::Null;
    request[1] = json!(["D", "Extra", "Orphan"]);
    check(&request, empty.clone());
    request[1] = json!([]);
    check(&request, empty.clone());
    request[1] = json!(["A"]);
    request[4] = json!([[], [[p, first, ["A"]]]]);
    request[0] = json!(true);
    check(&request, empty);
    request[0] = json!(false);
    check(&request, json!({"matches":["A"],"rows":[[1,0,p]]}));

    // The second touched row lacks a recorded key, even though D is stale.
    let unbound = json!([[[q, second, ["A"]], [p, first, ["A", "D", "Unused"]]]]);
    let mut bad = json!([false, ["A"], recorded, {"A":x,"D":z,"Unused":x}, unbound, null]);
    reject(&bad.to_string());
    bad[4] = json!([[[p, first, "A"]]]);
    reject(&bad.to_string());
    bad[4] = json!([[[p, first]]]);
    reject(&bad.to_string());
    reject(r#"[1,[],{},{},[[]],null]"#);
    reject(r#"[false,[],{},{},[[]],[]]"#);
    reject(&format!("{request}\n{request}"));
    check(&request, json!({"matches":["A"],"rows":[[1,0,p]]}));
}
