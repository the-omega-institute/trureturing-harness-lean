//! Compiler selection and early report rows through the installed publisher.
#![cfg(not(verus_keep_ghost))]

use super::cases::invoke;
use serde_json::{json, Value};
use std::path::Path;

const COMMAND: &str = "report-compiler-availability";

fn check(install: &Path, request: &Value, expected: &Value) {
    let out = invoke(install, COMMAND, format!("{request}\n").as_bytes());
    assert!(
        out.status.success() && out.stderr.is_empty(),
        "{request}: {out:?}"
    );
    let line = out
        .stdout
        .strip_suffix(b"\n")
        .unwrap_or_else(|| panic!("{request}: {out:?}"));
    assert!(!line.contains(&b'\n'), "{request}: {out:?}");
    let actual: Value = serde_json::from_slice(line).unwrap();
    assert_eq!(&actual, expected, "{request}");
}

fn reject(install: &Path, request: &Value) {
    let out = invoke(install, COMMAND, format!("{request}\n").as_bytes());
    assert!(
        out.status.code().is_some_and(|code| code != 0) && out.stdout.is_empty(),
        "{request}: {out:?}"
    );
}

fn current(install: &Path) {
    let [a, b, id_a, id_b, sha_a, sha_b] = ["d", "e", "7", "8", "3", "4"].map(|c| c.repeat(64));
    let units =
        json!({(a.as_str()):{"members":["D5.A"]}, (b.as_str()):{"members":["D5.B","Reg.Claim"]}});
    let first = json!({
        "group":"D5.A.part1", "asset":"v1.2.3-D5.A.part1.tar.gz",
        "key":"v1.2.3-D5.A.part1.tar.gz", "fingerprint":"f".repeat(64),
        "version":format!("lean-modules-{}", "1".repeat(40)),
        "members":["D5.A"], "origins":{(a.as_str()):[id_a, sha_a, 10]}
    });
    let mut later = first.clone();
    later["version"] = json!(format!("lean-modules-{}", "2".repeat(40)));
    let mixed = json!({
        "group":"Mixed", "asset":"v1.2.3-Mixed.tar.gz", "key":"v1.2.3-Mixed.tar.gz",
        "version":later["version"], "fingerprint":"c".repeat(64),
        "members":["D5.B","D5.A"], "origins":{(a.as_str()):[id_a, sha_a, 10], (b.as_str()):[id_b, sha_b, 20]}
    });
    let receipts = json!([
        [b, {"members":["D5.B","Reg.Claim"],"cache_id":id_b,"sha256":sha_b,"bytes":20,
             "version":"actions-cache"}],
        [a, {"members":["D5.A"],"cache_id":id_a,"sha256":sha_a,"bytes":10,
             "version":"actions-cache","physical":[first]}]
    ]);
    let mut request = json!([
        "current",
        units,
        [mixed, later, first],
        receipts,
        null,
        null
    ]);
    let readable = json!({"available":[["D5.A",2],["D5.B",0]],"owners":[],"unit_count":0});
    check(install, &request, &readable);

    // Only the persisted split establishes an owner. Readable rows still compete by asset and version.
    request[5] = json!({"D5.A.part1":{
        "asset":first["asset"],"key":first["key"],
        "members":first["members"],"fingerprint":first["fingerprint"],"artifact_kind":"compiler"
    }});
    let selected =
        json!({"available":[["D5.A",2],["D5.B",0]],"owners":[["D5.A.part1",2]],"unit_count":0});
    check(install, &request, &selected);
    for field in ["asset", "key", "members", "fingerprint"] {
        let mut stale = request.clone();
        stale[5]["D5.A.part1"][field] = mixed[field].clone();
        check(install, &stale, &readable);
    }
    let mut both = request.clone();
    both[5]["Mixed"] = json!({
        "asset":mixed["asset"],"key":mixed["key"],
        "members":mixed["members"],"fingerprint":mixed["fingerprint"],"artifact_kind":"compiler"
    });
    check(
        install,
        &both,
        &json!({
            "available":[["D5.A",2],["D5.B",0]],
            "owners":[["D5.A.part1",2],["Mixed",0]],"unit_count":0
        }),
    );
    let mut incomplete = request.clone();
    incomplete[2][0]["origins"] = json!({(a.as_str()):[id_a,sha_a,10]});
    let single = json!({"available":[["D5.A",2]],"owners":[["D5.A.part1",2]],"unit_count":0});
    check(install, &incomplete, &single);
    for (index, wrong) in [(0usize, json!(id_a)), (1, json!(sha_a)), (2, json!(21))] {
        let mut stale = request.clone();
        stale[2][0]["origins"][b.as_str()][index] = wrong;
        check(install, &stale, &single);
    }
    let mut extra = request.clone();
    extra[2][2]["origins"][b.as_str()] = json!([id_b, sha_b, 20]);
    check(
        install,
        &extra,
        &json!({"available":[["D5.A",1],["D5.B",0]],
                 "owners":[["D5.A.part1",1]],"unit_count":0}),
    );
    let mut malformed = request.clone();
    malformed[3][1] = json!([a]);
    reject(install, &malformed);
    check(install, &request, &selected);

    // A mixed shard awaits the rest of B. A's exact cache address can still supply A.
    let mut pending = json!(["current", units, [mixed], [receipts[1]], {}, {}]);
    pending[3][0][1]["physical"] = json!([mixed]);
    let empty = json!({"available":[],"owners":[],"unit_count":0});
    check(install, &pending, &empty);
    let address = json!({"version":"actions-cache","sha256":sha_a,"bytes":10});
    pending[4] = json!({(id_b.as_str()):address});
    check(install, &pending, &empty);
    for (field, wrong) in [
        ("version", json!("other")),
        ("sha256", json!(sha_b)),
        ("bytes", json!(11)),
    ] {
        let mut entry = address.clone();
        entry[field] = wrong;
        pending[4] = json!({(id_a.as_str()):entry});
        check(install, &pending, &empty);
    }
    pending[4] = json!({(id_a.as_str()):address});
    check(
        install,
        &pending,
        &json!({"available":[["D5.A",1]],"owners":[],"unit_count":1}),
    );

    // Cache indices are offset by the full physical inventory, including unselected rows.
    request[4] = json!({(id_a.as_str()):address,(id_b.as_str()):{"version":"actions-cache","sha256":sha_b,"bytes":20}});
    check(
        install,
        &request,
        &json!({
            "available":[["D5.A",2],["D5.B",0],["Reg.Claim",3]],
            "owners":[["D5.A.part1",2]],"unit_count":1
        }),
    );
    request[2] = json!([]);
    request[5] = json!({});
    check(
        install,
        &request,
        &json!({
            "available":[["D5.B",0],["Reg.Claim",0],["D5.A",1]],
            "owners":[],"unit_count":3
        }),
    );
}

fn paired(install: &Path) {
    let mathlib = "b".repeat(40);
    let targets = json!({
        "D5.A":{"key":"1".repeat(64),"report_inputs":["D5.A"]},
        "D5.B":{"key":"2".repeat(64),"report_inputs":["D5.B","Reg.Claim"]},
        "Reg.Claim":{"key":"6".repeat(64)},
        "D5.C":{"key":"3".repeat(64),"report_inputs":[]}
    });
    let sha = "a".repeat(64);
    let physical = json!([
        ["Mixed",{"members":["D5.B","Reg.Claim","D5.A"],"sha256":sha,"key":"v1.2.3-Mixed.tar.gz"}],
        ["D5.C",{"members":["D5.C"],"sha256":"c".repeat(64),"key":"v1.2.3-D5.C.tar.gz"}]
    ]);
    let available = json!({"D5.A":sha,"D5.B":sha,"Reg.Claim":sha,"D5.C":"c".repeat(64)});
    let request = json!([
        "paired",
        mathlib,
        targets,
        physical,
        ["D5.A", "D5.C"],
        available
    ]);
    // Historical report-row identities. Group order follows inventory, members follow report keys by name.
    let mixed = json!(["Mixed",{
        "asset":"v1.2.3-Mixed.tar.gz-report","key":"v1.2.3-Mixed.tar.gz-report",
        "members":["D5.A","D5.B"],"artifact_kind":"report",
        "fingerprint":"4fa3d06a58892c5afa378053e0aa783cea333b9012e24e53dd25b1b0534b06a5"
    }]);
    let c = json!(["D5.C",{
        "asset":"v1.2.3-D5.C.tar.gz-report","key":"v1.2.3-D5.C.tar.gz-report",
        "members":["D5.C"],"artifact_kind":"report",
        "fingerprint":"b6371f19814c4b897dbbb335b1022b6627830d3146780b98e3dad410b27f400f"
    }]);
    let expected = json!([mixed, c]);
    check(install, &request, &expected);
    let historical = json!([
        "report-row",
        [
            mathlib,
            "v1.2.3-Mixed.tar.gz",
            [
                ["D5.A", targets["D5.A"]["key"]],
                ["D5.B", targets["D5.B"]["key"]]
            ]
        ]
    ]);
    assert_eq!(
        super::cases::lines(
            install,
            "report-archive-checks",
            format!("{historical}\n").as_bytes(),
        ),
        vec![expected[0][1].clone()],
    );
    let mut partial = request.clone();
    partial[4] = json!(["Reg.Claim", "D5.C"]);
    check(install, &partial, &json!([c]));
    partial[4] = json!(["D5.A"]);
    partial[5].as_object_mut().unwrap().remove("Reg.Claim");
    check(install, &partial, &json!([]));
    for digest in [Value::Null, json!("9".repeat(64))] {
        partial[5]["Reg.Claim"] = digest;
        check(install, &partial, &json!([]));
    }

    partial[5]["Reg.Claim"] = json!(sha);
    check(install, &partial, &json!([mixed]));

    let mut malformed = request.clone();
    malformed[2]["D5.B"]["key"] = json!("short");
    reject(install, &malformed);
    malformed = request.clone();
    malformed[3][1][1]["members"] = json!(["Unknown"]);
    reject(install, &malformed);
    check(install, &request, &expected);
}

pub(super) fn installed(install: &Path) {
    current(install);
    paired(install);
}
