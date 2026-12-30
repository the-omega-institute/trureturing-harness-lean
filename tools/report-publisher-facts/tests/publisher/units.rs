#![cfg(not(verus_keep_ghost))]

use super::cases::{invoke, lines};
use serde_json::{json, Value};
use std::path::Path;

const SELECT: &str = "report-select-units";

pub(super) fn check(install: &Path) {
    let [first, empty, last, cache, sha, fact] =
        ["e", "c", "b", "8", "7", "4"].map(|digit| digit.repeat(64));
    let keys = ["1", "2", "3"].map(|digit| digit.repeat(64));
    let skip = json!(["Reg.Claim", false, null, "unused"]);
    let c = json!(["D5.C", true, keys[2], null]);
    let rows = json!([
        [first, [["D5.B", true, keys[1], null], skip, ["D5.A", true, keys[0], fact]],
            {"cache_id":cache, "sha256":sha, "bytes":u64::MAX}],
        [empty, [skip], {}],
        [last, [c], {"sha256":sha, "bytes":1}]
    ]);
    let request = json!([true, "2".repeat(40), rows]);

    // Identities from the released report-unit-row, with and without fact inputs.
    // Output order follows receipts. Only the archive members are canonicalized.
    let expected = json!([
        [first, {
            "id":"8042c425028630ee0e23cfd3b0d1729a3fb4de2481e0041006f29db22ac07941",
            "compiler_receipt":[cache, sha, u64::MAX],
            "members":["D5.A","D5.B"],
            "facts":{"D5.A":fact},
            "fingerprint":"a51c6c239ac099b13a25f4a951244507ef62959577830ef68352f85cc0f90970"
        }],
        [last, {
            "id":"81ab8a7ba74c848ee94c12f53e4e42f6f109b483aeb4f7c4a2169a7fc68330c8",
            "compiler_receipt":[last, sha, 1],
            "members":["D5.C"],
            "fingerprint":"a0555959a3ca937d870d4b4ef9fc77cadd3e098fab260450571382ac6829255a"
        }]
    ]);
    let check = |input: &Value, result: &Value| {
        let output = lines(install, SELECT, input.to_string().as_bytes());
        assert_eq!(output.as_slice(), std::slice::from_ref(result));
    };
    let refuse = |input: &str| {
        let out = invoke(install, SELECT, input.as_bytes());
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(out.stdout.is_empty() && !out.stderr.is_empty());
    };
    check(&request, &expected);
    let mut unbound = request.clone();
    unbound[0] = json!(false);
    for row in unbound[2].as_array_mut().unwrap() {
        row[2] = Value::Null;
    }
    check(
        &unbound,
        &json!([
            [first, ["D5.B","D5.A"], {"D5.A":fact}],
            [last, ["D5.C"], null]
        ]),
    );
    for flag in [true, false] {
        check(&json!([flag, "2".repeat(40), []]), &json!([]));
        let mut absent = unbound.clone();
        absent[0] = json!(flag);
        absent[2] = json!([[empty, [skip], null]]);
        check(&absent, &json!([]));
        absent[2][0][1][0] = Value::Null;
        refuse(&absent.to_string());
    }
    // Even a late invalid row must leave the output completely empty.
    for (pointer, bad) in [
        ("/2/2/0", json!(first)),
        ("/2/2/1", json!([c, c])),
        ("/2/2/2", json!({"cache_id":null,"sha256":sha,"bytes":1})),
        ("/2/2/2", json!({"sha256":sha})),
        ("/2/2/2", json!({"bytes":1})),
        ("/2/2/2/bytes", json!(0)),
        ("/2/2/2/bytes", json!(-1)),
        ("/2/2/2/bytes", json!(true)),
        ("/2/2/2/bytes", json!(1.0)),
        ("/2/2/2/sha256", json!("xyz")),
        ("/2/2/1/0/2", Value::Null),
        ("/2/0/1/2/3", json!("bad")),
    ] {
        let mut invalid = request.clone();
        *invalid.pointer_mut(pointer).unwrap() = bad;
        refuse(&invalid.to_string());
    }
    unbound[2][2][2] = request[2][2][2].clone();
    refuse(&unbound.to_string());
    let valid = request.to_string();
    refuse(&valid.replace(&u64::MAX.to_string(), "18446744073709551616"));
    refuse(&(valid + " []"));
    check(&request, &expected);
}
