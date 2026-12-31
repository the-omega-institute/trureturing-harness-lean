//! Select Report shards backed by a complete physical compiler shard.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    spec fn owns_report(target: (bool, bool)) -> bool {
        target.0 && target.1
    }

    spec fn same_digest(receipt: Option<&[u8]>, physical: &[u8]) -> bool {
        match receipt {
            Some(digest) => digest@ == physical@,
            None => false,
        }
    }
}

// Flags record Report input presence and requested ownership, respectively.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    forall|j: usize| (#[trigger] result.0@.contains(j)) <==>
        (j < targets.len() && targets@[j as int].0),
    forall|j: int| 0 <= j < result.0.len() ==> (#[trigger] result.0@[j]) < targets.len(),
    result.1 <==> (exists|j: int| 0 <= j < targets.len() && owns_report(#[trigger] targets@[j])),
))]
fn report_members(targets: &[(bool, bool)]) -> (Vec<usize>, bool) {
    let mut members = Vec::new();
    let mut overlap = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= targets.len(),
            forall|j: usize| (#[trigger] members@.contains(j)) <==>
                (j < i && targets@[j as int].0),
            forall|j: int| 0 <= j < members.len() ==> (#[trigger] members@[j]) < i,
            overlap <==> (exists|j: int| 0 <= j < i && owns_report(#[trigger] targets@[j])),
        decreases targets.len() - i,
    ))]
    while i < targets.len() {
        let (report_inputs, owned) = targets[i];
        if report_inputs {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: usize| (#[trigger] members@.push(i).contains(j)) <==>
                    (j <= i && targets@[j as int].0) by {
                    vstd::seq_lib::lemma_seq_contains_after_push(members@, i, j);
                }
            }
            members.push(i);
            overlap = overlap || owned;
        }
        i += 1;
    }
    (members, overlap)
}

#[cfg_attr(verus_keep_ghost, verus_spec(paired =>
    requires targets.len() == receipts.len(),
    ensures paired <==> (
        (exists|j: int| 0 <= j < targets.len() && owns_report(#[trigger] targets@[j]))
        && (forall|j: int| 0 <= j < receipts.len() ==> same_digest(#[trigger] receipts@[j], physical))
    ),
))]
fn paired_receipts(targets: &[(bool, bool)], receipts: &[Option<&[u8]>], physical: &[u8]) -> bool {
    let mut observations: Vec<(bool, bool)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant targets.len() == receipts.len(), i <= targets.len(), observations.len() == i,
            forall|j: int| 0 <= j < i ==>
                (#[trigger] observations@[j].0) == owns_report(targets@[j]),
            forall|j: int| 0 <= j < i ==>
                (#[trigger] observations@[j].1) == same_digest(receipts@[j], physical),
        decreases targets.len() - i,
    ))]
    while i < targets.len() {
        let (report_inputs, owned) = targets[i];
        let matches = match receipts[i] {
            Some(digest) => crate::inspector_rows::equal_bytes(digest, physical),
            None => false,
        };
        observations.push((report_inputs && owned, matches));
        i += 1;
    }
    let observations = observations.as_slice();
    let paired = crate::archives::paired_shard(observations);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| 0 <= j < targets.len() implies
            owns_report(#[trigger] targets@[j]) == observations@[j].0 by {}
        assert forall|j: int| 0 <= j < receipts.len() implies
            same_digest(#[trigger] receipts@[j], physical) == observations@[j].1 by {}
        assert((exists|j: int| 0 <= j < observations.len() && #[trigger] observations@[j].0)
            <==> (exists|j: int| 0 <= j < targets.len() && owns_report(#[trigger] targets@[j])));
        assert((forall|j: int| 0 <= j < observations.len() ==> #[trigger] observations@[j].1)
            <==> (forall|j: int| 0 <= j < receipts.len() ==> same_digest(#[trigger] receipts@[j], physical)));
    }
    paired
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::paired;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{paired_receipts, report_members};
    use serde_json::{json, Value};
    use std::{collections::BTreeSet, error::Error};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    fn member_names(members: &Value) -> Result<Vec<&str>> {
        match members {
            Value::Array(names) => names
                .iter()
                .map(|name| {
                    name.as_str()
                        .ok_or_else(|| "invalid compiler member name".into())
                })
                .collect(),
            Value::Object(names) => Ok(names.keys().map(String::as_str).collect()),
            _ => Err("invalid physical compiler members".into()),
        }
    }

    pub(crate) fn paired(
        mathlib: Value,
        targets: Value,
        physical: Value,
        owned: Value,
        available: Value,
    ) -> Result<Value> {
        let targets = targets.as_object().ok_or("invalid Report targets")?;
        let physical = physical
            .as_array()
            .ok_or("invalid physical compiler rows")?;
        let owned = owned
            .as_array()
            .ok_or("invalid Report owner names")?
            .iter()
            .map(|name| name.as_str().ok_or("invalid Report owner name"))
            .collect::<std::result::Result<BTreeSet<_>, _>>()?;
        let available = available
            .as_object()
            .ok_or("invalid compiler availability")?;

        let mut rows = Vec::new();
        for pair in physical {
            let [group, row] = pair
                .as_array()
                .ok_or("invalid physical compiler row")?
                .as_slice()
            else {
                return Err("invalid physical compiler row".into());
            };
            let group = group.as_str().ok_or("invalid physical compiler group")?;
            let members = member_names(&row["members"])?;
            let flags = members
                .iter()
                .map(|&name| {
                    let target = targets
                        .get(name)
                        .and_then(Value::as_object)
                        .ok_or_else(|| format!("missing or invalid Report target for {name}"))?;
                    Ok((target.contains_key("report_inputs"), owned.contains(name)))
                })
                .collect::<Result<Vec<_>>>()?;
            let (report, overlap) = report_members(&flags);
            if !overlap {
                continue;
            }

            let sha256 = row["sha256"]
                .as_str()
                .ok_or("missing physical compiler digest")?;
            let receipts: Vec<_> = members
                .iter()
                .map(|&name| {
                    available
                        .get(name)
                        .and_then(Value::as_str)
                        .map(str::as_bytes)
                })
                .collect();
            if !paired_receipts(&flags, &receipts, sha256.as_bytes()) {
                continue;
            }

            let key = row["key"].as_str().ok_or("missing physical compiler key")?;
            let names: BTreeSet<_> = report.into_iter().map(|i| members[i]).collect();
            let inputs: Vec<_> = names
                .into_iter()
                .map(|name| (name, &targets[name]["key"]))
                .collect();
            let report_row = crate::inputs::shard_row(json!([mathlib, key, inputs]))?;
            rows.push(json!([group, report_row]));
        }
        Ok(Value::Array(rows))
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::paired;
    use serde_json::{json, Value};

    #[test]
    fn retains_all_report_members_and_physical_group_order() {
        let targets = json!({
            "D5.A": {"key": "a".repeat(64), "report_inputs": []},
            "D5.B": {"key": "b".repeat(64), "report_inputs": null},
            "Reg.Claim": {},
        });
        let physical = json!([
            ["Z", {"key": "z.tar.gz", "sha256": "digest", "members": ["D5.B", "Reg.Claim", "D5.A", "D5.B"]}],
            ["skip", {"members": ["Reg.Claim"]}],
            ["A", {"key": "a.tar.gz", "sha256": "digest", "members": {"Reg.Claim": null, "D5.B": {}, "D5.A": []}}],
        ]);
        let available = json!({"D5.A": "digest", "D5.B": "digest", "Reg.Claim": "digest"});
        let result = paired(
            json!("mathlib"),
            targets,
            physical,
            json!(["D5.A"]),
            available,
        )
        .unwrap();
        let fingerprint = "c14cbc88bc01da56190470dc0eceb2db389789bf642203592daca2784a0d323f";
        assert_eq!(
            result,
            json!([
                ["Z", {"key": "z.tar.gz-report", "asset": "z.tar.gz-report", "artifact_kind": "report",
                    "members": ["D5.A", "D5.B"], "fingerprint": fingerprint}],
                ["A", {"key": "a.tar.gz-report", "asset": "a.tar.gz-report", "artifact_kind": "report",
                    "members": ["D5.A", "D5.B"], "fingerprint": fingerprint}],
            ])
        );
    }

    #[test]
    fn skips_without_a_report_owner_and_checks_every_physical_digest_on_overlap() {
        let targets =
            json!({"D5.A": {"report_inputs": []}, "D5.B": {"report_inputs": []}, "Reg.Claim": {}});
        let excluded = json!([["group", {"members": ["D5.A", "Reg.Claim"]}]]);
        assert_eq!(
            paired(
                Value::Null,
                targets.clone(),
                excluded,
                json!(["Reg.Claim"]),
                json!({})
            )
            .unwrap(),
            json!([])
        );

        let physical =
            json!([["group", {"members": ["D5.A", "Reg.Claim", "D5.B"], "sha256": "digest"}]]);
        for available in [
            json!({"D5.A": "digest", "D5.B": "digest"}),
            json!({"D5.A": "digest", "D5.B": "digest", "Reg.Claim": null}),
            json!({"D5.A": "digest", "D5.B": "digest", "Reg.Claim": "stale"}),
            json!({"D5.A": "digest", "D5.B": "stale", "Reg.Claim": "digest"}),
        ] {
            assert_eq!(
                paired(
                    Value::Null,
                    targets.clone(),
                    physical.clone(),
                    json!(["D5.A"]),
                    available
                )
                .unwrap(),
                json!([])
            );
        }
        let available = json!({"D5.A": "digest", "D5.B": "digest", "Reg.Claim": "digest"});
        assert!(paired(
            json!("mathlib"),
            targets,
            physical,
            json!(["D5.A"]),
            available
        )
        .is_err());
    }

    #[test]
    fn requires_a_target_for_every_physical_member_before_checking_ownership() {
        let physical = json!([["group", {"members": {"unknown": null}}]]);
        let error = paired(Value::Null, json!({}), physical, json!([]), json!({})).unwrap_err();
        assert!(error.to_string().contains("unknown"));
    }
}
