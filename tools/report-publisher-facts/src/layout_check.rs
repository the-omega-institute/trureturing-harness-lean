//! Validate saved Report ownership and historical early Report layouts.
use crate::{
    inputs::names::valid_name as report_name, inspector_rows::equal_bytes, policy::report_digest,
};
use std::collections::HashMap;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::hash::obeys_key_model, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (actual.len() > 0 && actual@ == expected@),
))]
fn matches_pin(actual: &[u8], expected: &[u8]) -> bool {
    !actual.is_empty() && equal_bytes(actual, expected)
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (schema@ == "report-progress-v1".spec_bytes() && same_source && same_mathlib
        && digest.len() == 64 && forall|i: int| 0 <= i < digest.len() ==>
            (48 <= #[trigger] digest@[i] <= 57 || 97 <= digest@[i] <= 102)),
))]
fn valid_header(schema: &[u8], same_source: bool, same_mathlib: bool, digest: &[u8]) -> bool {
    equal_bytes(schema, "report-progress-v1".as_bytes())
        && same_source
        && same_mathlib
        && report_digest(digest)
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (fields == 2 && run.is_some() && run.unwrap() > 0
        && attempt.is_some() && attempt.unwrap() > 0),
))]
fn valid_parent(fields: usize, run: Option<u64>, attempt: Option<u64>) -> bool {
    fields == 2 && matches!((run, attempt), (Some(run), Some(attempt)) if run > 0 && attempt > 0)
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> crate::inputs::names::valid(vstd::utf8::encode_utf8(name@)) && members > 0,
))]
pub(crate) fn valid_group(name: &str, members: usize) -> bool {
    report_name(name) && members > 0
}

// A successful claim consumes the exact checkout key. A subsequent group
// cannot claim the same member, even if it advertises the same key.
#[cfg_attr(verus_keep_ghost, verus_spec(valid =>
    requires obeys_key_model::<String>(),
    ensures
        remaining@ == old(remaining)@.remove(*name),
        valid <==> (old(remaining)@.dom().contains(*name) && advertised.is_some()
            && advertised.unwrap()@ == vstd::utf8::encode_utf8(old(remaining)@[*name]@)),
))]
fn claim_member(
    remaining: &mut HashMap<String, String>,
    name: &String,
    advertised: Option<&[u8]>,
) -> bool {
    match (remaining.remove(name), advertised) {
        (Some(key), Some(advertised)) => equal_bytes(key.as_str().as_bytes(), advertised),
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(owner => ensures
    owner <==> kind@ == "compiler-owners".spec_bytes(),
))]
pub(crate) fn owner_kind(kind: &[u8]) -> bool {
    equal_bytes(kind, "compiler-owners".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (kind@ == "compiler-owners".spec_bytes() && same_version),
))]
fn reusable(kind: &[u8], same_version: bool) -> bool {
    owner_kind(kind) && same_version
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures ({
    let prefix = "early-report-".spec_bytes();
    let suffix = ".tar.gz".spec_bytes();
    let end = asset@.len() as int - suffix.len() as int;
    valid <==> (fingerprint@ == expected@ && end >= prefix.len() as int
        && asset@.subrange(0, prefix.len() as int) == prefix
        && asset@.subrange(prefix.len() as int, end) == expected@
        && asset@.subrange(end, asset@.len() as int) == suffix)
})))]
fn legacy_matches(fingerprint: &[u8], asset: &[u8], expected: &[u8]) -> bool {
    let prefix = "early-report-".as_bytes();
    let suffix = ".tar.gz".as_bytes();
    if !equal_bytes(fingerprint, expected) || asset.len() < suffix.len() {
        return false;
    }
    let end = asset.len() - suffix.len();
    end >= prefix.len()
        && equal_bytes(&asset[0..prefix.len()], prefix)
        && equal_bytes(&asset[prefix.len()..end], expected)
        && equal_bytes(&asset[end..asset.len()], suffix)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::validate;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{
        claim_member, legacy_matches, matches_pin, owner_kind, reusable, valid_group, valid_header,
        valid_parent,
    };
    use crate::{archives, inputs, owner_layout};
    use serde_json::{json, Map, Value};
    use std::error::Error;

    fn string_bytes(value: &Value) -> &[u8] {
        value.as_str().unwrap_or_default().as_bytes()
    }

    fn check_lanes(groups: &Map<String, Value>, lanes: &Value) -> Result<(), Box<dyn Error>> {
        let shape = "invalid report progress groups or worker lanes";
        let assignment = "report lanes must assign every group exactly once";
        let rows: Vec<_> = lanes
            .as_array()
            .and_then(|rows| rows.iter().map(Value::as_array).collect())
            .ok_or(shape)?;
        let names = || rows.iter().flat_map(|row| row.iter());
        if names().all(Value::is_string) {
            let groups: Vec<_> = groups.keys().collect();
            return match archives::progress_lanes(json!([groups, lanes]))?.as_str() {
                Some("admit") => Ok(()),
                Some("layout") => Err(shape.into()),
                Some("assignment") => Err(assignment.into()),
                _ => Err("invalid report lane check response".into()),
            };
        }

        // Historical inputs outside the string-list protocol check structure
        // and the flattened count before reporting an unhashable lane entry.
        if rows.len() > 256 || rows.iter().any(|row| row.is_empty()) {
            return Err(shape.into());
        }
        if names().count() == groups.len() {
            for name in names() {
                match name {
                    Value::Array(_) => return Err("unhashable type: 'list'".into()),
                    Value::Object(_) => return Err("unhashable type: 'dict'".into()),
                    _ => (),
                }
            }
        }
        Err(assignment.into())
    }

    pub(crate) fn validate(
        layout: &Value,
        source: &Value,
        mathlib: &Value,
        targets: &Value,
        version: Option<&Value>,
    ) -> Result<(), Box<dyn Error>> {
        // The digest identifies the first compiler attempt. A later attempt
        // can publish the same checkout keys with different physical groups.
        if !valid_header(
            string_bytes(&layout["schema"]),
            matches_pin(string_bytes(&layout["source"]), string_bytes(source)),
            matches_pin(string_bytes(&layout["mathlib"]), string_bytes(mathlib)),
            string_bytes(&layout["compiler_plan_digest"]),
        ) {
            return Err(
                "invalid report progress source, mathlib or original compiler plan digest".into(),
            );
        }

        let parent = &layout["compiler_parent"];
        if !valid_parent(
            parent.as_object().map_or(0, Map::len),
            parent["run"].as_u64(),
            parent["attempt"].as_u64(),
        ) {
            return Err("invalid recorded compiler run or attempt".into());
        }

        let groups = layout["groups"]
            .as_object()
            .ok_or("invalid report progress groups or worker lanes")?;
        check_lanes(groups, &layout["lanes"])?;
        let mut remaining = owner_layout::keys(targets)?.into_iter().collect();
        let kind = string_bytes(&layout["layout_kind"]);
        let canonical = owner_kind(kind);
        for (group, row) in groups {
            let members = row["members"]
                .as_object()
                .filter(|members| valid_group(group, members.len()))
                .ok_or("invalid report progress group or membership")?;
            for (name, key) in members {
                if !claim_member(&mut remaining, name, key.as_str().map(str::as_bytes)) {
                    return Err(
                        format!("report group differs from the pinned inputs: {name}").into(),
                    );
                }
            }
            if !canonical {
                let pairs: Vec<_> = members.iter().collect();
                let invalid = "invalid report fingerprint inputs";
                let fingerprint =
                    inputs::shard_fingerprint(json!([mathlib, pairs])).map_err(|_| invalid)?;
                let expected = fingerprint.as_str().ok_or(invalid)?;
                if !legacy_matches(
                    string_bytes(&row["fingerprint"]),
                    string_bytes(&row["asset"]),
                    expected.as_bytes(),
                ) {
                    return Err(format!(
                        "report group differs from its fingerprint or asset: {group}"
                    )
                    .into());
                }
            }
        }
        if let Some(name) = remaining.keys().min() {
            return Err(format!("report groups omit pinned inputs: {name}").into());
        }
        if let Some(version) = version {
            if !reusable(
                kind,
                matches_pin(
                    string_bytes(&layout["mathlib_version"]),
                    string_bytes(version),
                ),
            ) {
                return Err("invalid report owner layout".into());
            }
        }
        Ok(())
    }
}
