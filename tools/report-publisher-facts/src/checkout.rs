//! Compare compiler target inputs with the complete Report checkout inventory.

use crate::inspector_rows::equal_bytes;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*, std_specs::cmp::PartialEqSpec};

struct Target<'a, V> {
    key: Option<&'a V>,
    compiler_input: Option<&'a V>,
    deps: Option<Vec<&'a [u8]>>,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn equal_dependencies(compiler: Seq<&[u8]>, checkout: Seq<&[u8]>) -> bool {
        compiler.len() == checkout.len()
            && (forall|i: int| 0 <= i < compiler.len() ==>
                #[trigger] compiler[i]@ == checkout[i]@)
    }

    spec fn equal_input<V: PartialEq>(compiler: &Target<V>, checkout: &Target<V>) -> bool {
        match (compiler.key, checkout.key, &compiler.deps, &checkout.deps) {
            (Some(actual), Some(fallback), Some(left), Some(right)) => {
                let expected = if checkout.compiler_input.is_some() {
                    checkout.compiler_input.unwrap()
                } else {
                    fallback
                };
                <V as PartialEqSpec>::eq_spec(actual, expected) && equal_dependencies(left@, right@)
            },
            _ => false,
        }
    }

    spec fn matching_row<K, V: PartialEq>(
        checkout: Map<K, Target<V>>, name: K, row: Target<V>,
    ) -> bool {
        checkout.contains_key(name) && equal_input(&row, &checkout[name])
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == equal_dependencies(compiler@, checkout@),
))]
fn same_dependencies(compiler: &[&[u8]], checkout: &[&[u8]]) -> bool {
    if compiler.len() != checkout.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= compiler.len(), compiler.len() == checkout.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] compiler@[j]@ == checkout@[j]@,
        decreases compiler.len() - i,
    ))]
    while i < compiler.len() {
        if !equal_bytes(compiler[i], checkout[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires <V as PartialEqSpec>::obeys_eq_spec(),
    ensures ok == equal_input(compiler, checkout),
))]
fn same_input<V: PartialEq>(compiler: &Target<'_, V>, checkout: &Target<'_, V>) -> bool {
    let (Some(compiler_key), Some(checkout_key)) = (compiler.key, checkout.key) else {
        return false;
    };
    let expected = match checkout.compiler_input {
        Some(key) => key,
        None => checkout_key,
    };
    if !PartialEq::eq(compiler_key, expected) {
        return false;
    }
    match (&compiler.deps, &checkout.deps) {
        (Some(left), Some(right)) => same_dependencies(left.as_slice(), right.as_slice()),
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires obeys_cmp::<K>(), <V as PartialEqSpec>::obeys_eq_spec(),
    ensures ok <==> (compiler@.dom() == checkout@.dom()
        && (forall|name: K| compiler@.contains_key(name) ==>
            #[trigger] matching_row(checkout@, name, compiler@[name]))),
))]
fn same_targets<K: Ord, V: PartialEq>(
    compiler: &BTreeMap<K, Target<'_, V>>,
    checkout: &BTreeMap<K, Target<'_, V>>,
) -> bool {
    if compiler.len() != checkout.len() {
        return false;
    }
    let mut rows = compiler.iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(), <V as PartialEqSpec>::obeys_eq_spec(),
            compiler@.len() == checkout@.len(),
            0 <= rows@.0 <= rows@.1.len(),
            rows@.1.to_set() == compiler@.kv_pairs(),
            forall|i: int| 0 <= i < rows@.0 ==> {
                let pair = #[trigger] rows@.1[i];
                matching_row(checkout@, pair.0, pair.1)
            },
        decreases rows@.1.len() - rows@.0,
    ))]
    loop {
        let Some((name, row)) = rows.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(rows@.0 == rows@.1.len());
                assert forall|name: K| compiler@.contains_key(name) implies
                    #[trigger] matching_row(checkout@, name, compiler@[name]) by {
                    let pair = (name, compiler@[name]);
                    assert(compiler@.kv_pairs().contains(pair));
                    assert(rows@.1.to_set().contains(pair));
                    assert(rows@.1.contains(pair));
                    let i = rows@.1.index_of(pair);
                    assert(0 <= i < rows@.0 && rows@.1[i] == pair);
                    assert(matching_row(checkout@, rows@.1[i].0, rows@.1[i].1));
                }
                assert forall|name: K| #[trigger] compiler@.dom().contains(name) implies
                    checkout@.dom().contains(name) by {
                    assert(matching_row(checkout@, name, compiler@[name]));
                }
                assert(compiler@.dom().subset_of(checkout@.dom()));
                assert(compiler@.dom().finite());
                assert(checkout@.dom().finite());
                vstd::set_lib::lemma_subset_equality(compiler@.dom(), checkout@.dom());
            }
            return true;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rows@.1[rows@.0 - 1] == (*name, *row));
            assert(rows@.1.to_set().contains((*name, *row)));
            assert(compiler@.kv_pairs().contains((*name, *row)));
            assert(compiler@.contains_pair(*name, *row));
        }
        let Some(other) = checkout.get(name) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!checkout@.contains_key(*name));
                assert(!matching_row(checkout@, *name, *row));
            }
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(checkout@.contains_pair(*name, *other));
        }
        if !same_input(row, other) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!matching_row(checkout@, *name, *row)); }
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(matching_row(checkout@, *name, *row));
            assert forall|i: int| 0 <= i < rows@.0 implies {
                let pair = #[trigger] rows@.1[i];
                matching_row(checkout@, pair.0, pair.1)
            } by {
                if i == rows@.0 - 1 {
                    assert(rows@.1[i] == (*name, *row));
                }
            }
        }
    }
}

// Borrow raw key values so a present JSON null stays distinct from a missing
// field. JSON decoding does not decide which checkout key to compare.
#[cfg(not(verus_keep_ghost))]
fn decode(targets: &Value) -> Option<BTreeMap<&str, Target<'_, Value>>> {
    let mut rows = BTreeMap::new();
    for (name, row) in targets.as_object()? {
        let deps = row.get("deps").and_then(Value::as_array).and_then(|deps| {
            deps.iter()
                .map(|dep| dep.as_str().map(str::as_bytes))
                .collect()
        });
        rows.insert(
            name.as_str(),
            Target {
                key: row.get("key"),
                compiler_input: row.get("compiler_input"),
                deps,
            },
        );
    }
    Some(rows)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn matches(compiler: &Value, checkout: &Value) -> bool {
    let (Some(compiler), Some(checkout)) = (decode(compiler), decode(checkout)) else {
        return false;
    };
    same_targets(&compiler, &checkout)
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::matches;
    use serde_json::{json, Value};

    #[test]
    fn compares_all_module_names_and_ignores_extensions() {
        let compiler = json!({
            "Lib.A": {"key": "α", "deps": [], "compiler_input": "ignored"},
            "Lib.B": {"key": "", "deps": ["Lib.A"], "extension": [null]}
        });
        let checkout = json!({
            "Lib.B": {"key": "", "deps": ["Lib.A"], "extension": {"extra": true}},
            "Lib.A": {"key": "report", "compiler_input": "α", "deps": []}
        });
        assert!(matches(&compiler, &checkout));
        assert!(matches(&json!({}), &json!({})));
        assert!(!matches(&compiler, &json!({})));

        let mut changed = checkout.clone();
        changed["Lib.B"]["key"] = json!("other");
        assert!(!matches(&compiler, &changed));

        let mut changed = checkout;
        let row = changed.as_object_mut().unwrap().remove("Lib.A").unwrap();
        assert!(!matches(&compiler, &changed));
        assert!(!matches(&changed, &compiler));
        changed["Lib.C"] = row;
        assert!(!matches(&compiler, &changed));
    }

    #[test]
    fn falls_back_only_when_compiler_input_is_absent() {
        let compiler = json!({"A": {"key": "compiler", "deps": []}});
        let mut checkout = compiler.clone();
        assert!(matches(&compiler, &checkout));

        checkout["A"]["compiler_input"] = json!("other");
        assert!(!matches(&compiler, &checkout));
        checkout["A"]["compiler_input"] = Value::Null;
        assert!(!matches(&compiler, &checkout));
        let null_key = json!({"A": {"key": null, "deps": []}});
        assert!(matches(&null_key, &checkout));
        assert!(matches(&null_key, &null_key));

        checkout["A"]["compiler_input"] = json!("compiler");
        checkout["A"]["key"] = json!("report");
        assert!(matches(&compiler, &checkout));
        checkout["A"]["key"] = Value::Null;
        assert!(matches(&compiler, &checkout));
        checkout["A"].as_object_mut().unwrap().remove("key");
        assert!(!matches(&compiler, &checkout));

        let missing = json!({"A": {"deps": []}});
        assert!(!matches(&missing, &missing));
        assert!(!matches(&missing, &null_key));
        assert!(!matches(&null_key, &missing));
    }

    #[test]
    fn dependencies_match_in_order_with_repetitions() {
        let compiler = json!({"A": {"key": "key", "deps": ["β", "β", "B"]}});
        assert!(matches(&compiler, &compiler));
        for deps in [
            json!(["β", "B", "β"]),
            json!(["β", "B"]),
            json!(["β", "β", "C"]),
        ] {
            let checkout = json!({"A": {"key": "key", "deps": deps}});
            assert!(!matches(&compiler, &checkout));
        }
    }

    #[test]
    fn rejects_malformed_objects_rows_and_dependency_arrays() {
        let good = json!({"A": {"key": "key", "deps": []}});
        for bad in [
            json!([]),
            json!(null),
            json!({"A": []}),
            json!({"A": {"key": "key"}}),
            json!({"A": {"key": "key", "deps": null}}),
            json!({"A": {"key": "key", "deps": "B"}}),
            json!({"A": {"key": "key", "deps": [1]}}),
            json!({"A": {"key": "key", "deps": ["B", null]}}),
        ] {
            assert!(!matches(&bad, &good));
            assert!(!matches(&good, &bad));
            assert!(!matches(&bad, &bad));
        }
    }
}
