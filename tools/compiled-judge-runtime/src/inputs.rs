#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (members > 0 && !duplicate && valid),
))]
pub fn report_shard_inputs(members: usize, duplicate: bool, valid: bool) -> bool {
    members > 0 && !duplicate && valid
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (valid_receipt && bytes > 0 && (facts.is_none() || (facts != Some(0usize) && bound))),
))]
pub fn report_unit_inputs(
    valid_receipt: bool,
    bytes: u64,
    facts: Option<usize>,
    bound: bool,
) -> bool {
    valid_receipt
        && bytes > 0
        && match facts {
            None => true,
            Some(count) => count > 0 && bound,
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (characters <= 512),
))]
pub fn report_key_length(characters: usize) -> bool {
    characters <= 512
}

#[cfg_attr(verus_keep_ghost, verus_spec(batch => ensures
    batch.is_some() <==> reports && facts,
    batch.is_some() ==> batch.unwrap() * 16 <= selected < (batch.unwrap() + 1) * 16,
))]
fn write_batch(reports: bool, facts: bool, selected: usize) -> Option<usize> {
    if reports && facts {
        Some(selected / 16)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(full => ensures
    full * 16 <= selected < (full + 1) * 16,
))]
fn completed_batches(selected: usize) -> usize {
    selected / 16
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (!missing_report && !missing_fact),
))]
fn backfill_expected(missing_report: bool, missing_fact: bool) -> bool {
    !missing_report && !missing_fact
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::policy;
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet, VecDeque};
    use std::error::Error;
    use std::fmt::Write;
    use std::io;

    type Names = BTreeSet<String>;
    type Graph = BTreeMap<String, Names>;
    type Keys = BTreeMap<String, String>;

    pub fn report_name(name: &str) -> bool {
        name.split('.').all(|part| {
            !part.is_empty()
                && part
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'-')
        })
    }

    // A reference to a compiler-only input outside the selected graph is a leaf.
    // Cyclic utility references leave only their downstream component unscheduled.
    pub(crate) fn order(graph: &Graph) -> Vec<&str> {
        let mut counts = BTreeMap::new();
        let mut next = BTreeMap::<&str, Vec<&str>>::new();
        let mut ready = VecDeque::new();
        for (name, deps) in graph {
            let count = deps.iter().filter(|dep| graph.contains_key(*dep)).count();
            counts.insert(name.as_str(), count);
            if count == 0 {
                ready.push_back(name.as_str());
            }
            for dep in deps {
                next.entry(dep).or_default().push(name);
            }
        }
        let mut order = Vec::new();
        while let Some(name) = ready.pop_front() {
            order.push(name);
            for child in next.remove(name).unwrap_or_default() {
                let count = counts.get_mut(child).unwrap();
                *count -= 1;
                if *count == 0 {
                    ready.push_back(child);
                }
            }
        }
        order
    }

    fn parents(imports: &Graph, reports: &Graph) -> Result<Graph, Box<dyn Error>> {
        let ordered = order(imports);
        if ordered.len() != imports.len() {
            return Err("cycle in compiler imports".into());
        }
        let mut nearest = Graph::new();
        let mut result = Graph::new();
        for name in ordered {
            let mut deps = Names::new();
            for dep in &imports[name] {
                if let Some(found) = nearest.get(dep) {
                    deps.extend(found.iter().cloned());
                }
            }
            if let Some(references) = reports.get(name) {
                deps.extend(
                    references
                        .iter()
                        .filter(|other| *other != name && reports.contains_key(*other))
                        .cloned(),
                );
                result.insert(name.to_owned(), deps);
                nearest.insert(name.to_owned(), Names::from([name.to_owned()]));
            } else {
                nearest.insert(name.to_owned(), deps);
            }
        }
        Ok(result)
    }

    // The publisher uses compact, ASCII-only JSON with lowercase UTF-16 escapes.
    fn fact_key(
        producer: &Option<String>,
        name: &str,
        own: &str,
        parents: Vec<(&str, &str)>,
    ) -> String {
        let raw =
            serde_json::to_string(&("lean-report-root-facts-v1", producer, name, own, parents))
                .unwrap();
        ascii_digest(&raw)
    }

    // A physical Report shard binds every archived member, including siblings
    // that the current consumer does not plan to install.
    fn fingerprint(
        mathlib: &str,
        members: &mut [(String, String)],
    ) -> Result<String, Box<dyn Error>> {
        members.sort_by(|a, b| a.0.cmp(&b.0));
        if !super::report_shard_inputs(
            members.len(),
            members.windows(2).any(|pair| pair[0].0 == pair[1].0),
            members
                .iter()
                .all(|(_, key)| policy::report_digest(key.as_bytes())),
        ) {
            return Err("invalid report fingerprint inputs".into());
        }
        let raw = serde_json::to_string(&(["lean-module-shards-v1", "report"], mathlib, members))?;
        Ok(ascii_digest(&raw))
    }

    pub fn shard_fingerprint(
        request: serde_json::Value,
    ) -> Result<serde_json::Value, Box<dyn Error>> {
        let (mathlib, mut members): (String, Vec<(String, String)>) =
            serde_json::from_value(request)?;
        Ok(serde_json::Value::String(fingerprint(
            &mathlib,
            &mut members,
        )?))
    }

    pub fn shard_row(request: serde_json::Value) -> Result<serde_json::Value, Box<dyn Error>> {
        let (mathlib, compiler, mut members): (String, String, Vec<(String, String)>) =
            serde_json::from_value(request)?;
        let key = format!("{compiler}-report");
        if !super::report_key_length(key.chars().count()) {
            return Err("Actions key exceeds 512 characters".into());
        }
        let digest = fingerprint(&mathlib, &mut members)?;
        let names: Vec<_> = members.into_iter().map(|(name, _)| name).collect();
        Ok(serde_json::json!({"members":names, "key":key, "asset":key,
                               "artifact_kind":"report", "fingerprint":digest}))
    }

    // Rows are ordered by the caller. Return positions, leaving IDs, paths
    // and the distinction between absent and empty facts with the writer.
    pub fn unit_writes(request: serde_json::Value) -> Result<serde_json::Value, Box<dyn Error>> {
        use serde_json::{json, Value};
        let (rows, available, prepared): (Vec<Value>, Names, Names) =
            serde_json::from_value(request)?;
        let mut batches: Vec<Vec<usize>> = Vec::new();
        let mut selected = 0;
        for (index, row) in rows.into_iter().enumerate() {
            // A lazy filter only examines facts after the reports are ready.
            let ready =
                serde_json::from_value::<(Names, Value)>(row).and_then(|(reports, facts)| {
                    if !reports.is_subset(&available) {
                        return Ok((false, false));
                    }
                    serde_json::from_value::<Names>(facts).map(|f| (true, f.is_subset(&prepared)))
                });
            let Ok((reports, facts)) = ready else {
                // The writer has already seen every full batch. It must
                // process those before surfacing the original row error.
                batches.truncate(super::completed_batches(selected));
                return Ok(json!({"batches": batches, "error_at": index}));
            };
            if let Some(batch) = super::write_batch(reports, facts, selected) {
                if batch == batches.len() {
                    batches.push(Vec::new());
                }
                batches[batch].push(index);
                selected += 1;
            }
        }
        Ok(serde_json::to_value(batches)?)
    }

    // Recompute from the inputs, never from the upload batches or acknowledgements.
    fn expected_units(request: &serde_json::Value) -> Option<Vec<usize>> {
        let [rows, available, prepared] = request.as_array()?.as_slice() else {
            return None;
        };
        let available: Names = serde_json::from_value(available.clone()).ok()?;
        let prepared: Names = serde_json::from_value(prepared.clone()).ok()?;
        let mut expected = Vec::new();
        for (index, row) in rows.as_array()?.iter().enumerate() {
            let [reports, facts] = row.as_array()?.as_slice() else {
                return None;
            };
            let missing_report = missing_name(reports, &available)?;
            let missing_fact = !missing_report && missing_name(facts, &prepared)?;
            if super::backfill_expected(missing_report, missing_fact) {
                expected.push(index);
            }
        }
        Some(expected)
    }

    fn missing_name(values: &serde_json::Value, known: &Names) -> Option<bool> {
        let mut missing = false;
        for value in values.as_array()? {
            missing |= !known.contains(value.as_str()?);
        }
        Some(missing)
    }

    pub fn backfill_units(request: serde_json::Value) -> Result<serde_json::Value, Box<dyn Error>> {
        let expected = expected_units(&request);
        let plan = unit_writes(request)?;
        // A malformed row is handled lazily by the caller, after any complete batches.
        Ok(serde_json::json!({"plan": plan, "expected": expected}))
    }

    #[test]
    fn backfill_expectations_do_not_depend_on_the_plan() {
        use serde_json::json;
        let rows = json!([[["A", "A"], []], [["B"], null], [["C"], ["C"]], [[], []]]);
        let request = json!([rows, ["C", "A"], ["A"]]);
        let response = backfill_units(request.clone()).unwrap();
        assert_eq!(response["plan"], unit_writes(request).unwrap());
        assert_eq!(response["expected"], json!([0, 3]));
        for wrong in [json!([]), json!([0, 2, 3])] {
            assert_ne!(response["expected"], wrong);
        }
        let mut broken = vec![json!([["A"], []]); 17];
        broken.push(json!([["A"], null]));
        let response = backfill_units(json!([broken, ["A"], []])).unwrap();
        assert_eq!(response["plan"]["error_at"], 17);
        assert_eq!(response["plan"]["batches"].as_array().unwrap().len(), 1);
        assert!(response["expected"].is_null());
        assert!(backfill_units(json!(null)).is_err());
    }

    #[test]
    fn invalid_unit_preserves_only_batches_yielded_before_the_error() {
        use serde_json::json;
        for n in [0, 15, 16, 17, 31, 32, 33] {
            let mut rows = vec![json!([["A"], []]); n];
            rows.push(json!([["B"], null]));
            rows.push(json!([["A"], null]));
            rows.push(json!([["A"], []]));
            let result = unit_writes(json!([rows, ["A"], []])).unwrap();
            let indices: Vec<usize> = (0..n).collect();
            let full: Vec<_> = indices.chunks_exact(16).collect();
            assert_eq!(result, json!({"batches": full, "error_at": n + 1}));
        }
    }

    #[test]
    fn unit_write_batches_count_only_complete_rows() {
        use serde_json::json;
        for count in [0, 1, 15, 16, 17, 31, 32, 33] {
            let mut rows = Vec::new();
            let mut expected = Vec::new();
            for i in 0..count {
                rows.push(json!([["missing"], []]));
                rows.push(json!([["A"], ["B"]]));
                expected.push(rows.len());
                rows.push(if i % 2 == 0 {
                    json!([["A", "A"], ["A"]])
                } else {
                    json!([["B"], []])
                });
            }
            let result = unit_writes(json!([rows, ["A", "B"], ["A"]])).unwrap();
            assert_eq!(result, json!(expected.chunks(16).collect::<Vec<_>>()));
        }
    }

    pub fn unit_row(request: serde_json::Value) -> Result<serde_json::Value, Box<dyn Error>> {
        use serde_json::json;
        type Receipt = (String, String, u64);
        type Unit = (String, Receipt, String, Vec<(String, String)>, Option<Keys>);
        let (key, receipt, mathlib, mut members, facts): Unit = serde_json::from_value(request)?;
        let digest = fingerprint(&mathlib, &mut members)?;
        let names: Vec<_> = members.into_iter().map(|(name, _)| name).collect();
        let valid_receipt = [&key, &receipt.0, &receipt.1]
            .iter()
            .all(|value| policy::report_digest(value.as_bytes()));
        let bound = facts.as_ref().is_none_or(|values| {
            values.iter().all(|(name, digest)| {
                names.binary_search(name).is_ok() && policy::report_digest(digest.as_bytes())
            })
        });
        if !super::report_unit_inputs(
            valid_receipt,
            receipt.2,
            facts.as_ref().map(Keys::len),
            bound,
        ) {
            return Err("invalid report unit inputs".into());
        }
        let mut identity = vec![
            json!("lean-report-unit-v1"),
            json!(key),
            json!(receipt),
            json!(digest),
        ];
        let mut row = json!({"members":names,"compiler_receipt":receipt,"fingerprint":digest});
        // Omitting facts preserves the identity of units published before fact composition.
        if let Some(facts) = facts {
            identity.push(json!(facts));
            row["facts"] = json!(facts);
        }
        row["id"] = json!(ascii_digest(&serde_json::to_string(&identity)?));
        Ok(row)
    }

    fn ascii_digest(raw: &str) -> String {
        let mut bytes = String::with_capacity(raw.len());
        for unit in raw.encode_utf16() {
            if unit >= 127 {
                write!(&mut bytes, "\\u{unit:04x}").unwrap();
            } else {
                bytes.push(unit as u8 as char);
            }
        }
        format!("{:x}", Sha256::digest(bytes.as_bytes()))
    }

    pub fn run() -> Result<(), Box<dyn Error>> {
        let (producer, imports, reports, inputs): (Option<String>, Graph, Graph, Keys) =
            serde_json::from_reader(io::stdin().lock())?;
        if !reports.keys().all(|name| imports.contains_key(name)) {
            return Err("unknown report target".into());
        }
        let graph = parents(&imports, &reports)?;
        let mut keys = Keys::new();
        for name in order(&graph) {
            let Some(own) = inputs
                .get(name)
                .filter(|key| policy::report_digest(key.as_bytes()))
            else {
                continue;
            };
            let bindings: Option<Vec<_>> = graph[name]
                .iter()
                .map(|parent| Some((parent.as_str(), keys.get(parent)?.as_str())))
                .collect();
            if let Some(bindings) = bindings {
                let digest = fact_key(&producer, name, own, bindings);
                keys.insert(name.to_owned(), digest);
            }
        }
        serde_json::to_writer(io::stdout().lock(), &(keys, graph))?;
        Ok(())
    }

    // A worker owns only some reports. Parents on another lane have no local
    // inputs, but every use of a given parent must agree on its protected key.
    pub fn assigned() -> Result<(), Box<dyn Error>> {
        let (producer, writes, inputs, assigned): (
            Option<String>,
            Keys,
            Keys,
            BTreeMap<String, Keys>,
        ) = serde_json::from_reader(io::stdin().lock())?;
        if !writes.keys().eq(inputs.keys()) || !writes.keys().eq(assigned.keys()) {
            return Err("incomplete report assignment".into());
        }
        let mut keys = writes.clone();
        let mut graph = Graph::new();
        for (name, deps) in assigned {
            let own = &inputs[&name];
            if !report_name(&name) || !policy::report_digest(own.as_bytes()) {
                return Err("invalid report input".into());
            }
            for (parent, value) in &deps {
                if !policy::accepts_report_parent(
                    name == *parent,
                    report_name(parent),
                    value.as_bytes(),
                    keys.get(parent).is_none_or(|key| key == value),
                ) {
                    return Err("invalid or inconsistent report parent input".into());
                }
                keys.insert(parent.clone(), value.clone());
            }
            let bindings = deps.iter().map(|(p, k)| (p.as_str(), k.as_str())).collect();
            if fact_key(&producer, &name, own, bindings) != writes[&name] {
                return Err("report fact differs from its protected input".into());
            }
            graph.insert(name, deps.into_keys().collect());
        }
        serde_json::to_writer(io::stdout().lock(), &(keys, graph))?;
        Ok(())
    }
}
