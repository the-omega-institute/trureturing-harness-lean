//! Validate the Inspector inventories and join the ordered Omega certificates.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (same_kind && same_inclusion && (!reference || same_address))
))]
fn corresponds(same_kind: bool, same_inclusion: bool, reference: bool, same_address: bool) -> bool {
    same_kind && same_inclusion && (!reference || same_address)
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (choice || sound || propext)
))]
fn permitted(choice: bool, sound: bool, propext: bool) -> bool {
    choice || sound || propext
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (module_matches && declaration_matches && remaining > 0)
))]
fn certificate_entry(remaining: usize, module_matches: bool, declaration_matches: bool) -> bool {
    remaining > 0 && module_matches && declaration_matches
}

#[cfg_attr(verus_keep_ghost, verus_spec(outcome => ensures
    (outcome is None) <==> (selected != (skipped || covered) || (skipped && covered)),
    (outcome == Some(true)) <==> (selected && covered && !skipped),
    (outcome == Some(false)) <==> (!covered && (selected == skipped))
))]
pub(super) fn eligible(selected: bool, skipped: bool, covered: bool) -> Option<bool> {
    if selected != (skipped || covered) || (skipped && covered) {
        None
    } else {
        Some(covered)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::frozen::graph::Names;
    use crate::workspace::native::Result;
    use serde_json::{json, Value};
    use std::collections::BTreeMap;

    type Records<'a> = BTreeMap<&'a str, &'a Value>;
    type Skips = BTreeMap<String, Vec<String>>;

    fn index(module: &Value) -> Result<Records<'_>> {
        let mut records = Records::new();
        for row in module["declarations"]
            .as_array()
            .ok_or("missing declarations")?
        {
            let k = row["nameKey"].as_str().ok_or("expected nameKey")?;
            if records.insert(k, row).is_some() {
                return Err(format!("duplicate declaration: {k}").into());
            }
        }
        Ok(records)
    }

    fn strings(list: &Value) -> Result<Vec<&str>> {
        let mut items = list
            .as_array()
            .ok_or("expected list")?
            .iter()
            .map(|s| s.as_str().ok_or("expected string"))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        items.sort_unstable();
        if items.windows(2).any(|v| v[0] == v[1]) {
            return Err("duplicate dependency".into());
        }
        Ok(items)
    }

    pub(in crate::frozen) fn decode(bytes: &[u8], names: &[String]) -> Result<Vec<Value>> {
        let crate::unique_json::Unique(data) = serde_json::from_slice(bytes)?;
        let Value::Array(rows) = data else {
            return Err("expected module list".into());
        };
        if rows.len() != names.len() {
            return Err("wrong Inspector module count".into());
        }
        for (module, name) in rows.iter().zip(names) {
            if module.as_object().is_none_or(|o| o.len() != 2) || module["module"] != *name {
                return Err(format!("unexpected Inspector module, expected {name}").into());
            }
            for (key, row) in index(module)? {
                let included = row["includeInStatement"]
                    .as_bool()
                    .ok_or("expected declaration inclusion")?;
                let address = row["statementTypeAddress"]
                    .as_str()
                    .and_then(|v| v.strip_prefix("sha256:"));
                if !address.is_some_and(|v| crate::policy::report_digest(v.as_bytes()))
                    || !row["kind"].is_string()
                    || row
                        .as_object()
                        .is_none_or(|o| o.len() != 5 + usize::from(included))
                {
                    return Err(format!("invalid declaration {name}:{key}").into());
                }
                strings(&row["axioms"])?;
                if included {
                    strings(&row["libraries"])?;
                }
            }
        }
        Ok(rows)
    }

    fn same_statement(a: &Value, b: &Value, reference: bool) -> bool {
        corresponds(
            a["kind"] == b["kind"],
            a["includeInStatement"] == b["includeInStatement"],
            reference,
            a["statementTypeAddress"] == b["statementTypeAddress"],
        )
    }

    // The staged product must reproduce every original dependency. The
    // Mathlib reference may have different dependencies for the same statement.
    pub(in crate::frozen) fn verify(
        canonical: &[Value],
        staged: &[Value],
        reference: bool,
    ) -> Result<()> {
        for module in staged {
            let name = &module["module"];
            let source = canonical
                .iter()
                .find(|m| m["module"] == *name)
                .ok_or("unknown staged owner")?;
            let expected = index(source)?;
            let seen = index(module)?;
            if expected.len() != seen.len() {
                return Err(format!("different inventory for {name}").into());
            }
            for (key, row) in expected {
                let other = seen.get(key).ok_or("missing staged declaration")?;
                if !same_statement(row, other, true)
                    || (!reference
                        && (strings(&row["axioms"])? != strings(&other["axioms"])?
                            || (row["includeInStatement"] == true
                                && strings(&row["libraries"])? != strings(&other["libraries"])?)))
                {
                    return Err(format!("different staged declaration for {name}:{key}").into());
                }
            }
        }
        Ok(())
    }

    pub(in crate::frozen) struct Group {
        pub(in crate::frozen) inventory: Vec<Value>,
        strict: Vec<Value>,
    }

    #[derive(Default)]
    pub(in crate::frozen) struct Certified(BTreeMap<String, Value>);

    impl Group {
        pub(in crate::frozen) fn pair(canonical: &[Value], strict: Vec<Value>) -> Result<Self> {
            let mut inventory = Vec::new();
            for module in canonical {
                let name = &module["module"];
                let Some(other) = strict.iter().find(|m| m["module"] == *name) else {
                    continue;
                };
                let original = index(module)?;
                let counterpart = index(other)?;
                let mut paired = Vec::new();
                for (k, row) in &counterpart {
                    for axiom in strings(&row["axioms"])? {
                        if !permitted(
                            axiom == "Classical.choice",
                            axiom == "Quot.sound",
                            axiom == "propext",
                        ) {
                            return Err(
                                format!("inadmissible strict axiom {name}:{k}: {axiom}").into()
                            );
                        }
                    }
                    if let Some(first) = original.get(k) {
                        if !same_statement(first, row, false) {
                            return Err(format!("different strict declaration {name}:{k}").into());
                        }
                        if first["includeInStatement"] == true {
                            paired.push(k);
                        }
                    }
                }
                inventory.push(json!({"moduleName":name,"paired":paired,
                    "officialOnly":original.keys().filter(|k|!counterpart.contains_key(**k)).collect::<Vec<_>>(),
                    "strictOnly":counterpart.keys().filter(|k|!original.contains_key(**k)).collect::<Vec<_>>() }));
            }
            if inventory.len() != strict.len() {
                return Err("unknown or repeated strict module".into());
            }
            Ok(Self { inventory, strict })
        }

        pub(in crate::frozen) fn certify(
            self,
            bytes: &[u8],
            accepted: &mut Certified,
        ) -> Result<()> {
            let certificate: Vec<[String; 2]> = serde_json::from_slice(bytes)?;
            let mut entries = certificate.iter();
            for group in &self.inventory {
                for key in group["officialOnly"]
                    .as_array()
                    .ok_or("missing official inventory")?
                {
                    let remaining = entries.len();
                    let Some([owner, k]) = entries.next() else {
                        return Err("missing frozen certificate".into());
                    };
                    if !certificate_entry(remaining, group["moduleName"] == *owner, key == k) {
                        return Err("unexpected frozen certificate owner or declaration".into());
                    }
                }
            }
            if entries.next().is_some() {
                return Err("extra frozen certificate".into());
            }
            for row in self.strict {
                let owner = row["module"]
                    .as_str()
                    .ok_or("missing strict owner")?
                    .to_owned();
                if accepted.0.insert(owner, row).is_some() {
                    return Err("duplicate certified owner".into());
                }
            }
            Ok(())
        }
    }

    impl Certified {
        pub(in crate::frozen) fn finish(
            mut self,
            mut canonical: Vec<Value>,
            selected: &Names,
            skipped: &Skips,
        ) -> Result<Vec<Value>> {
            for original in &mut canonical {
                let name = original["module"]
                    .as_str()
                    .ok_or("missing canonical owner")?
                    .to_owned();
                let strict = self.0.remove(&name);
                let restriction = skipped.get(&name).filter(|_| selected.contains(&name));
                let paired = eligible(
                    selected.contains(&name),
                    restriction.is_some(),
                    strict.is_some(),
                )
                .ok_or_else(|| format!("missing or conflicting certificate for {name}"))?;
                original["strictEligible"] = json!(paired);
                if let Some(path) = restriction {
                    original["mathlibOnly"] = json!(path);
                }
                if let Some(other) = strict {
                    let strict = index(&other)?;
                    for row in original["declarations"]
                        .as_array_mut()
                        .ok_or("missing canonical declarations")?
                    {
                        if row["includeInStatement"] != true {
                            continue;
                        }
                        let key = row["nameKey"].as_str().ok_or("missing nameKey")?;
                        if let Some(counterpart) = strict.get(key) {
                            row["strict_omega"] = json!({
                                "declaration_name_key":key,"kind":counterpart["kind"],
                                "statement_type_address":counterpart["statementTypeAddress"],
                                "official_statement_type_address":row["statementTypeAddress"],
                                "libraries":strings(&counterpart["libraries"])?,
                                "axioms":strings(&counterpart["axioms"])?,
                            });
                        } else {
                            row["officialDerivedOnly"] = json!(true);
                        }
                    }
                }
            }
            if !self.0.is_empty() {
                return Err("unrequested strict measurement".into());
            }
            Ok(canonical)
        }
    }
}
