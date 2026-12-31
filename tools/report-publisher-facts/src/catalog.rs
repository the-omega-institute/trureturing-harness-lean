//! Select complete Report units for the current source and for inherited PR reads.
use crate::inspector_rows::equal_bytes;
#[cfg(not(verus_keep_ghost))]
pub(crate) const SCHEMA: &str = "lean-report-catalog-v1";
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires obeys_cmp::<K>(),
    ensures ok <==> (forall|j: int| 0 <= j < names.len() ==>
        known@.contains(#[trigger] names@[j])),
))]
fn covers<K: Ord>(known: &BTreeSet<K>, names: &[K]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), i <= names.len(),
            forall|j: int| 0 <= j < i ==> known@.contains(#[trigger] names@[j]),
        decreases names.len() - i,
    ))]
    while i < names.len() {
        if !known.contains(&names[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(live =>
    requires obeys_cmp::<K>(),
    ensures live <==> present@.contains(*id),
))]
fn available<K: Ord>(present: &BTreeSet<K>, id: &K) -> bool {
    present.contains(id)
}

// Ignore a departed member. A live target without a recorded key cannot
// establish a binding and must stop publication.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out == match (target, recorded) {
        (None, _) => Some(false),
        (Some(_), None) => None,
        (Some(now), Some(then)) => Some(now@ == then@),
    },
))]
fn sibling(target: Option<&[u8]>, recorded: Option<&[u8]>) -> Option<bool> {
    match (target, recorded) {
        (None, _) => Some(false),
        (Some(_), None) => None,
        (Some(now), Some(then)) => Some(equal_bytes(now, then)),
    }
}

// A live unit may supply a new fact even when all its raw reports are covered.
#[cfg_attr(verus_keep_ghost, verus_spec(keep =>
    requires obeys_cmp::<K>(),
    ensures keep <==>
        (exists|i: int| 0 <= i < members.len() && !raw@.contains(#[trigger] members@[i]))
        || (exists|j: int| 0 <= j < current.len() && !known@.contains(#[trigger] current@[j])),
))]
fn contributes<K: Ord>(
    raw: &BTreeSet<K>,
    members: &[K],
    known: &BTreeSet<K>,
    current: &[K],
) -> bool {
    !covers(raw, members) || !covers(known, current)
}

enum Destination {
    Current,
    Inherited,
    Duplicate,
}

// The plan has unique Report members. Unit validation checks uniqueness
// before this comparison. A matching proper subset cannot restore ownership.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires obeys_cmp::<K>(),
    ensures
        (out == Destination::Current) <==> (source@ == origin@ && existing.is_none()
            && planned.len() == names.len() && names.len() > 0
            && (forall|i: int| 0 <= i < names.len() ==> planned@.contains(#[trigger] names@[i]))),
        (out == Destination::Duplicate) <==> (source@ == origin@ && existing == Some(true)),
        (out == Destination::Inherited) <==> (out != Destination::Current && out != Destination::Duplicate),
))]
fn destination<K: Ord>(
    source: &[u8],
    origin: &[u8],
    existing: Option<bool>,
    planned: &BTreeSet<K>,
    names: &[K],
) -> Destination {
    if equal_bytes(source, origin) {
        if existing == Some(true) {
            return Destination::Duplicate;
        }
        if existing.is_none()
            && !names.is_empty()
            && planned.len() == names.len()
            && covers(planned, names)
        {
            return Destination::Current;
        }
    }
    Destination::Inherited
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::{merge, run, validate, Groups, Request, Units};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{available, contributes, destination, equal_bytes, sibling, Destination};
    use crate::{inputs, policy};
    use serde::{ser::SerializeMap, Serialize, Serializer};
    use serde_json::{json, Value};
    use std::collections::{BTreeMap, BTreeSet};
    use std::error::Error;
    use std::io::{self, Read, Write};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Keys = BTreeMap<String, String>;
    pub(crate) type Units = Vec<(String, Value)>;
    pub(crate) type Groups = Vec<(String, Units)>;
    pub(crate) type Request = (
        String,
        String,
        Units,
        BTreeMap<String, (Option<String>, bool)>,
        Option<(Keys, Groups)>,
        BTreeSet<String>,
        Keys,
        BTreeMap<String, Vec<String>>,
        Groups,
    );

    // Ordering matters when two live archives cover the same module. Do
    // not let JSON object sorting replace publication order on a retry.
    #[derive(Default)]
    struct Rows<'a>(Vec<(&'a str, &'a Value)>);

    impl Serialize for Rows<'_> {
        fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
            serializer.collect_map(self.0.iter().copied())
        }
    }

    pub(crate) struct Catalog<'a> {
        source: &'a str,
        mathlib: &'a str,
        units: Rows<'a>,
        keys: BTreeMap<&'a str, &'a str>,
        inherited: Vec<(&'a str, Rows<'a>)>,
    }

    impl Serialize for Catalog<'_> {
        fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
            let mut map = serializer.serialize_map(None)?;
            map.serialize_entry("schema", super::SCHEMA)?;
            map.serialize_entry("source", self.source)?;
            map.serialize_entry("mathlib", self.mathlib)?;
            map.serialize_entry("units", &self.units)?;
            map.serialize_entry("keys", &self.keys)?;
            if !self.inherited.is_empty() {
                map.serialize_entry("inherited", &self.inherited)?;
            }
            map.end()
        }
    }

    fn names(row: &Value) -> Result<Vec<&str>> {
        row["members"]
            .as_array()
            .ok_or("invalid Report members")?
            .iter()
            .map(|n| n.as_str().ok_or_else(|| "invalid Report member".into()))
            .collect()
    }

    fn current_facts<'a>(row: &'a Value, facts: &Keys) -> Result<Vec<&'a str>> {
        let Some(values) = row.get("facts") else {
            return Ok(Vec::new());
        };
        Ok(values
            .as_object()
            .ok_or("invalid Report facts")?
            .iter()
            .filter_map(|(name, value)| {
                let expected = facts.get(name)?;
                equal_bytes(value.as_str()?.as_bytes(), expected.as_bytes())
                    .then_some(name.as_str())
            })
            .collect())
    }

    fn live(row: &Value, present: &BTreeSet<String>) -> Result<bool> {
        let Value::String(id) = &row["id"] else {
            return Err("invalid Report unit id".into());
        };
        Ok(available(present, id))
    }

    pub(crate) fn validate(
        key: &str,
        row: &Value,
        mathlib: &str,
        inputs: &[(&str, &str)],
    ) -> Result<()> {
        let bad = "Report unit catalog has an invalid compiler receipt or report input";
        if !inputs.iter().all(|(name, _)| inputs::report_name(name)) {
            return Err(bad.into());
        }
        let request = json!([key, row["compiler_receipt"], mathlib, inputs, row["facts"]]);
        if inputs::unit_row(request)? != *row {
            return Err(bad.into());
        }
        Ok(())
    }

    pub(crate) fn merge(request: &Request) -> Result<Catalog<'_>> {
        let (source, mathlib, units, targets, previous, present, facts, planned, upgrades) =
            request;
        let mut catalog = Catalog {
            source,
            mathlib,
            units: Rows::default(),
            keys: BTreeMap::new(),
            inherited: Vec::new(),
        };
        let mut native = BTreeMap::new();
        let mut raw = BTreeSet::new();
        let mut known = BTreeSet::new();
        let target = |name: &str| targets.get(name)?.0.as_deref();
        for (key, row) in units {
            if native.insert(key, row).is_some() {
                return Err("duplicate current Report unit".into());
            }
            catalog.units.0.push((key, row));
            let members = names(row)?;
            for &name in &members {
                catalog
                    .keys
                    .insert(name, target(name).ok_or("missing current Report key")?);
            }
            if (previous.is_some() || !upgrades.is_empty()) && live(row, present)? {
                raw.extend(members);
                known.extend(current_facts(row, facts)?);
            }
        }

        // Confirmed upgrades take priority even if an older catalog has
        // a different archive for the same compiler unit.
        let confirmed = upgrades.iter().map(|group| (group, None));
        let carried = previous
            .iter()
            .flat_map(|(keys, groups)| groups.iter().map(move |g| (g, Some(keys))));
        for ((origin, rows), old) in confirmed.chain(carried) {
            if !policy::report_hex(origin.as_bytes(), 40) {
                return Err("invalid inherited Report catalog source".into());
            }
            let mut retained = Rows::default();
            let mut seen = BTreeSet::new();
            'unit: for (key, row) in rows {
                if !seen.insert(key) {
                    return Err("duplicate inherited Report unit".into());
                }
                if !live(row, present)? {
                    continue;
                }
                let members = names(row)?;
                let mut bound = Vec::with_capacity(members.len());
                for &name in &members {
                    let now = target(name);
                    let recorded = match old {
                        None => now,
                        Some(map) => map.get(name).map(String::as_str),
                    };
                    if !sibling(now.map(str::as_bytes), recorded.map(str::as_bytes))
                        .ok_or("missing previous Report key")?
                    {
                        continue 'unit;
                    }
                    bound.push((name, now.ok_or("missing current Report key")?));
                }
                let current = current_facts(row, facts)?;
                if !contributes(&raw, &members, &known, &current) {
                    continue;
                }
                validate(key, row, mathlib, &bound)?;
                let existing = native.get(key).map(|unit| *unit == row);
                let mut plan = BTreeSet::new();
                if origin == source && existing.is_none() {
                    for name in planned.get(key).into_iter().flatten() {
                        if targets.get(name).ok_or("unknown compiler plan member")?.1 {
                            plan.insert(name.as_str());
                        }
                    }
                }
                match destination(
                    source.as_bytes(),
                    origin.as_bytes(),
                    existing,
                    &plan,
                    &members,
                ) {
                    Destination::Current => {
                        native.insert(key, row);
                        catalog.units.0.push((key, row));
                    }
                    Destination::Inherited => retained.0.push((key, row)),
                    Destination::Duplicate => (),
                }
                raw.extend(members);
                known.extend(current);
                catalog.keys.extend(bound);
            }
            if !retained.0.is_empty() {
                catalog.inherited.push((origin, retained));
            }
        }
        Ok(catalog)
    }

    pub(crate) fn run() -> Result<()> {
        let mut bytes = Vec::new();
        io::stdin().lock().read_to_end(&mut bytes)?;
        let request: Request = serde_json::from_slice(&bytes)?;
        drop(bytes);
        let catalog = merge(&request)?;
        let mut output = io::BufWriter::new(io::stdout().lock());
        serde_json::to_writer(&mut output, &catalog)?;
        output.flush()?;
        Ok(())
    }
}
