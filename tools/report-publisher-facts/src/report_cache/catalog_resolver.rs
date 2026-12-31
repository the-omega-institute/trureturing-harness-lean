//! Resolve a single Report catalog snapshot into verified, ordered units.
#![cfg(not(verus_keep_ghost))]
use super::{
    batch, catalog_checkout, catalog_policy,
    catalog_reader::{commit, Ordered, Reader},
};
use crate::{
    catalog::{self, Units},
    discovery::{self, Selection},
};
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    io::{self, Write},
    path::PathBuf,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Local = BTreeMap<String, Option<String>>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    pub(super) mathlib: String,
    pub(super) source: Option<String>,
    pub(super) wanted: BTreeSet<String>,
    pub(super) targets: Local,
    pub(super) runtime_files: Option<PathBuf>,
}

#[derive(Deserialize)]
struct Native<K = String> {
    keys: BTreeMap<String, K>,
    units: Ordered,
}

#[derive(Deserialize)]
struct History {
    #[serde(default)]
    inherited: Vec<(String, Ordered)>,
}

#[derive(Default, Serialize)]
pub(super) struct Resolved {
    pub(super) matches: BTreeSet<String>,
    pub(super) units: Units,
}

pub(super) fn resolve(
    request: Request,
    attempt: &mut batch::Attempt<'_>,
    environment: &impl Fn(&str) -> String,
    supplement: impl FnOnce(&[String], Option<PathBuf>) -> Result<Local>,
) -> Result<Resolved> {
    let Request {
        mathlib,
        source,
        wanted,
        targets,
        runtime_files,
    } = request;
    let mut reader = Reader {
        mathlib: commit(&mathlib)?,
        attempt,
        environment,
    };
    let Some(hit) = reader.read(source.as_deref(), false)? else {
        return Ok(Resolved::default());
    };
    let Native { keys, units } = match serde_json::from_slice(&hit.body) {
        Ok(value) => value,
        Err(error) => {
            // Only inspect failed decodes. Do not sort a successful catalog
            // or change the first owner of overlapping Report members.
            let body: serde_json::Value = serde_json::from_slice(&hit.body)?;
            for field in ["keys", "units"] {
                let Some(value) = body.get(field) else { break };
                if !value.is_object() {
                    return Err(super::catalog_reader::InvalidMapping.into());
                }
            }
            // Non-string keys cannot match a checkout digest. An unrelated
            // one must not discard a valid hit. A touched sibling without
            // a string key still fails validation before any installation.
            let raw: Native<serde_json::Value> =
                serde_json::from_slice(&hit.body).map_err(|_| error)?;
            Native {
                keys: raw
                    .keys
                    .into_iter()
                    .filter_map(|(name, key)| match key {
                        serde_json::Value::String(key) => Some((name, key)),
                        _ => None,
                    })
                    .collect(),
                units: raw.units,
            }
        }
    };
    let pinned = source.is_some();
    let mut groups = vec![units.0];
    // A pinned restore never examines inherited receipts, even when the
    // source-specific lookup had to fall back to the shared catalog.
    if discovery::in_scope(pinned, groups.len()) {
        let history: History = serde_json::from_slice(&hit.body)?;
        for (origin, rows) in history.inherited {
            commit(&origin)?;
            groups.push(rows.0);
        }
    }
    drop(hit);
    let rows = groups
        .iter()
        .map(|group| {
            group
                .iter()
                .map(|(key, row)| {
                    let names: Vec<String> = serde_json::from_value(row["members"].clone())?;
                    Ok((key.clone(), row["id"].clone(), names))
                })
                .collect::<Result<Vec<_>>>()
        })
        .collect::<Result<Vec<_>>>()?;
    let select =
        |extra: Option<&Local>| discovery::select(pinned, &wanted, &keys, &targets, &rows, extra);
    let selected = match select(None)? {
        Selection::Missing(names) => select(Some(&supplement(&names, runtime_files)?))?,
        found => found,
    };
    let Selection::Found {
        matches,
        rows: touched,
    } = selected
    else {
        return Err("Repeated Report sibling request".into());
    };
    let mut units = Units::new();
    let mut slots = BTreeMap::new();
    for (g, i, slot) in touched {
        let (key, row) = &groups[g][i];
        let bound = rows[g][i]
            .2
            .iter()
            .map(|name| {
                keys.get(name)
                    .map(|key| (name.as_str(), key.as_str()))
                    .ok_or("missing catalog member key")
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        // Validate before considering the slot. Stale siblings can exclude
        // a row from restoration but cannot hide an invalid receipt.
        catalog::validate(key, row, &mathlib, &bound)?;
        if let Some(slot) = slot {
            // Replacing an occupied slot preserves its first insertion position.
            let pos = *slots.entry(slot.clone()).or_insert(units.len());
            let value = std::mem::take(&mut groups[g][i].1);
            if pos == units.len() {
                units.push((slot, value));
            } else {
                units[pos].1 = value;
            }
        }
    }
    Ok(Resolved { matches, units })
}

pub(crate) fn run() -> Result<()> {
    let raw: Box<RawValue> =
        serde_json::from_reader(io::stdin().lock()).map_err(|_| "Invalid Report lookup request")?;
    if !catalog_policy::starts_object(raw.get().as_bytes()) {
        return Err("Expected a Report lookup object".into());
    }
    let input = serde_json::from_str(raw.get()).map_err(|_| "Invalid Report lookup request")?;
    drop(raw);
    let result = resolve(
        input,
        &mut batch::invoke,
        &|k| env::var(k).unwrap_or_default(),
        |missing, manifest| {
            catalog_checkout::supplement(
                &env::current_dir()?,
                &manifest.ok_or("Missing installed Report runtime manifest")?,
                missing,
            )
        },
    )?;
    let mut out = io::stdout().lock();
    serde_json::to_writer(&mut out, &result)?;
    writeln!(out)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::{
        batch::Outcome,
        catalog_reader::identity,
        request,
        service_tests::{environment, Service},
    };
    use super::*;
    use crate::inputs;
    use serde_json::{json, Value};
    const MATHLIB: &str = "56a005855ea17e0b0958f73ec801ae140b0a1679";
    const SOURCE: &str = "ad653c9183be609d7bd58c80280216b288550a80";

    fn lookup(pinned: bool) -> Request {
        Request {
            mathlib: MATHLIB.into(),
            source: pinned.then(|| SOURCE.into()),
            wanted: BTreeSet::from(["A".into()]),
            targets: Local::from([("A".into(), Some("1".repeat(64)))]),
            runtime_files: None,
        }
    }

    fn catalog() -> Value {
        let compiler = "b".repeat(64);
        let row = |n| {
            inputs::unit_row(json!([
                compiler,
                ["a".repeat(64), "c".repeat(64), n],
                MATHLIB,
                [["A", "1".repeat(64)], ["B", "2".repeat(64)]],
                null
            ]))
            .unwrap()
        };
        json!({"schema":catalog::SCHEMA,"mathlib":MATHLIB,"source":SOURCE,
              "keys":{"A":"1".repeat(64),"B":"2".repeat(64)},
              "units":{(compiler.clone()):row(12)},
              "inherited":[["f".repeat(40),{(compiler.clone()):row(13)}]]})
    }

    fn read(
        service: &Service,
        q: Request,
        expected: usize,
        supplement: impl FnOnce(&[String], Option<PathBuf>) -> Result<Local>,
    ) -> Result<Resolved> {
        let mut calls = 0;
        let result = resolve(
            q,
            &mut |args, seconds| {
                calls += 1;
                assert_eq!(args[0], "get-catalog");
                assert_eq!(seconds, 120);
                request::dispatch(service, args, environment)?;
                Ok(Outcome::Complete)
            },
            &environment,
            supplement,
        );
        assert_eq!(calls, expected);
        result
    }
    fn shared(value: &Value) -> Service {
        let service = Service::default();
        service.seed_catalog(
            &identity(MATHLIB, None),
            SOURCE,
            serde_json::to_vec(value).unwrap(),
        );
        service
    }

    #[test]
    fn supplement_reuses_one_snapshot_preserves_slots_and_never_expands_matches() {
        let catalog = catalog();
        let service = shared(&catalog);
        let result = read(&service, lookup(false), 1, |names, _| {
            assert_eq!(names, ["B"]);
            Ok(Local::from([
                ("B".into(), Some("2".repeat(64))),
                ("C".into(), Some("3".repeat(64))),
            ]))
        })
        .unwrap();
        assert_eq!(result.matches, BTreeSet::from(["A".into()]));
        assert_eq!(result.units.len(), 2);
        assert_eq!(result.units[0].0, "b".repeat(64));
        assert_eq!(result.units[0].1, catalog["units"][&result.units[0].0]);
        assert_eq!(result.units[1].0, result.units[1].1["id"]);
        assert_eq!(
            result.units[1].1,
            catalog["inherited"][0][1][&result.units[0].0]
        );
        let retry = read(&service, lookup(false), 1, |_, _| Err("interrupted".into()));
        assert!(retry.is_err());
        let mut complete = lookup(false);
        complete.targets.insert("B".into(), Some("2".repeat(64)));
        assert_eq!(
            read(&service, complete, 1, |_, _| panic!()).unwrap().units,
            result.units
        );
    }

    #[test]
    fn unrelated_bad_keys_do_not_discard_valid_units() -> Result<()> {
        for bad in [Value::Null, json!(["no"]), json!({"key":1})] {
            let mut q = lookup(true);
            q.targets.insert("B".into(), Some("2".repeat(64)));
            let mut data = catalog();
            data["keys"]["Z"] = bad.clone();
            let selected = read(&shared(&data), q, 2, |_, _| panic!())?;
            assert_eq!(selected.units.len(), 1);
            assert_eq!(selected.matches, BTreeSet::from(["A".into()]));
            data["keys"]["B"] = bad.clone();
            assert!(read(&shared(&data), lookup(true), 2, |_, _| Ok(Local::new())).is_err());
            data["keys"]["A"] = bad;
            let missed = read(&shared(&data), lookup(true), 2, |_, _| panic!())?;
            assert!(missed.matches.is_empty() && missed.units.is_empty());
        }
        Ok(())
    }

    #[test]
    fn stale_sibling_cannot_hide_invalid_evidence() {
        let mut q = lookup(false);
        q.targets.insert("B".into(), Some("0".repeat(64)));
        let mut data = catalog();
        let stale = read(&shared(&data), q, 1, |_, _| panic!()).unwrap();
        assert_eq!(stale.matches, BTreeSet::from(["A".into()]));
        assert!(stale.units.is_empty());
        data["inherited"][0][1]["b".repeat(64)]["compiler_receipt"][2] = json!(0);
        assert!(read(&shared(&data), lookup(false), 1, |_, _| Ok(Local::new())).is_err());
    }

    #[test]
    fn pinned_fallback_ignores_even_malformed_inheritance_and_misses_skip_checkout() {
        let mut q = lookup(true);
        q.targets.insert("B".into(), Some("2".repeat(64)));
        let mut data = catalog();
        data["inherited"] = json!(false);
        assert_eq!(
            read(&shared(&data), q, 2, |_, _| panic!())
                .unwrap()
                .units
                .len(),
            1
        );
        assert!(read(&shared(&data), lookup(false), 1, |_, _| panic!()).is_err());
        let miss = read(&Service::default(), lookup(true), 2, |_, _| panic!()).unwrap();
        assert!(miss.units.is_empty() && miss.matches.is_empty());
    }
}
