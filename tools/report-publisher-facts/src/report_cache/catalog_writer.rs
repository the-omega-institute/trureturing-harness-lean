//! Update the Report catalog while the coordinating publisher holds its lock.
#![cfg(not(verus_keep_ghost))]
use super::{
    batch::{self, Attempt, Batch},
    catalog_policy,
    catalog_reader::{commit, identity, Reader},
    catalog_update::{self, Update},
    request,
};
use crate::catalog::{self, Groups, Units};
use serde::{
    de::{MapAccess, Visitor},
    Deserialize, Deserializer, Serialize,
};
use serde_json::{
    json,
    value::{to_raw_value, RawValue},
    Value,
};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fmt, fs,
    io::{self, Write},
    thread,
    time::Duration,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Keys = BTreeMap<String, String>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Publication {
    source: String,
    mathlib: String,
    units: Units,
    targets: BTreeMap<String, (Option<String>, bool)>,
    present: BTreeSet<String>,
    facts: Keys,
    planned: BTreeMap<String, Vec<String>>,
    upgrades: Groups,
    #[serde(default)]
    state: BTreeMap<String, Box<RawValue>>,
}

#[derive(Serialize)]
struct State {
    catalog: Box<RawValue>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    source_only: bool,
}

#[derive(Serialize)]
struct PublicationResult {
    saved: bool,
    state: State,
}

// A baseline may have come from memory or from a sorted cache file. Keep
// exactly the encountered row order when several live units cover a name.
struct Ordered(Units);

impl<'de> Deserialize<'de> for Ordered {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        struct Rows;
        impl<'de> Visitor<'de> for Rows {
            type Value = Ordered;
            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("a Report unit map")
            }
            fn visit_map<M: MapAccess<'de>>(
                self,
                mut map: M,
            ) -> std::result::Result<Ordered, M::Error> {
                let mut rows = Vec::new();
                while let Some(pair) = map.next_entry()? {
                    rows.push(pair);
                }
                Ok(Ordered(rows))
            }
        }
        d.deserialize_map(Rows)
    }
}

#[derive(Deserialize)]
struct Baseline {
    schema: String,
    source: String,
    mathlib: String,
    keys: Keys,
    units: Ordered,
    #[serde(default)]
    inherited: Vec<(String, Ordered)>,
}

impl State {
    fn previous(&self, source: &str, mathlib: &str) -> Result<Option<(Keys, Groups)>> {
        let raw = self.catalog.get();
        if raw == "null" {
            return Ok(None);
        }
        if !catalog_policy::starts_object(raw.as_bytes()) {
            return Err("Invalid Report catalog state".into());
        }
        let prior: Baseline = serde_json::from_str(raw)?;
        commit(&prior.source)?;
        if !catalog_update::bound(
            prior.schema == catalog::SCHEMA,
            prior.mathlib == mathlib,
            self.source_only,
            prior.source == source,
        ) {
            return Err("Report catalog state does not match publication".into());
        }
        let mut groups = vec![(prior.source, prior.units.0)];
        groups.extend(
            prior
                .inherited
                .into_iter()
                .map(|(origin, rows)| (origin, rows.0)),
        );
        Ok(Some((prior.keys, groups)))
    }
}

fn upload(
    value: &Value,
    source: &str,
    id: &str,
    attempt: &mut Attempt<'_>,
    wait: impl FnMut(Duration),
    environment: &impl Fn(&str) -> String,
) -> Result<bool> {
    let directory = tempfile::Builder::new()
        .prefix("report-unit-catalog-")
        .tempdir()?;
    let path = directory.path().join("catalog.json");
    let bytes = batch::canonical(value)?;
    fs::write(&path, &bytes)?;
    let batch = Batch {
        operation: "put-catalog".into(),
        directory: directory.path().to_owned(),
        source: None,
        entries: json!([{"id":id, "source":source, "path":path,
            "sha256":format!("{:x}", Sha256::digest(&bytes)),
            "bytes":bytes.len(), "verify_existing":true}]),
    };
    let receipt = batch.execute(attempt, wait, environment)?;
    let ids = receipt
        .as_array()
        .ok_or("Invalid Report publication receipt")?;
    Ok(catalog_update::confirmed(
        ids.iter().any(|item| item == id),
        ids.len(),
    ))
}

fn publish(
    input: Publication,
    attempt: &mut Attempt<'_>,
    wait: impl FnMut(Duration),
    environment: &impl Fn(&str) -> String,
) -> Result<PublicationResult> {
    request::authorize("put-catalog", false, environment)?;
    let Publication {
        source,
        mathlib,
        units,
        targets,
        present,
        facts,
        planned,
        upgrades,
        mut state,
    } = input;
    commit(&source)?;
    commit(&mathlib)?;
    let source_only = state
        .remove("source_only")
        .map(|v| serde_json::from_str::<bool>(v.get()))
        .transpose()?
        .unwrap_or(false);
    let supplied = state.remove("catalog");
    if !state.is_empty() {
        return Err("Unknown Report publication state".into());
    }
    if !catalog_update::accepts_state(
        source_only,
        supplied.is_some(),
        environment("REPORT_PUBLISHED_BACKFILL") == "true",
    ) {
        return Err("Source-only publication requires protected recovery state".into());
    }
    // A supplied null records a completed lookup that found no prior catalog.
    let catalog = match supplied {
        Some(raw) => raw,
        None => {
            let prior = Reader {
                mathlib: &mathlib,
                attempt,
                environment,
            }
            .read(None, true)?;
            match prior {
                Some(hit) => RawValue::from_string(String::from_utf8(hit.body)?)?,
                None => to_raw_value(&Value::Null)?,
            }
        }
    };
    let mut state = State {
        catalog,
        source_only,
    };
    let previous = state.previous(&source, &mathlib)?;
    let request: catalog::Request = (
        source, mathlib, units, targets, previous, present, facts, planned, upgrades,
    );
    let merged = catalog::merge(&request)?;
    // Map equality ignores insertion order. Cache bytes are sorted, while the
    // next merge must consume the original order on a confirmed update.
    let value = serde_json::to_value(&merged)?;
    let unchanged = value == serde_json::from_str::<Value>(state.catalog.get())?;
    let saved = match catalog_update::decide(
        value["units"]
            .as_object()
            .is_some_and(|rows| !rows.is_empty()),
        value["inherited"]
            .as_array()
            .is_some_and(|groups| !groups.is_empty()),
        unchanged,
    ) {
        Update::Empty => false,
        Update::Unchanged => true,
        Update::Upload => {
            let id = identity(
                &request.1,
                catalog_update::destination(source_only, &request.0),
            );
            let saved = upload(&value, &request.0, &id, attempt, wait, environment)?;
            if saved {
                state.catalog = to_raw_value(&merged)?;
            }
            saved
        }
    };
    Ok(PublicationResult { saved, state })
}

pub(crate) fn run() -> Result<()> {
    let raw: Box<RawValue> = serde_json::from_reader(io::stdin().lock())
        .map_err(|_| "Invalid Report publication request")?;
    if !catalog_policy::starts_object(raw.get().as_bytes()) {
        return Err("Expected a Report publication object".into());
    }
    let input =
        serde_json::from_str(raw.get()).map_err(|_| "Invalid Report publication request")?;
    drop(raw);
    let result = publish(input, &mut batch::invoke, thread::sleep, &|k| {
        env::var(k).unwrap_or_default()
    })?;
    let mut out = io::stdout().lock();
    serde_json::to_writer(&mut out, &result)?;
    writeln!(out)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::{
        batch::Outcome,
        service_tests::{environment, Service},
    };
    use super::*;

    const SOURCE: &str = "ad653c9183be609d7bd58c80280216b288550a80";

    fn caller() -> Publication {
        let units = [("f", "A"), ("a", "B")]
            .into_iter()
            .map(|(key, name)| {
                (
                    key.repeat(64),
                    json!({"members":[name], "id":key.repeat(64)}),
                )
            })
            .collect();
        Publication {
            source: SOURCE.into(),
            mathlib: "d".repeat(40),
            units,
            targets: BTreeMap::from([
                ("A".into(), (Some("1".repeat(64)), true)),
                ("B".into(), (Some("2".repeat(64)), true)),
            ]),
            present: BTreeSet::new(),
            facts: Keys::new(),
            planned: BTreeMap::new(),
            upgrades: vec![],
            state: BTreeMap::new(),
        }
    }

    fn reuse(state: &State) -> Publication {
        let mut input = caller();
        input.state = serde_json::from_slice(&serde_json::to_vec(state).unwrap()).unwrap();
        input
    }

    fn recovery(key: &str) -> String {
        if key == "REPORT_PUBLISHED_BACKFILL" {
            "true".into()
        } else {
            environment(key)
        }
    }

    #[test]
    fn shared_reader_runs_once_and_only_exact_confirmation_advances_the_baseline() {
        let service = Service::default();
        let mut ops = vec![];
        let mut sleeps = vec![];
        let first = publish(
            caller(),
            &mut |args, _| {
                ops.push(args[0].clone());
                if args[0] == "get-catalog-base" {
                    request::dispatch(&service, args, environment)?;
                }
                Ok(Outcome::Complete)
            },
            |d| sleeps.push(d.as_secs()),
            &environment,
        )
        .unwrap();
        assert_eq!(
            ops,
            [
                "get-catalog-base",
                "put-catalog",
                "put-catalog",
                "put-catalog"
            ]
        );
        assert_eq!(sleeps, [1, 2]);
        assert!(!first.saved);
        assert_eq!(first.state.catalog.get(), "null");

        let mut writes = 0;
        let confirmed = publish(
            reuse(&first.state),
            &mut |args, _| {
                assert_eq!(args[0], "put-catalog");
                writes += 1;
                if writes == 1 {
                    return Ok(Outcome::Timeout);
                }
                request::dispatch(&service, args, environment)?;
                // The receipt on disk survived the interrupted subprocess.
                Ok(Outcome::Interrupted)
            },
            |d| sleeps.push(d.as_secs()),
            &environment,
        )
        .unwrap();
        assert!(confirmed.saved);
        assert_eq!(writes, 2);
        assert_eq!(sleeps, [1, 2, 1]);
        let memory = confirmed.state.catalog.get();
        assert!(memory.find(&"f".repeat(64)).unwrap() < memory.find(&"a".repeat(64)).unwrap());
        let mut reordered = reuse(&confirmed.state);
        reordered.units.reverse();
        let same = publish(reordered, &mut |_, _| panic!(), |_| panic!(), &environment).unwrap();
        assert!(same.saved);
        assert_eq!(same.state.catalog.get(), memory);

        let mut reads = 0;
        let fresh = publish(
            caller(),
            &mut |args, _| {
                assert_eq!(args[0], "get-catalog-base");
                reads += 1;
                request::dispatch(&service, args, environment)?;
                Ok(Outcome::Complete)
            },
            |_| panic!(),
            &environment,
        )
        .unwrap();
        assert!(fresh.saved);
        assert_eq!(reads, 1);
        let from_disk = fresh.state.catalog.get();
        assert!(
            from_disk.find(&"a".repeat(64)).unwrap() < from_disk.find(&"f".repeat(64)).unwrap()
        );
        assert_eq!(
            serde_json::from_str::<Value>(from_disk).unwrap(),
            serde_json::from_str::<Value>(memory).unwrap()
        );
    }

    #[test]
    fn source_only_recovery_retains_its_key_and_last_confirmed_order_after_failure() {
        let mut input = caller();
        input
            .state
            .insert("source_only".into(), to_raw_value(&true).unwrap());
        input
            .state
            .insert("catalog".into(), to_raw_value(&Value::Null).unwrap());
        let expected = identity(&input.mathlib, Some(SOURCE));
        let service = Service::default();
        let saved = publish(
            input,
            &mut |args, _| {
                let rows: Value = serde_json::from_slice(&fs::read(&args[1])?)?;
                assert_eq!(rows[0]["id"], expected);
                assert_eq!(rows[0]["verify_existing"], true);
                request::dispatch(&service, args, recovery)?;
                Ok(Outcome::Complete)
            },
            |_| panic!(),
            &recovery,
        )
        .unwrap();
        assert!(saved.saved && saved.state.source_only);
        let mut changed = reuse(&saved.state);
        changed.units.pop();
        let mut attempts = 0;
        let denied = publish(
            changed,
            &mut |args, _| {
                assert_eq!(args[0], "put-catalog");
                attempts += 1;
                let rows: Value = serde_json::from_slice(&fs::read(&args[1])?)?;
                assert_eq!(rows[0]["id"], expected);
                Ok(Outcome::Interrupted)
            },
            |_| {},
            &recovery,
        )
        .unwrap();
        assert!(!denied.saved && denied.state.source_only);
        assert_eq!(attempts, 3);
        assert_eq!(denied.state.catalog.get(), saved.state.catalog.get());
        let mut wrong = reuse(&saved.state);
        wrong.source = "e".repeat(40);
        assert!(publish(wrong, &mut |_, _| panic!(), |_| panic!(), &recovery).is_err());
        assert!(publish(
            reuse(&saved.state),
            &mut |_, _| panic!(),
            |_| panic!(),
            &environment
        )
        .is_err());
    }

    #[test]
    fn empty_malformed_and_unprivileged_updates_never_write() {
        let mut empty = caller();
        empty.units.clear();
        empty
            .state
            .insert("catalog".into(), to_raw_value(&Value::Null).unwrap());
        let result = publish(empty, &mut |_, _| panic!(), |_| panic!(), &environment).unwrap();
        assert!(!result.saved);
        assert!(publish(caller(), &mut |_, _| panic!(), |_| panic!(), &|_| {
            String::new()
        })
        .is_err());
        for bad in [
            json!([]),
            json!({}),
            json!({"schema":"old","mathlib":"d".repeat(40),"source":SOURCE,"keys":{},"units":{}}),
        ] {
            let mut input = caller();
            input
                .state
                .insert("catalog".into(), to_raw_value(&bad).unwrap());
            assert!(publish(input, &mut |_, _| panic!(), |_| panic!(), &environment).is_err());
        }
        let mut missing = caller();
        missing
            .state
            .insert("source_only".into(), to_raw_value(&true).unwrap());
        assert!(publish(missing, &mut |_, _| panic!(), |_| panic!(), &recovery).is_err());
        assert!(publish(
            caller(),
            &mut |args, _| {
                assert_eq!(args[0], "get-catalog-base");
                Ok(Outcome::Interrupted)
            },
            |_| panic!(),
            &environment
        )
        .is_err());
    }
}
