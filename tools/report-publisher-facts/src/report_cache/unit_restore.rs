//! Restore Report cache units in owner order, sharing downloads within one checkout.
#![cfg(not(verus_keep_ghost))]

use super::{
    batch::{self, Batch},
    catalog_policy, request,
    reuse::Lane,
    unit_install::Installer,
    unit_owners::Owners,
};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    io::{self, BufRead, Write},
    path::Path,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Names = BTreeSet<String>;
type Modules = BTreeMap<String, (String, Value)>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    units: Vec<(String, Value)>,
    modules: Modules,
    wanted: Names,
    addresses: Option<BTreeMap<String, Value>>,
    fact_keys: Option<BTreeMap<String, String>>,
    #[serde(default)]
    trusted_report_cache: bool,
    #[serde(default)]
    projection_receipts: bool,
}

pub(super) struct Selection<'a> {
    pub(super) units: &'a [(String, Value)],
    pub(super) wanted: &'a Names,
    pub(super) addresses: Option<&'a BTreeMap<String, Value>>,
    pub(super) fact_keys: Option<&'a BTreeMap<String, String>>,
}

// A completed miss belongs to the same request session as a completed download.
// Neither the download directory nor its receipts come from the caller.
pub(super) struct Downloads {
    directory: tempfile::TempDir,
    entries: BTreeMap<String, Option<Value>>,
}

impl Downloads {
    pub(super) fn new() -> Result<Self> {
        Ok(Self {
            directory: tempfile::Builder::new()
                .prefix("report-unit-read-")
                .tempdir()?,
            entries: BTreeMap::new(),
        })
    }

    // The ordinary worker reuses this download session across all ancestor
    // waves. A verified miss and a downloaded archive have the same lifetime.
    pub(super) fn reports(
        &mut self,
        root: &Path,
        lane: &Lane,
        rows: &[(String, Value)],
        names: &Names,
        assigned: bool,
        pending: &mut Option<crate::report_shard::InstallMask>,
    ) -> Result<Names> {
        if names.is_empty() || rows.is_empty() {
            return Ok(Names::new());
        }
        let request = report_request(
            lane,
            rows.to_vec(),
            names,
            if assigned {
                lane.scope.get("addresses").filter(|v| !v.is_null())
            } else {
                None
            },
        )?;
        let mut installer = Installer::protected(root, &request.modules, true);
        self.restore(
            &request,
            &mut |args, seconds| batch::final_read(args, seconds, pending),
            &|key| env::var(key).unwrap_or_default(),
            |file, unit, receipt, names| installer.install(file, unit, receipt, names),
        )
        .inspect_err(|_| installer.stop_reader())
    }

    fn restore(
        &mut self,
        request: &Request,
        attempt: &mut batch::Attempt<'_>,
        environment: &impl Fn(&str) -> String,
        install: impl FnMut(&Path, &Value, &Value, &Names) -> Result<Names>,
    ) -> Result<Names> {
        self.selected(
            Selection {
                units: &request.units,
                wanted: &request.wanted,
                addresses: request.addresses.as_ref(),
                fact_keys: request.fact_keys.as_ref(),
            },
            attempt,
            environment,
            install,
        )
    }

    pub(super) fn selected(
        &mut self,
        request: Selection<'_>,
        attempt: &mut batch::Attempt<'_>,
        environment: &impl Fn(&str) -> String,
        mut install: impl FnMut(&Path, &Value, &Value, &Names) -> Result<Names>,
    ) -> Result<Names> {
        let mut owners = Owners::new(
            request.units,
            request.wanted,
            request.addresses,
            request.fact_keys,
        )?;
        let mut restored = Names::new();
        loop {
            let round = owners.next(&restored);
            if round.is_empty() {
                return Ok(restored);
            }
            let operation = if request.addresses.is_some() {
                "get-unit-assigned"
            } else {
                "get-unit"
            };
            // A prior ordinary hit cannot grant the assigned reader authority.
            request::authorize(operation, false, environment)?;
            let mut selected = Vec::with_capacity(round.len());
            let mut needed = BTreeSet::new();
            for (index, members) in round {
                let unit = &request.units[index].1;
                let id = unit["id"].as_str().ok_or("Missing Report unit ID")?;
                if !self.entries.contains_key(id) {
                    needed.insert(id);
                }
                selected.push((id, unit, members));
            }
            if !needed.is_empty() {
                let entries = match &request.addresses {
                    Some(map) => {
                        let mut addresses = BTreeMap::new();
                        for id in &needed {
                            addresses.insert(
                                *id,
                                map.get(*id).ok_or("Missing assigned Report address")?,
                            );
                        }
                        json!(addresses)
                    }
                    None => json!(needed),
                };
                let batch = Batch {
                    operation: operation.into(),
                    directory: self.directory.path().into(),
                    entries,
                    source: None,
                };
                let mut hits = batch.execute(attempt, std::thread::sleep, environment)?;
                for id in needed {
                    self.entries
                        .insert(id.into(), hits.get_mut(id).map(Value::take));
                }
            }
            for (id, unit, members) in selected {
                let Some(receipt) = &self.entries[id] else {
                    continue;
                };
                let path = self.directory.path().join(format!("{id}.tar.gz"));
                match install(&path, unit, receipt, &members) {
                    Ok(names) if names.is_subset(&members) => restored.extend(names),
                    Ok(_) => {
                        return Err("Report installation returned an unrequested member".into())
                    }
                    Err(error) if error.is::<super::unit_install::Cancelled>() => {
                        return Err(error)
                    }
                    Err(error) => eprintln!("Report unit cache {id}: {error}"),
                }
            }
        }
    }
}

pub(super) fn restore_lane(
    root: &Path,
    catalog: super::catalog_resolver::Resolved,
    modules: Modules,
    attempt: &mut batch::Attempt<'_>,
    environment: &impl Fn(&str) -> String,
) -> Result<(Names, Modules)> {
    if catalog.matches.is_empty() || catalog.units.is_empty() {
        return Ok((Names::new(), modules));
    }
    let request = Request {
        units: catalog.units,
        modules,
        wanted: catalog.matches,
        addresses: None,
        fact_keys: None,
        trusted_report_cache: false,
        projection_receipts: false,
    };
    let hits = protected(root, &request, attempt, environment)?;
    Ok((hits, request.modules))
}

// Only the exact addressed hits of the protected worker are trusted.
// Projection receipts belong to the separate candidate reader.
fn assigned(lane: &Lane, names: &Names) -> Result<Option<Request>> {
    let addresses = lane
        .scope
        .get("addresses")
        .ok_or("missing assigned Report addresses")?;
    let keys = Vec::<&str>::deserialize(&lane.scope["read_units"])?;
    if keys.is_empty() || names.is_empty() {
        return Ok(None);
    }
    let mut units = Vec::with_capacity(keys.len());
    for key in keys {
        let unit = lane.plan["report_units"]
            .get(key)
            .ok_or("missing assigned Report unit")?;
        units.push((key.to_owned(), unit.clone()));
    }
    Ok(Some(report_request(lane, units, names, Some(addresses))?))
}

fn report_request(
    lane: &Lane,
    units: Vec<(String, Value)>,
    names: &Names,
    addresses: Option<&Value>,
) -> Result<Request> {
    let mut modules = BTreeMap::new();
    for name in names {
        let row = &lane.modules[name];
        let source = row[0].as_str().ok_or("missing assigned Report source")?;
        modules.insert(name.clone(), (source.to_owned(), row[2].clone()));
    }
    Ok(Request {
        units,
        modules,
        wanted: names.clone(),
        addresses: addresses.map(BTreeMap::deserialize).transpose()?,
        fact_keys: None,
        trusted_report_cache: true,
        projection_receipts: false,
    })
}

pub(super) fn restore_assigned(root: &Path, lane: &Lane, names: &Names) -> Result<Names> {
    let Some(request) = assigned(lane, names)? else {
        return Ok(Names::new());
    };
    let mut pending = None;
    protected(
        root,
        &request,
        &mut |args, seconds| batch::final_read(args, seconds, &mut pending),
        &|key| env::var(key).unwrap_or_default(),
    )
}

fn protected(
    root: &Path,
    request: &Request,
    attempt: &mut batch::Attempt<'_>,
    environment: &impl Fn(&str) -> String,
) -> Result<Names> {
    let mut installer = Installer::protected(root, &request.modules, request.trusted_report_cache);
    // Drop the downloads before the installer restores a pending signal.
    let mut downloads = Downloads::new()?;
    downloads
        .restore(
            request,
            attempt,
            environment,
            |file, unit, receipt, names| installer.install(file, unit, receipt, names),
        )
        .inspect_err(|_| {
            // A later download may fail with the previous round's Lake
            // process still waiting outside the installation guard.
            installer.stop_reader();
        })
}

pub(crate) fn run() -> Result<()> {
    let root = env::current_dir()?;
    let mut downloads = Downloads::new()?;
    let mut out = io::stdout().lock();
    let mut seen = false;
    for line in io::stdin().lock().lines() {
        let line = line?;
        if !catalog_policy::starts_object(line.as_bytes()) {
            return Err("Expected a Report unit restore object".into());
        }
        let request: Request =
            serde_json::from_str(&line).map_err(|_| "Invalid Report unit restore request")?;
        let mut installer = Installer::new(
            &root,
            &request.modules,
            request.trusted_report_cache,
            request.projection_receipts,
        );
        let restored = downloads.restore(
            &request,
            &mut batch::invoke,
            &|k| env::var(k).unwrap_or_default(),
            |file, unit, receipt, names| installer.install(file, unit, receipt, names),
        )?;
        writeln!(out, "{}", json!(restored))?;
        out.flush()?;
        seen = true;
    }
    if !seen {
        return Err("Missing Report unit restore request".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::{
        batch::Outcome,
        request::dispatch,
        service_tests::{environment, row, Service},
    };
    use super::*;
    use std::fs;

    fn input(first: &str, other: &str) -> Request {
        serde_json::from_value(json!({
            "units":[
                ["slot1",{"id":first,"members":["A"]}],
                ["slot2",{"id":other,"members":["A","B"]}]
            ],"wanted":["A","B"],"modules":{}
        }))
        .unwrap()
    }

    #[test]
    fn protected_reads_follow_the_assigned_order_and_cancel_before_a_third_attempt() -> Result<()> {
        use super::super::unit_install::Cancelled;
        let [first, next, last] = ["f", "b", "a"].map(|v| v.repeat(64));
        let mut lane = Lane {
            source: "s".into(),
            lane: 0,
            width: 1,
            targets: Value::Null,
            scope: json!({"read_units":["z","y","x"],"addresses":{
                &first:"first", &next:"next", &last:"last"
            }}),
            modules: json!({"A":["A.lean","build",{"key":"utility"}]}),
            plan: json!({"report_units":{
                "x":{"id":last,"members":["A"]},
                "y":{"id":next,"members":["A"]},
                "z":{"id":first,"members":["A","Outside"]}
            }}),
        };
        let wanted = Names::from(["A".into()]);
        let root = tempfile::tempdir()?;
        let request = assigned(&lane, &wanted)?.unwrap();
        assert!(request.trusted_report_cache);
        assert!(!request.projection_receipts);
        assert_eq!(
            request.modules["A"],
            ("A.lean".into(), json!({"key":"utility"}))
        );
        let mut attempts = Vec::new();
        let mut directory = std::path::PathBuf::new();
        let error = protected(
            root.path(),
            &request,
            &mut |args, seconds| {
                assert_eq!(seconds, 120);
                assert_eq!(args[0], "get-unit-assigned");
                attempts.push(serde_json::from_slice::<Value>(&fs::read(&args[1])?)?);
                directory = args[2].clone().into();
                if attempts.len() == 1 {
                    fs::write(directory.join("hits.json"), "{}")?;
                    return Ok(Outcome::Complete);
                }
                Err(Cancelled.into())
            },
            &environment,
        )
        .unwrap_err();
        assert!(error.is::<Cancelled>());
        assert_eq!(attempts, [json!({&first:"first"}), json!({&next:"next"})]);
        assert!(!directory.exists());
        lane.scope["addresses"] = Value::Null;
        assert!(assigned(&lane, &wanted).is_err());
        lane.scope["read_units"] = json!([]);
        assert!(assigned(&lane, &wanted)?.is_none());
        Ok(())
    }

    fn seed(remote: &Service, id: &str, bytes: &[u8]) -> String {
        let temp = tempfile::tempdir().unwrap();
        let r = row(temp.path(), id, bytes);
        let input = temp.path().join("request");
        let receipt = temp.path().join("receipt");
        fs::write(&input, json!([r]).to_string()).unwrap();
        dispatch(
            remote,
            &[
                "put-unit".into(),
                input.display().to_string(),
                receipt.display().to_string(),
            ],
            environment,
        )
        .unwrap();
        assert_eq!(
            serde_json::from_slice::<Value>(&fs::read(&receipt).unwrap()).unwrap(),
            json!([id])
        );
        format!(
            "lean-report-unit-v1-{id}-{}-{}-{}",
            r["sha256"].as_str().unwrap(),
            bytes.len(),
            r["source"].as_str().unwrap()
        )
    }

    #[test]
    fn assigned_corrupt_primary_reuses_the_other_verified_download_in_the_next_round() {
        let first = "d".repeat(64);
        let other = "a".repeat(64);
        let remote = Service::default();
        let mut r = input(&first, &other);
        r.addresses = Some(BTreeMap::from([
            (first.clone(), seed(&remote, &first, b"corrupt").into()),
            (other.clone(), seed(&remote, &other, b"valid").into()),
        ]));
        let mut downloads = Downloads::new().unwrap();
        let dir = downloads.directory.path().to_owned();
        let mut batches = 0;
        let mut offered = vec![];
        let restored = downloads
            .restore(
                &r,
                &mut |args, seconds| {
                    batches += 1;
                    assert_eq!(seconds, 120);
                    assert_eq!(args[0], "get-unit-assigned");
                    assert_eq!(fs::read(&args[1])?, batch::canonical(&r.addresses)?);
                    dispatch(&remote, args, environment)?;
                    Ok(Outcome::Complete)
                },
                &environment,
                |path, unit, receipt, names| {
                    offered.push(json!([unit["id"], names]));
                    let data = fs::read(path)?;
                    assert_eq!(data.len() as u64, receipt["bytes"].as_u64().unwrap());
                    if data == b"corrupt" {
                        return Err("invalid report manifest".into());
                    }
                    assert_eq!(data, b"valid");
                    Ok(names.clone())
                },
            )
            .unwrap();
        assert_eq!(batches, 1);
        assert_eq!(
            json!(offered),
            json!([[first, ["A"]], [other, ["B"]], [other, ["A"]]])
        );
        assert_eq!(json!(restored), json!(["A", "B"]));
        // An already cached receipt cannot authorize a PR to read assigned keys.
        assert!(downloads
            .restore(
                &r,
                &mut |_, _| panic!(),
                &|_| String::new(),
                |_, _, _, _| panic!()
            )
            .is_err());
        drop(downloads);
        assert!(!dir.exists());
    }

    #[test]
    fn negative_receipts_are_scoped_and_transport_failure_is_not_a_miss() {
        let first = "d".repeat(64);
        let other = "a".repeat(64);
        let mut r = input(&first, &other);
        r.wanted.remove("B");
        let remote = Service::default();
        let mut downloads = Downloads::new().unwrap();
        let mut batches = vec![];
        let mut fetch = |args: &[String], _: u64| -> Result<Outcome> {
            batches.push(serde_json::from_slice::<Value>(&fs::read(&args[1])?)?);
            dispatch(&remote, args, environment)?;
            Ok(Outcome::Complete)
        };
        let found = downloads
            .restore(&r, &mut fetch, &environment, |_, _, _, _| panic!())
            .unwrap();
        assert!(found.is_empty());
        assert_eq!(batches, [json!([first]), json!([other])]);
        seed(&remote, &first, b"now present");
        assert!(downloads
            .restore(
                &r,
                &mut |_, _| panic!(),
                &environment,
                |_, _, _, _| panic!()
            )
            .unwrap()
            .is_empty());
        let mut fresh = Downloads::new().unwrap();
        assert!(fresh
            .restore(
                &r,
                &mut |_, _| Ok(Outcome::Interrupted),
                &environment,
                |_, _, _, _| panic!()
            )
            .is_err());
        assert!(fresh.entries.is_empty());
        let found = fresh
            .restore(
                &r,
                &mut |args, _| {
                    dispatch(&remote, args, environment)?;
                    Ok(Outcome::Interrupted)
                },
                &environment,
                |path, _, _, names| {
                    assert_eq!(fs::read(path)?, b"now present");
                    Ok(names.clone())
                },
            )
            .unwrap();
        assert_eq!(json!(found), json!(["A"]));
    }
}
