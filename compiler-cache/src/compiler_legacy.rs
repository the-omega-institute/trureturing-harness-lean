//! Select rows from previously validated generation checkpoint indexes.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (key@==expected@ && same_deps)
))]
fn matches(key: &[u8], expected: &[u8], same_deps: bool) -> bool {
    same_deps && equal_bytes(key, expected)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (digest@==prior@ && same_paths)
))]
fn consistent(digest: &[u8], prior: &[u8], same_paths: bool) -> bool {
    same_paths && equal_bytes(digest, prior)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (available && prerequisites==selected)
))]
fn usable(available: bool, prerequisites: usize, selected: usize) -> bool {
    available && prerequisites == selected
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!plugin && extra==0)
))]
fn compatible(plugin: bool, extra: usize) -> bool {
    !plugin && extra == 0
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_keys::runtime::dependency_order;
    use crate::publication_policy::{commit_id, lowercase_hex};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::collections::BTreeMap;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Rows = BTreeMap<String, Value>;
    type Volumes = BTreeMap<String, u64>;

    #[derive(Deserialize)]
    struct Snapshot {
        targets: Rows,
        volumes: Volumes,
    }
    #[derive(Deserialize)]
    pub(crate) struct Request {
        source: String,
        targets: Rows,
        modules: Rows,
        snapshots: Vec<Snapshot>,
    }
    fn digest<'a>(row: &'a Value, key: &str) -> Result<&'a str> {
        row[key]
            .as_str()
            .filter(|s| lowercase_hex(s.as_bytes(), 64))
            .ok_or_else(|| format!("invalid legacy {key}").into())
    }

    fn closure(
        order: &[&str],
        graph: &BTreeMap<String, Vec<String>>,
        rows: Rows,
        volumes: &Volumes,
    ) -> Result<Snapshot> {
        let mut selected = Rows::new();
        let mut used = Volumes::new();
        let mut rows = rows;
        for &name in order {
            let Some(row) = rows.remove(name) else {
                continue;
            };
            let volume = digest(&row, "volume")?;
            let deps = &graph[name];
            let complete = deps.iter().filter(|d| selected.contains_key(*d)).count();
            let size = volumes.get(volume);
            if usable(size.is_some(), deps.len(), complete) {
                used.insert(volume.to_owned(), *size.ok_or("missing selected volume")?);
                selected.insert(name.to_owned(), row);
            }
        }
        Ok(Snapshot {
            targets: selected,
            volumes: used,
        })
    }

    // Check all matching receipts before consulting remote presence. Eviction
    // cannot resolve a contradiction between two recorded outputs.
    pub(crate) fn select(
        req: Request,
        confirm: impl FnOnce(&Volumes) -> Result<Volumes>,
    ) -> Result<Value> {
        let Request {
            source,
            targets,
            modules,
            snapshots,
        } = req;
        if !commit_id(source.as_bytes()) {
            return Err("invalid legacy source".into());
        }
        let mut graph = BTreeMap::new();
        for (name, row) in &targets {
            digest(row, "key")?;
            let deps: Vec<String> = serde_json::from_value(row["deps"].clone())?;
            graph.insert(name.clone(), deps);
        }
        let order = dependency_order(&graph)?;
        let mut rows = Rows::new();
        let mut sizes = Volumes::new();
        for snapshot in snapshots {
            for (name, row) in snapshot.targets {
                let Some(expected) = targets.get(&name) else {
                    continue;
                };
                if !matches(
                    digest(&row, "key")?.as_bytes(),
                    digest(expected, "key")?.as_bytes(),
                    row["deps"] == expected["deps"],
                ) {
                    continue;
                }
                let sha = digest(&row, "sha256")?;
                if !row["paths"]
                    .as_array()
                    .is_some_and(|a| !a.is_empty() && a.iter().all(Value::is_string))
                {
                    return Err("missing legacy artifact paths".into());
                }
                if let Some(previous) = rows.get(&name) {
                    if !consistent(
                        sha.as_bytes(),
                        digest(previous, "sha256")?.as_bytes(),
                        row["paths"] == previous["paths"],
                    ) {
                        return Err("conflicting legacy payloads".into());
                    }
                }
                let volume = digest(&row, "volume")?;
                let size = *snapshot
                    .volumes
                    .get(volume)
                    .ok_or("missing legacy volume")?;
                if !(1..=1536 * 1024 * 1024).contains(&size)
                    || sizes
                        .insert(volume.to_owned(), size)
                        .is_some_and(|old| old != size)
                {
                    return Err("invalid or conflicting volume size".into());
                }
                rows.insert(name, row);
            }
        }
        let first = closure(&order, &graph, rows, &sizes)?;
        let mut confirmed = confirm(&first.volumes)?;
        confirmed.retain(|v, size| first.volumes.get(v) == Some(size));
        let checked = closure(&order, &graph, first.targets, &confirmed)?;
        let mut selected = Rows::new();
        let mut used = Volumes::new();
        for (name, row) in checked.targets {
            let m = modules.get(&name).ok_or("missing legacy module")?;
            if compatible(
                m["plugin_input"].as_bool().ok_or("missing plugin flag")?,
                m["extra_builds"]
                    .as_array()
                    .ok_or("missing extra builds")?
                    .len(),
            ) {
                let volume = digest(&row, "volume")?;
                used.insert(volume.to_owned(), checked.volumes[volume]);
                selected.insert(name, row);
            }
        }
        Ok(json!({"source":source,"targets":selected,"volumes":used}))
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn select_rechecks_prerequisites_after_confirmation() {
    use serde_json::{Value, json};
    let a = "a".repeat(64);
    let b = "b".repeat(64);
    let va = "c".repeat(64);
    let vb = "d".repeat(64);
    let source = "f".repeat(40);
    let module = json!({"plugin_input":false,"extra_builds":[]});
    let targets = json!({"A":{"key":a,"deps":[]},"B":{"key":b,"deps":["A"]}});
    let first =
        json!({"key":a,"deps":[],"sha256":a,"volume":va,"paths":["A.olean"],"offset":0,"bytes":3});
    let second = json!({"key":b,"deps":["A"],"sha256":b,"volume":vb,"paths":["B.olean"],"offset":0,"bytes":4});
    let snap = json!({"targets":{"A":first,"B":second},"volumes":{va.clone():3,vb.clone():4}});
    let input = json!({"source":source,"targets":targets,"modules":{"A":module,"B":module},"snapshots":[snap]});
    let select = |request: &Value, available: Value| {
        runtime::select(serde_json::from_value(request.clone()).unwrap(), |sizes| {
            assert_eq!(json!(sizes), snap["volumes"]);
            Ok(serde_json::from_value(available)?)
        })
        .unwrap()
    };
    let all = select(&input, snap["volumes"].clone());
    assert_eq!(all["source"], source);
    assert_eq!(all["targets"], snap["targets"]);
    assert_eq!(all["volumes"], snap["volumes"]);
    assert_eq!(select(&input, json!({vb.clone():4}))["targets"], json!({}));
    assert_eq!(
        select(&input, json!({va.clone():3,vb.clone():7}))["targets"],
        json!({"A":first})
    );
    for (name, value) in [
        ("plugin_input", json!(true)),
        ("extra_builds", json!(["extra"])),
    ] {
        let mut req = input.clone();
        req["modules"]["B"][name] = value;
        assert_eq!(
            select(&req, snap["volumes"].clone())["volumes"],
            json!({va.clone():3})
        );
    }
    let mut changed = input.clone();
    changed["targets"]["A"]["key"] = json!(b);
    let missing = runtime::select(serde_json::from_value(changed.clone()).unwrap(), |sizes| {
        assert!(sizes.is_empty());
        Ok(sizes.clone())
    })
    .unwrap();
    assert_eq!(missing["targets"], json!({}));
    let mut duplicate = input.clone();
    duplicate["snapshots"] = json!([snap, snap]);
    assert_eq!(select(&duplicate, snap["volumes"].clone()), all);
    let reject = |request| {
        assert!(
            runtime::select(serde_json::from_value(request).unwrap(), |_| panic!(
                "invalid input reached confirmation"
            ))
            .is_err()
        );
    };
    for (field, v) in [("sha256", json!(b)), ("paths", json!(["other.olean"]))] {
        let mut req = duplicate.clone();
        req["snapshots"][1]["targets"]["A"][field] = v;
        reject(req);
    }
    duplicate["snapshots"][1]["volumes"][&va] = json!(30);
    reject(duplicate);
    changed["targets"]["A"]["deps"] = json!(["B"]);
    reject(changed);
}
