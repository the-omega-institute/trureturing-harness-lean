//! Observe current-source compiler checkpoints without writing to the compiler Release.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// A transient failure of physical discovery alone leaves the verified unit
// inventory usable. Corrupt metadata and failed split reads stay fatal.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!quota && (status == 500 || status == 502 || status == 503 || status == 504)),
))]
fn units_only(status: u16, quota: bool) -> bool {
    !quota && matches!(status, 500 | 502 | 503 | 504)
}

// A historical split named by fingerprint alone can belong to a different
// owner of exactly the same members. A qualified address cannot.
#[cfg_attr(verus_keep_ghost, verus_spec(decision => ensures
    (decision == Some(true)) == (matches && owner),
    (decision == Some(false)) == (matches && !owner && !qualified && historical),
    decision.is_none() == (!matches || (!owner && (qualified || !historical))),
))]
fn split_owner(matches: bool, owner: bool, qualified: bool, historical: bool) -> Option<bool> {
    if !matches {
        None
    } else if owner {
        Some(true)
    } else if !qualified && historical {
        Some(false)
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{expand, Physical};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        base::Reader,
        evidence::{Checkpoints, Result},
        listing_session::remaining,
        transport::Failure,
    };
    use crate::{
        compiler_receipts::runtime::{physical_row, Physical as Claims},
        observer_io::fingerprint,
        poll::monotonic_ns,
        publication_policy::{commit_id, report_digest},
        receipt_selection::runtime::{field, strings},
    };
    use serde_json::{json, Map, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        sync::atomic::{AtomicUsize, Ordering},
        thread,
        time::{Duration, Instant},
    };

    type Rows = BTreeMap<String, Value>;
    type Asset = (String, Value);

    pub(crate) struct Physical {
        reader: Reader,
        source: String,
        origins: Map<String, Value>,
    }

    fn address(row: &Value) -> Result<&str> {
        let raw = field(row, "digest")?;
        let sha = raw.strip_prefix("sha256:").unwrap_or(raw);
        if !report_digest(sha.as_bytes()) || row["size"].as_u64().unwrap_or_default() == 0 {
            return Err("invalid physical compiler checkpoint address".into());
        }
        Ok(sha)
    }

    fn discover(result: Result<Vec<Value>>) -> Result<Vec<Value>> {
        match result {
            Err(error)
                if error.downcast_ref::<Failure>().is_some_and(|e| {
                    super::units_only(e.status.unwrap_or_default(), e.inventory_wait.is_some())
                }) =>
            {
                println!("Compiler Release inventory temporarily unavailable; using verified CI Cache unit receipts.");
                Ok(Vec::new())
            }
            result => result,
        }
    }

    // Decode each distinct manifest once. Apply observations and errors in
    // catalog order, independent of which of the four HTTP readers finishes first.
    fn read_origins(
        origins: &mut Map<String, Value>,
        assets: &[Asset],
        fetch: impl Fn(&str, &Value, &str) -> std::result::Result<Value, Failure> + Sync,
    ) -> Result<BTreeMap<String, Failure>> {
        let mut requested = BTreeSet::new();
        let mut jobs = Vec::new();
        for (tag, row) in assets {
            if let Ok(sha) = address(row) {
                if !origins.contains_key(sha) && requested.insert(sha) {
                    jobs.push((tag.as_str(), row, sha));
                }
            }
        }
        let next = AtomicUsize::new(0);
        let mut failed = BTreeMap::new();
        thread::scope(|scope| -> Result<()> {
            let mut workers = Vec::new();
            for _ in 0..jobs.len().min(4) {
                workers.push(thread::Builder::new().spawn_scoped(scope, || {
                    let mut replies = Vec::new();
                    while let Some(&(tag, row, sha)) =
                        jobs.get(next.fetch_add(1, Ordering::Relaxed))
                    {
                        replies.push((sha, fetch(tag, row, sha)));
                    }
                    replies
                })?);
            }
            for worker in workers {
                for (sha, result) in worker
                    .join()
                    .map_err(|_| "compiler manifest reader panicked")?
                {
                    match result {
                        Ok(origin) => {
                            origins.insert(sha.to_owned(), origin);
                        }
                        Err(error) => {
                            failed.insert(sha.to_owned(), error);
                        }
                    }
                }
            }
            Ok(())
        })?;
        Ok(failed)
    }

    fn checkpoints(
        plan: &Value,
        origins: &mut Map<String, Value>,
        assets: Vec<Asset>,
        fetch: impl Fn(&str, &Value, &str) -> std::result::Result<Value, Failure> + Sync,
    ) -> Result<Vec<Value>> {
        let mut failed = read_origins(origins, &assets, fetch)?;
        let mut rows = Vec::with_capacity(assets.len());
        for (version, row) in assets {
            let sha = address(&row)?;
            if let Some(error) = failed.remove(sha) {
                return Err(error.into());
            }
            let origin = origins.get(sha).ok_or("missing compiler manifest")?;
            // A cached origin is immutable. Its ownership must still agree
            // with this attempt's plan and the newly observed asset name.
            let mut descriptor = Claims::default().add(plan, origin, field(&row, "name")?)?;
            descriptor["version"] = Value::String(version);
            descriptor["sha256"] = json!(sha);
            descriptor["bytes"] = row["size"].clone();
            rows.push(descriptor);
        }
        Ok(rows)
    }

    impl Physical {
        pub(crate) fn new(deadline_ns: u64, source: &str) -> Result<Self> {
            if !commit_id(source.as_bytes()) {
                return Err("invalid compiler checkpoint source".into());
            }
            let now = Instant::now();
            let ns = remaining(monotonic_ns()?, deadline_ns, 21600 * 1_000_000_000)
                .ok_or("Release operation deadline exhausted")?;
            Ok(Self {
                source: source.to_owned(),
                reader: Reader::for_physical(now + Duration::from_nanos(ns))?,
                origins: Map::new(),
            })
        }

        pub(crate) fn origins(&self) -> Value {
            Value::Object(self.origins.clone())
        }

        fn tags(&mut self, plan: &Value) -> Result<Vec<String>> {
            let version = field(plan, "version")?;
            if plan["source"] != self.source || version != format!("lean-modules-{}", self.source) {
                return Err("compiler checkpoint plan belongs to another source".into());
            }
            self.reader.parts(version)
        }

        fn scan(&mut self, plan: &Value) -> Result<Vec<Value>> {
            let mut candidates = Vec::new();
            for tag in self.tags(plan)? {
                for row in self.reader.compiler_assets(&tag)? {
                    if field(&row, "name")?.starts_with("compiler-shard-")
                        && field(&row, "state")? == "uploaded"
                    {
                        candidates.push((tag.clone(), row));
                    }
                }
            }
            checkpoints(
                plan,
                &mut self.origins,
                candidates,
                self.reader.origin_reader(),
            )
        }

        pub(crate) fn checkpoints(&mut self, plan: &Value) -> Result<Vec<Value>> {
            discover(self.scan(plan))
        }

        pub(crate) fn splits(&mut self, ready: &Value) -> Result<Rows> {
            let wanted = split_files(ready)?;
            let mut result = Rows::new();
            for tag in self.tags(ready)? {
                let rows = self.reader.compiler_assets(&tag)?;
                select_splits(ready, &wanted, &mut result, &rows, |name, row| {
                    self.reader.compiler_split(&tag, name, row)
                })?;
            }
            Ok(result)
        }

        pub(crate) fn noncoherent(&mut self, plan: &Value) -> Result<Rows> {
            let mut scoped = plan.clone();
            expand(&mut scoped, self.splits(plan)?)?;
            let expected = partial_files(&scoped)?;
            let mut result = Rows::new();
            // Partials are a second, fresh observation after split discovery.
            for tag in self.tags(&scoped)? {
                for row in self.reader.compiler_assets(&tag)? {
                    let name = field(&row, "name")?;
                    let Some((group, shard)) = expected.get(name) else {
                        continue;
                    };
                    let Some(sha) = self.reader.compiler_partial(
                        &tag,
                        name,
                        &row,
                        field(shard, "fingerprint")?,
                    )?
                    else {
                        continue;
                    };
                    let mut candidate = shard.clone();
                    candidate["version"] = json!(tag);
                    candidate["sha256"] = json!(sha);
                    candidate["bytes"] = row["size"].clone();
                    if result.entry(group.clone()).or_insert(candidate)["sha256"] != sha {
                        return Err(
                            format!("conflicting partials for module shard: {group}").into()
                        );
                    }
                }
            }
            Ok(result)
        }
    }

    fn shards(plan: &Value) -> Result<&Map<String, Value>> {
        plan["shards"]
            .as_object()
            .ok_or_else(|| "missing compiler shards".into())
    }

    fn partial_files(plan: &Value) -> Result<BTreeMap<String, (String, Value)>> {
        let mut expected = BTreeMap::new();
        for (group, row) in shards(plan)? {
            expected.insert(
                field(row, "asset")?.to_owned(),
                (group.clone(), row.clone()),
            );
            if row.get("assembly").is_none() {
                let key = format!("{}-{group}", field(plan, "mathlib")?);
                let legacy = format!("{key}.tar.gz");
                let mut old = row.clone();
                old["asset"] = json!(legacy);
                old["key"] = json!(key);
                expected.entry(legacy).or_insert((group.clone(), old));
            }
        }
        Ok(expected)
    }

    fn split_files(plan: &Value) -> Result<BTreeMap<String, (&str, bool)>> {
        let mut files = BTreeMap::new();
        for (group, row) in shards(plan)? {
            let fp = field(row, "fingerprint")?;
            let mut inputs = vec![json!(group), json!(fp)];
            if let Some(assembly) = row.get("assembly") {
                inputs.push(assembly.clone());
            } else {
                files.insert(format!("split-{fp}.json"), (group.as_str(), false));
            }
            let id = fingerprint(&Value::Array(inputs))?;
            files.insert(format!("split-{id}.json"), (group.as_str(), true));
        }
        Ok(files)
    }

    fn select_splits(
        plan: &Value,
        wanted: &BTreeMap<String, (&str, bool)>,
        result: &mut Rows,
        rows: &[Value],
        mut fetch: impl FnMut(&str, &Value) -> Result<Value>,
    ) -> Result<()> {
        let mut matches = Vec::new();
        for row in rows {
            let name = field(row, "name")?;
            if let Some(&(group, qualified)) = wanted.get(name) {
                matches.push((group, qualified, name, row));
            }
        }
        matches.sort_by_key(|(_, qualified, _, _)| !*qualified);
        for (group, qualified, name, row) in matches {
            if result.contains_key(group)
                || row["state"] != "uploaded"
                || !row["size"]
                    .as_u64()
                    .is_some_and(|n| (1..=134217728).contains(&n))
            {
                continue;
            }
            let split = fetch(name, row)?;
            let shard = &plan["shards"][group];
            let owner = field(&split, "group")?;
            let names = split_members(&split["layout"])?;
            let matches = split["fingerprint"] == shard["fingerprint"]
                && split["assembly"] == shard["assembly"]
                && shard["members"] == json!(names);
            let historical = names.iter().all(|n| {
                *n == owner
                    || n.strip_prefix(owner)
                        .is_some_and(|suffix| suffix.starts_with('.'))
            });
            match super::split_owner(matches, owner == group, qualified, historical) {
                Some(true) => {
                    result.insert(group.to_owned(), split["layout"].clone());
                }
                Some(false) => (),
                None => return Err(format!("split differs from plan for {group}").into()),
            }
        }
        Ok(())
    }

    fn split_members(layout: &Value) -> Result<Vec<&str>> {
        let mut names = Vec::new();
        for child in layout.as_object().ok_or("invalid split layout")?.values() {
            names.extend(strings(child)?);
        }
        names.sort_unstable();
        Ok(names)
    }

    pub(crate) fn expand(plan: &mut Value, splits: Rows) -> Result<()> {
        for (group, layout) in splits {
            let original = plan["shards"]
                .as_object_mut()
                .ok_or("invalid shards")?
                .remove(&group)
                .ok_or("missing split group")?;
            if original["members"] != json!(split_members(&layout)?) {
                return Err(format!("split layout differs from group membership: {group}").into());
            }
            for (child, members) in layout.as_object().ok_or("invalid split layout")? {
                if plan["shards"].get(child).is_some() {
                    return Err(format!("split shard name collision: {child}").into());
                }
                let mut names = strings(members)?;
                names.sort_unstable();
                let mut row = physical_row(plan, child, &json!(names))?;
                row["asset"] = row["key"].clone();
                plan["shards"][child] = row;
                for name in names {
                    plan["targets"][name]["shard"] = json!(child);
                }
            }
        }
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn plan() -> Value {
            json!({
                "schema":"lean-module-shards-v1", "mathlib":"m", "mathlib_version":"v",
                "targets":{"A":{"key":"a","shard":"G"}, "B":{"key":"b","shard":"G"}},
                "shards":{"G":{"members":["A","B"],"fingerprint":"fp","asset":"v-G.tar.gz"}},
                "compiler_dag":{"units":{"seed":{"members":["A"]}}}
            })
        }

        #[test]
        fn cached_origin_is_rebound_to_every_fresh_catalog_and_plan() -> Result<()> {
            let mut plan = plan();
            let output = "c".repeat(64);
            let digest = "d".repeat(64);
            let origin = json!({"group":"G", "members":["A"],
                "origins":{"seed":["b".repeat(64),output,123]}});
            let shard = physical_row(&plan, "G", &json!(["A"]))?;
            let assembly = fingerprint(&json!([shard["fingerprint"], [["A", output]]]))?;
            let id = fingerprint(&json!([shard["key"], assembly]))?;
            let asset = json!({"name":format!("compiler-shard-{id}.tar.gz"),
                               "digest":format!("sha256:{digest}"),"size":450});
            let assets = vec![("first".into(), asset.clone()), ("second".into(), asset)];
            let calls = AtomicUsize::new(0);
            let mut cache = Map::new();
            let result = checkpoints(&plan, &mut cache, assets.clone(), |_, _, _| {
                calls.fetch_add(1, Ordering::Relaxed);
                Ok(origin.clone())
            })?;
            assert_eq!(calls.load(Ordering::Relaxed), 1);
            assert_eq!(result[0]["version"], "first");
            assert_eq!(result[1]["version"], "second");
            assert_eq!(result[0]["bytes"], 450);
            assert_eq!(cache[&digest], origin);
            assert_eq!(
                checkpoints(&plan, &mut cache, assets.clone(), |_, _, _| panic!(
                    "already observed"
                ))?,
                result
            );
            plan["targets"]["A"]["key"] = json!("different");
            assert!(checkpoints(&plan, &mut cache, assets, |_, _, _| panic!(
                "already observed"
            ))
            .is_err());
            Ok(())
        }

        #[test]
        fn only_physical_inventory_http_failures_allow_unit_only_work() {
            for code in [500, 502, 503, 504] {
                assert!(discover(Err(Failure::http(code).into()))
                    .unwrap()
                    .is_empty());
            }
            for code in [401, 403, 404, 429, 501, 505] {
                assert!(discover(Err(Failure::http(code).into())).is_err());
            }
            let mut quota = Failure::http(503);
            quota.inventory_wait = Some(Duration::from_secs(100));
            assert!(discover(Err(quota.into())).is_err());
            assert!(discover(Err(Failure::interrupted().into())).is_err());
            assert!(discover(Err("HTTP 503: malformed manifest".into())).is_err());
            let mut origins = Map::new();
            let rows = vec![
                ("one".into(), json!({"digest":"not-a-digest","size":42})),
                ("two".into(), json!({"digest":"a".repeat(64),"size":1})),
            ];
            let result = checkpoints(&plan(), &mut origins, rows, |_, _, _| {
                Err(Failure::http(500))
            });
            assert_eq!(
                discover(result).unwrap_err().to_string(),
                "invalid physical compiler checkpoint address"
            );
        }

        #[test]
        fn qualified_split_precedes_legacy_and_updates_target_owners() -> Result<()> {
            let mut plan = plan();
            let files = split_files(&plan)?;
            let id = fingerprint(&json!(["G", "fp"]))?;
            let qualified = format!("split-{id}.json");
            let assets = [
                json!({"name":"split-fp.json","size":15,"state":"uploaded"}),
                json!({"name":qualified,"size":15,"state":"uploaded"}),
            ];
            let mut result = Rows::new();
            let layout = json!({"G.One":["A"],"G.Two":["B"]});
            let split = json!({"group":"G","fingerprint":"fp","layout":layout});
            select_splits(&plan, &files, &mut result, &assets, |name, _| {
                assert_eq!(name, qualified);
                Ok(split.clone())
            })?;
            select_splits(&plan, &files, &mut result, &assets, |_, _| {
                panic!("already selected")
            })?;
            assert_eq!(result["G"], layout);
            expand(&mut plan, result)?;
            assert_eq!(plan["targets"]["A"]["shard"], "G.One");
            assert_eq!(plan["targets"]["B"]["shard"], "G.Two");
            assert!(plan["shards"].get("G").is_none());
            let partials = partial_files(&plan)?;
            assert_eq!(partials["m-G.One.tar.gz"].1["key"], "m-G.One");
            assert_eq!(partials["v-G.One.tar.gz"].1["key"], "v-G.One.tar.gz");
            Ok(())
        }

        #[test]
        fn split_contradictions_are_terminal_even_if_units_are_available() -> Result<()> {
            let mut plan = plan();
            plan["shards"]["G"]["assembly"] = json!("selected");
            let files = split_files(&plan)?;
            assert_eq!(files.len(), 1);
            let name = files.keys().next().unwrap();
            let rows = [json!({"name":name,"size":2,"state":"uploaded"})];
            for (owner, assembly, layout) in [
                ("G", "other", json!({"A":["A","B"]})),
                ("G", "selected", json!({"A":["A"]})),
                ("A", "selected", json!({"A":["A","B"]})),
            ] {
                assert!(select_splits(&plan, &files, &mut Rows::new(), &rows, |_,_| {
                    Ok(json!({"group":owner,"assembly":assembly,"fingerprint":"fp","layout":layout}))
                }).is_err());
            }
            let error = select_splits(&plan, &files, &mut Rows::new(), &rows, |_, _| {
                Err(Failure::http(503).into())
            })
            .unwrap_err();
            assert_eq!(error.downcast_ref::<Failure>().unwrap().status, Some(503));
            Ok(())
        }
    }
}
