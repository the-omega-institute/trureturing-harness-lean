//! Project checked compiler receipts and fresh Report evidence into one worker wave.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (source@ == planned@ && mathlib@ == revision@ && 1 <= workers <= 64),
))]
fn compatible(
    source: &[u8],
    planned: &[u8],
    mathlib: &[u8],
    revision: &[u8],
    workers: usize,
) -> bool {
    crate::inspector_rows::equal_bytes(source, planned)
        && crate::inspector_rows::equal_bytes(mathlib, revision)
        && crate::archives::dispatch_capacity(workers, 0)
}

// None means the baseline has not been read. A confirmed miss is a real
// baseline, retained across failed merges in exactly the same way as a hit.
#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub(crate) struct Catalog<T> {
    source: String,
    baseline: Option<T>,
    confirmed: Option<String>,
    next_write: u128,
}

struct Attempt {
    signature: String,
    next_write: u128,
}

impl<T> Catalog<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(attempt => ensures
        self.source@ == source@,
        self.baseline == if old(self).source@ == source@ { old(self).baseline } else { None::<T> },
        self.confirmed == old(self).confirmed,
        self.next_write == old(self).next_write,
        attempt.is_some() <==> now >= old(self).next_write
            && !(old(self).confirmed matches Some(prior) && prior@ == signature@),
        attempt matches Some(a) ==> a.signature == signature && a.next_write == now as int + 300000000000int,
    ))]
    fn begin(&mut self, source: &str, now: u64, signature: String) -> Option<Attempt> {
        let selected = source.to_owned();
        if self.source != selected {
            self.source = selected;
            self.baseline = None;
        }
        if (now as u128) < self.next_write {
            return None;
        }
        if let Some(prior) = &self.confirmed {
            if *prior == signature {
                return None;
            }
        }
        Some(Attempt {
            signature,
            next_write: now as u128 + 300_000_000_000,
        })
    }

    // An unconfirmed attempt consumes the interval but cannot suppress a retry.
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures
        self.source == old(self).source, self.baseline == old(self).baseline,
        self.next_write == attempt.next_write,
        self.confirmed == if *receipt == Ok::<bool, E>(true) {
            Some(attempt.signature)
        } else { old(self).confirmed },
    ))]
    fn finish<E>(&mut self, attempt: Attempt, receipt: &Result<bool, E>) {
        if matches!(receipt, Ok(true)) {
            self.confirmed = Some(attempt.signature);
        }
        self.next_write = attempt.next_write;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(value => ensures
    value.is_some() <==> (1 <= count <= 64),
    value.is_some() ==> value.unwrap() == count,
))]
fn shard_limit(count: usize) -> Option<usize> {
    if count > 0 && count <= 64 {
        Some(count)
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{Exchange, Wave};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{observer_io, owner_layout, poll, units, wave};
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env, fs,
        path::Path,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Keys = BTreeMap<String, String>;
    type Graph = BTreeMap<String, BTreeSet<String>>;

    pub(crate) trait Exchange {
        fn request(&mut self, verb: &str, input: &Value) -> Result<Value>;
        fn deadline_ns(&self) -> u64;
        fn monotonic_ns(&self) -> Result<u64> {
            poll::monotonic_ns()
        }
    }

    pub(crate) type Wave = super::Catalog<Value>;

    fn select(
        plan: &Value,
        targets: &Value,
        receipts: &[(String, Value)],
        facts: &Keys,
    ) -> Result<Vec<Value>> {
        let mathlib = plan["mathlib"].as_str().ok_or("missing compiler Mathlib")?;
        let mut rows = Vec::with_capacity(receipts.len());
        for (key, receipt) in receipts {
            let members = Vec::<&str>::deserialize(&plan["compiler_dag"]["units"][key]["members"])?;
            let mut inputs = Vec::with_capacity(members.len());
            for name in members {
                let target = targets.get(name).ok_or("missing compiler unit member")?;
                inputs.push((
                    name.to_owned(),
                    target.get("report_inputs").is_some(),
                    target["key"].as_str().map(str::to_owned),
                    facts.get(name).cloned(),
                ));
            }
            rows.push((key.clone(), inputs, receipt.clone()));
        }
        units::project(true, mathlib, rows)
    }

    #[derive(Default)]
    struct Listing {
        cached: Keys,
        present: Vec<String>,
    }

    fn listing(units: &[Value], runtime: &mut impl Exchange) -> Result<Listing> {
        if units.is_empty() {
            return Ok(Listing::default());
        }
        let keys: Vec<_> = units
            .iter()
            .map(|pair| (&pair[0], &pair[1]["id"]))
            .collect();
        let reply = runtime.request(
            "report-cache-listing",
            &json!({
                "units":true,"backfill":false,"keys":keys,"deadline_ns":runtime.deadline_ns()
            }),
        )?;
        let invalid = "invalid report-cache-listing response";
        let pairs = Vec::<(String, String)>::deserialize(&reply["cached"]).map_err(|_| invalid)?;
        let present = Vec::<String>::deserialize(&reply["present"]).map_err(|_| invalid)?;
        Ok(Listing {
            cached: pairs.into_iter().collect(),
            present,
        })
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Evidence {
        previous: Vec<String>,
        legacy: Vec<String>,
        published: Vec<String>,
    }

    fn evidence(
        source: &str,
        mathlib: &str,
        keys: &Keys,
        paired: &Value,
        runtime: &mut impl Exchange,
    ) -> Result<Evidence> {
        let reply = runtime.request(
            "report-wave-evidence",
            &json!({
                "source":source,"mathlib":mathlib,"keys":keys,"physical":paired,
                "deadline_ns":runtime.deadline_ns(),
            }),
        )?;
        let invalid = "invalid report-wave-evidence response";
        if !reply.is_object() {
            return Err(invalid.into());
        }
        let mut values: Evidence = serde_json::from_value(reply).map_err(|_| invalid)?;
        for names in [
            &mut values.previous,
            &mut values.legacy,
            &mut values.published,
        ] {
            names.sort_unstable();
            if names.windows(2).any(|w| w[0] == w[1]) {
                return Err(invalid.into());
            }
        }
        Ok(values)
    }

    fn module_rows(inventory: &Value) -> Result<Value> {
        let modules = inventory["modules"]
            .as_object()
            .ok_or("missing Report inventory")?;
        let mut rows = serde_json::Map::new();
        for (name, module) in modules {
            let utility = inventory["reported"]
                .get(name)
                .and_then(Value::as_str)
                .and_then(|alias| inventory["utilities"].get(alias));
            let source = module["source"]
                .as_str()
                .ok_or("missing Report source path")?;
            let build = module["build"]
                .as_str()
                .ok_or("missing Report build path")?;
            rows.insert(name.clone(), json!([source, build, utility]));
        }
        Ok(Value::Object(rows))
    }

    fn batch_size(raw: Option<&str>) -> Result<usize> {
        crate::coordinator::positive_count(raw.filter(|s| !s.is_empty()).unwrap_or("4"))
            .and_then(super::shard_limit)
            .ok_or_else(|| "report shards per batch must be between 1 and 64".into())
    }

    fn fact_graph(root: &Path, targets: &Value, keys: &Keys) -> Result<(Keys, Graph)> {
        // All source-pinned Report shard readers accept report_facts. Older
        // checkouts can still lack the corresponding Inspector producer.
        if !root.join("tools/lean-inspector/cached_roots.py").is_file() {
            return Ok((Keys::new(), Graph::new()));
        }
        let pin = root.join("Meta/tools-release.json");
        let producer = if pin.is_file() {
            let row: Value = serde_json::from_reader(fs::File::open(pin)?)?;
            Some(
                row["sha256"]
                    .as_str()
                    .ok_or("missing producer digest")?
                    .to_owned(),
            )
        } else {
            None
        };
        let mut imports = Graph::new();
        let mut reports = Graph::new();
        for (name, row) in targets.as_object().ok_or("missing Report targets")? {
            imports.insert(name.clone(), BTreeSet::<String>::deserialize(&row["deps"])?);
            if let Some(inputs) = row.get("report_inputs") {
                reports.insert(name.clone(), BTreeSet::<String>::deserialize(inputs)?);
            }
        }
        crate::inputs::fact_inputs(&producer, &imports, &reports, keys)
    }

    // The signature records selected identities and responding compiler
    // slots. A different address for the same hit does not trigger a write.
    fn signature(source: &str, units: &[Value], cached: &Keys) -> Result<String> {
        let mut ids = units
            .iter()
            .map(|row| row[1]["id"].as_str().ok_or("missing Report unit ID"))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        ids.sort_unstable();
        observer_io::fingerprint(&json!([source, ids, cached.keys().collect::<Vec<_>>()]))
    }

    struct Publication<'a> {
        source: &'a str,
        mathlib: &'a str,
        units: &'a [Value],
        targets: &'a Value,
        planned: &'a Value,
        facts: &'a Keys,
        listing: &'a Listing,
    }

    impl Publication<'_> {
        fn request(&self, baseline: &Value) -> Result<Value> {
            let mut names = BTreeSet::new();
            let mut plans = BTreeMap::new();
            for pair in self.units {
                names.extend(Vec::<&str>::deserialize(&pair[1]["members"])?);
            }
            if !baseline.is_null() {
                let mut groups = vec![&baseline["units"]];
                if let Some(inherited) = baseline.get("inherited") {
                    let invalid = "invalid inherited Report catalog group";
                    for pair in inherited.as_array().ok_or(invalid)? {
                        let [origin, rows] = pair.as_array().ok_or(invalid)?.as_slice() else {
                            return Err(invalid.into());
                        };
                        if !crate::policy::report_hex(
                            origin.as_str().ok_or(invalid)?.as_bytes(),
                            40,
                        ) {
                            return Err("invalid inherited Report catalog source".into());
                        }
                        groups.push(rows);
                    }
                }
                for rows in groups {
                    for (key, row) in rows.as_object().ok_or("invalid Report catalog units")? {
                        names.extend(Vec::<&str>::deserialize(&row["members"])?);
                        // Retain facts even outside the declared members for validation.
                        if let Some(facts) = row["facts"].as_object() {
                            names.extend(facts.keys().map(String::as_str));
                        }
                        if let Some(plan) = self.planned.get(key) {
                            let members = &plan["members"];
                            names.extend(Vec::<&str>::deserialize(members)?);
                            plans.insert(key, members);
                        }
                    }
                }
            }
            let mut targets = BTreeMap::new();
            let mut facts = BTreeMap::new();
            for name in names {
                if let Some(row) = self.targets.get(name) {
                    targets.insert(name, (&row["key"], row.get("report_inputs").is_some()));
                }
                if let Some(digest) = self.facts.get(name) {
                    facts.insert(name, digest);
                }
            }
            Ok(json!({
                "source":self.source,"mathlib":self.mathlib,"units":self.units,
                "targets":targets,"present":self.listing.present,"facts":facts,
                "planned":plans,"upgrades":[]
            }))
        }
    }

    impl Wave {
        fn publish(
            &mut self,
            input: &Publication<'_>,
            runtime: &mut impl Exchange,
        ) -> Result<bool> {
            // Keep the first read under the owner lock, including an explicit
            // miss, even if a later merge or upload fails.
            if self.baseline.is_none() {
                let catalog = runtime.request(
                    "report-read-catalog",
                    &json!({
                        "mode":"read","mathlib":input.mathlib,"source":null,"for_publication":true
                    }),
                )?;
                let mut state = json!({});
                state["catalog"] = catalog;
                self.baseline = Some(state);
            }
            let baseline = self
                .baseline
                .as_mut()
                .ok_or("missing Report catalog state")?;
            let mut request = input.request(&baseline["catalog"])?;
            request["state"] = baseline.take();
            let reply = runtime.request("report-publish-catalog", &request);
            *baseline = request["state"].take();
            let mut reply = reply?;
            let saved = reply["saved"]
                .as_bool()
                .ok_or("invalid Report catalog receipt")?;
            let Value::Object(state) = reply["state"].take() else {
                return Err("invalid Report catalog state".into());
            };
            if !state.contains_key("catalog") {
                return Err("missing Report catalog baseline".into());
            }
            baseline
                .as_object_mut()
                .ok_or("missing Report catalog state")?
                .extend(state);
            Ok(saved)
        }

        fn update(&mut self, input: &Publication<'_>, runtime: &mut impl Exchange) -> Result<()> {
            if input.units.is_empty() {
                return Ok(());
            }
            let now = runtime.monotonic_ns()?;
            let current = signature(input.source, input.units, &input.listing.cached)?;
            if let Some(attempt) = self.begin(input.source, now, current) {
                let receipt = self.publish(input, runtime);
                self.finish(attempt, &receipt);
                if let Err(error) = receipt {
                    if error
                        .downcast_ref::<std::io::Error>()
                        .is_some_and(|e| e.kind() == std::io::ErrorKind::Interrupted)
                    {
                        return Err(error);
                    }
                    println!("Report unit catalog unavailable: {error}");
                }
            }
            Ok(())
        }

        #[allow(clippy::too_many_arguments)]
        pub(crate) fn build(
            &mut self,
            root: &Path,
            layout: &Value,
            plan: &Value,
            inventory: &Value,
            workers: usize,
            excluded: &[String],
            available: &[String],
            paired: &Value,
            receipts: &[(String, Value)],
            runtime: &mut impl Exchange,
        ) -> Result<Value> {
            let source = layout["source"].as_str().ok_or("missing Report source")?;
            let mathlib = layout["mathlib"].as_str().ok_or("missing Report Mathlib")?;
            if !super::compatible(
                source.as_bytes(),
                plan["source"]
                    .as_str()
                    .ok_or("missing compiler source")?
                    .as_bytes(),
                mathlib.as_bytes(),
                plan["mathlib"]
                    .as_str()
                    .ok_or("missing compiler Mathlib")?
                    .as_bytes(),
                workers,
            ) {
                return Err("Report wave differs from its compiler plan or worker capacity".into());
            }
            let targets = &inventory["targets"];
            let keys = owner_layout::keys(targets)?;
            let dag = &plan["compiler_dag"];
            let (facts, parents, units) = if dag["coherent"] == true {
                let (facts, parents) = fact_graph(root, targets, &keys)?;
                let selected = select(plan, targets, receipts, &facts)?;
                (facts, parents, selected)
            } else {
                (Keys::new(), Graph::new(), Vec::new())
            };
            let listing = listing(&units, runtime)?;
            let observed = evidence(source, mathlib, &keys, paired, runtime)?;
            self.update(
                &Publication {
                    source,
                    mathlib,
                    units: &units,
                    targets,
                    planned: &dag["units"],
                    facts: &facts,
                    listing: &listing,
                },
                runtime,
            )?;
            let raw = env::var("LEAN_REPORT_SHARDS_PER_BATCH").ok();
            let limit = batch_size(raw.as_deref())?;
            let previous = observed
                .previous
                .iter()
                .chain(&observed.legacy)
                .collect::<BTreeSet<_>>()
                .len();
            let mut input = json!({
                "workers":workers,"shards_per_batch":limit,
                "available":available.iter().collect::<BTreeSet<_>>(),
                "exclude":excluded.iter().collect::<BTreeSet<_>>(),
                "cached":listing.cached,"paired":paired,"published":observed.published,
                "previous":observed.previous,"legacy":observed.legacy,
                "facts":facts,"fact_parents":parents,
            });
            input["units"] = Value::Array(units);
            input["modules"] = module_rows(inventory)?;
            let mut dependencies = serde_json::Map::new();
            for (name, row) in targets.as_object().ok_or("missing Report targets")? {
                let mut fields = json!({"deps":row["deps"]});
                if let Some(inputs) = row.get("report_inputs") {
                    fields["report_inputs"] = inputs.clone();
                }
                dependencies.insert(name.clone(), fields);
            }
            input["targets"] = Value::Object(dependencies);
            let output = wave::project(&input)?;
            let lanes = output["lanes"].as_array().ok_or("missing Report lanes")?;
            let count: usize = lanes
                .iter()
                .filter_map(|lane| lane["modules"].as_array())
                .map(Vec::len)
                .sum();
            let [_, _, cached, published] = <[u64; 4]>::deserialize(&output["observation"])?;
            println!("Assigned {count} ready report modules to {} workers; {cached} modules in Actions Cache, {previous} restorable from Releases, {published} physical shards already uploaded.",lanes.len());
            Ok(output)
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::collections::VecDeque;

        #[derive(Default)]
        struct Mock {
            now: u64,
            calls: Vec<(String, Value)>,
            replies: VecDeque<Result<Value>>,
        }

        impl Exchange for Mock {
            fn request(&mut self, verb: &str, input: &Value) -> Result<Value> {
                self.calls.push((verb.into(), input.clone()));
                self.replies.pop_front().expect("unexpected publisher call")
            }
            fn deadline_ns(&self) -> u64 {
                1_000 + self.calls.len() as u64
            }
            fn monotonic_ns(&self) -> Result<u64> {
                Ok(self.now)
            }
        }

        #[test]
        fn selects_report_members_in_receipt_order_and_binds_their_parent_facts() -> Result<()> {
            let root = tempfile::tempdir()?;
            let source = "a".repeat(40);
            let mathlib = "b".repeat(40);
            let pin = "3".repeat(64);
            let a = "4".repeat(64);
            let b = "5".repeat(64);
            let first = "e".repeat(64);
            let second = "d".repeat(64);
            let support = "c".repeat(64);
            let inventory = json!({
                "targets":{
                    "A":{"deps":[],"report_inputs":["A"],"key":a},
                    "Support":{"deps":["A"]},
                    "B":{"deps":["Support"],"report_inputs":["B"],"key":b}
                },
                "modules":{"A":{"source":"A.lean","build":"out"},"B":{"source":"B.lean","build":"out"}},
                "reported":{"B":"bound"},"utilities":{"bound":{"claimModule":"Support"}}
            });
            let layout = json!({"source":source,"mathlib":mathlib});
            let plan = json!({"source":source,"mathlib":mathlib,"compiler_dag":{
                "coherent":true,"units":{
                    (first.clone()):{"members":["B"]},(second.clone()):{"members":["A"]},
                    (support.clone()):{"members":["Support"]}
                }
            }});
            let receipts = vec![
                (first.clone(), json!({"sha256":a,"bytes":20})),
                (support, Value::Null),
                (second.clone(), json!({"sha256":b,"bytes":30})),
            ];
            let targets = &inventory["targets"];
            let keys = owner_layout::keys(targets)?;
            assert!(fact_graph(root.path(), targets, &keys)?.0.is_empty());
            fs::create_dir_all(root.path().join("tools/lean-inspector"))?;
            fs::write(root.path().join("tools/lean-inspector/cached_roots.py"), "")?;
            fs::create_dir(root.path().join("Meta"))?;
            fs::write(
                root.path().join("Meta/tools-release.json"),
                json!({"sha256":pin}).to_string(),
            )?;
            let mut runtime = Mock::default();
            runtime.replies.extend([
                Ok(json!({"cached":[],"present":[]})),
                Ok(json!({"legacy":["B"],"previous":["A"],"published":[]})),
                Ok(Value::Null),
                Ok(json!({"state":{"catalog":null},"saved":false})),
            ]);
            let output = Wave::default().build(
                root.path(),
                &layout,
                &plan,
                &inventory,
                2,
                &[],
                &[],
                &json!({}),
                &receipts,
                &mut runtime,
            )?;
            let parent =
                observer_io::fingerprint(&json!(["lean-report-root-facts-v1", pin, "A", a, []]))?;
            let child = observer_io::fingerprint(&json!([
                "lean-report-root-facts-v1",
                pin,
                "B",
                b,
                [["A", parent]]
            ]))?;
            assert_eq!(output["observation"], json!([2, 0, 0, 0]));
            let reuse = &output["reuse"];
            assert_eq!(reuse["fact_parents"], json!({"B":{"A":parent},"A":{}}));
            assert_eq!(reuse["units"][&first]["facts"], json!({"B":child}));
            assert_eq!(
                reuse["modules"]["B"],
                json!(["B.lean","out",{"claimModule":"Support"}])
            );
            assert_eq!(output["lanes"][0]["legacy"], json!(["B"]));
            assert_eq!(output["lanes"][0]["previous"], json!(["A"]));
            assert_eq!(
                runtime
                    .calls
                    .iter()
                    .map(|(verb, _)| verb.as_str())
                    .collect::<Vec<_>>(),
                [
                    "report-cache-listing",
                    "report-wave-evidence",
                    "report-read-catalog",
                    "report-publish-catalog"
                ]
            );
            assert_eq!(
                runtime.calls[0].1,
                json!({"units":true,"backfill":false,"deadline_ns":1000,
                "keys":[[first,reuse["units"][&first]["id"]],[second,reuse["units"][&second]["id"]]]})
            );
            assert_eq!(
                runtime.calls[1].1,
                json!({"source":source,"mathlib":mathlib,"keys":keys,
                "physical":{},"deadline_ns":1001})
            );
            assert_eq!(
                runtime.calls[2].1,
                json!({"mode":"read","source":null,"mathlib":mathlib,"for_publication":true})
            );
            assert_eq!(runtime.calls[3].1["state"], json!({"catalog":null}));
            assert_eq!(runtime.calls[3].1["facts"], json!({"A":parent,"B":child}));
            Ok(())
        }

        #[test]
        fn catalog_keeps_first_read_across_failed_writes_and_limits_refreshes() -> Result<()> {
            let mut wave = Wave::default();
            let mut runtime = Mock::default();
            let listing = Listing::default();
            let facts = Keys::from([("Other".into(), "extra".into())]);
            let baseline = json!({"units":{},"inherited":[["d".repeat(40),
                {"old":{"members":["B"],"facts":{"Other":"stale"}}}]]});
            runtime.replies.extend([
                Ok(baseline.clone()),
                Err("unavailable".into()),
                Ok(json!({"saved":false,"state":{"catalog":baseline}})),
                Ok(json!({"saved":true,"state":{"catalog":{"units":{}}}})),
                Err(std::io::Error::from(std::io::ErrorKind::Interrupted).into()),
            ]);
            let targets = json!({"B":{"key":"b","report_inputs":["B"]},"Sibling":{"key":"s"},
                "A":{"key":"a","report_inputs":["A"]},"Extra":{"key":"ignored"}});
            let planned = json!({"old":{"members":["B","Sibling"]}});
            let selected = vec![json!(["unit",{"members":["A"],"id":"identity"}])];
            let mut input = Publication {
                source: "source",
                mathlib: "mathlib",
                units: &selected,
                targets: &targets,
                planned: &planned,
                facts: &facts,
                listing: &listing,
            };
            for (time, calls) in [(0, 2), (299, 2), (300, 3), (301, 3), (600, 4), (900, 4)] {
                runtime.now = time * 1_000_000_000;
                wave.update(&input, &mut runtime)?;
                assert_eq!(runtime.calls.len(), calls);
            }
            for (_, request) in &runtime.calls[1..] {
                assert_eq!(request["state"], json!({"catalog":baseline}));
                assert_eq!(request["facts"], json!({"Other":"extra"}));
                assert_eq!(request["planned"], json!({"old":["B","Sibling"]}));
                assert_eq!(
                    request["targets"],
                    json!({"A":["a",true],"B":["b",true],"Sibling":["s",false]})
                );
            }
            let mut changed = Listing::default();
            changed.cached.insert("unit".into(), "address".into());
            input.listing = &changed;
            let error = wave.update(&input, &mut runtime).unwrap_err();
            assert_eq!(
                error.downcast_ref::<std::io::Error>().unwrap().kind(),
                std::io::ErrorKind::Interrupted
            );
            assert_eq!(runtime.calls[4].1["state"], json!({"catalog":{"units":{}}}));
            assert!(runtime.replies.is_empty());
            Ok(())
        }

        #[test]
        fn pending_then_confirmed_work_suppresses_redispatch_during_catalog_recovery() -> Result<()>
        {
            use crate::supervisor::{supervise, Operations};

            struct Fixture {
                root: tempfile::TempDir,
                wave: Wave,
                reads: Mock,
                polls: VecDeque<(u64, Value, Value, bool)>,
                sent: Vec<Value>,
            }
            impl Operations for Fixture {
                fn poll(&mut self, request: Value) -> Result<Value> {
                    if request.is_null() {
                        return Ok(json!({"waiting":0}));
                    }
                    let (seconds, expected, jobs, published) =
                        self.polls.pop_front().expect("unexpected worker poll");
                    assert_eq!(request, expected);
                    self.reads.now = seconds * 1_000_000_000;
                    let mut reply = crate::archives::workers(json!([
                        request["maximum"],
                        published,
                        self.reads.now,
                        request["active"],
                        request["pending"],
                        request["cooldown"],
                        jobs
                    ]))?;
                    reply["published"] = json!(published);
                    Ok(reply)
                }
                fn discover(&mut self, free: usize, occupied: &[String]) -> Result<Value> {
                    let unit = "c".repeat(64);
                    let mut plan = json!({"source":"1".repeat(40),"mathlib":"2".repeat(40)});
                    let layout = plan.clone();
                    plan["compiler_dag"] = json!({"coherent":true,
                        "units":{(unit.clone()):{"members":["A"]}}});
                    let inventory = json!({
                        "modules":{"A":{"source":"A.lean","build":"out"}},
                        "targets":{"A":{"key":"d".repeat(64),"deps":[],"report_inputs":["A"]}}
                    });
                    self.wave.build(
                        self.root.path(),
                        &layout,
                        &plan,
                        &inventory,
                        free,
                        occupied,
                        &["A".into()],
                        &json!({}),
                        &[(unit, json!({"sha256":"a".repeat(64),"bytes":10}))],
                        &mut self.reads,
                    )
                }
                fn dispatch(&mut self, request: Value) -> Result<Value> {
                    self.sent.push(request);
                    Ok(json!({"batch":2,"active":[],"pending":{"W":[["A"],"start"]}}))
                }
                fn sleep(&mut self, seconds: u64) -> Result<()> {
                    assert_eq!(seconds, 30);
                    Ok(())
                }
                fn quota(&mut self) -> Value {
                    panic!("unexpected quota read")
                }
                fn now(&mut self) -> u64 {
                    panic!("unexpected wall-clock read")
                }
            }

            let idle =
                json!({"maximum":2,"published":false,"active":[],"pending":{},"cooldown":{}});
            let mut pending = idle.clone();
            pending["pending"] = json!({"W":[["A"],"start"]});
            let mut active = idle.clone();
            active["active"] = json!([[55, [["A"], "start"]]]);
            let mut fixture = Fixture {
                root: tempfile::tempdir()?,
                wave: Wave::default(),
                reads: Mock::default(),
                polls: VecDeque::from([
                    (0, idle, json!([]), false),
                    (30, pending.clone(), json!([]), false),
                    (300, pending, json!([[55, "W", null]]), false),
                    (600, active.clone(), json!([[55, "W", null]]), false),
                    (630, active, json!([[55, "W", "success"]]), true),
                ]),
                sent: Vec::new(),
            };
            let listing = json!({"cached":[],"present":[]});
            let evidence = json!({"legacy":[],"previous":[],"published":[]});
            fixture.reads.replies.extend([
                Ok(listing.clone()),
                Ok(evidence.clone()),
                Ok(Value::Null),
                Err("offline".into()),
                Ok(listing.clone()),
                Ok(evidence.clone()),
                Ok(listing.clone()),
                Ok(evidence.clone()),
                Ok(json!({"saved":true,"state":{"catalog":{"units":{}}}})),
                Ok(listing),
                Ok(evidence),
            ]);
            supervise(2, &mut fixture)?;
            assert!(fixture.polls.is_empty() && fixture.reads.replies.is_empty());
            assert_eq!(fixture.sent.len(), 1);
            let sent = &fixture.sent[0];
            assert_eq!(sent["batch"], 0);
            assert_eq!(sent["free"], 2);
            assert_eq!(sent["execution"]["lanes"][0]["modules"], json!(["A"]));
            assert_eq!(sent["execution"]["observation"], json!([1, 0, 0, 0]));
            let calls = &fixture.reads.calls;
            assert_eq!(calls[2].0, "report-read-catalog");
            assert_eq!(calls[3].0, "report-publish-catalog");
            assert_eq!(calls[3], calls[8]);
            assert_eq!(calls[3].1["state"], json!({"catalog":null}));
            Ok(())
        }

        #[test]
        fn no_units_skip_listing_and_invalid_evidence_never_produces_work() -> Result<()> {
            let root = tempfile::tempdir()?;
            let mut runtime = Mock::default();
            let binding = json!({"source":"1".repeat(40),"mathlib":"a".repeat(40)});
            let inventory = json!({"targets":{},"modules":{},"reported":{},"utilities":{}});
            let mut wave = Wave::default();
            let mut build = |plan: &Value, runtime: &mut Mock| {
                wave.build(
                    root.path(),
                    &binding,
                    plan,
                    &inventory,
                    1,
                    &[],
                    &[],
                    &json!({}),
                    &[],
                    runtime,
                )
            };
            let mut wrong = binding.clone();
            wrong["source"] = json!("2".repeat(40));
            assert!(build(&wrong, &mut runtime).is_err());
            assert!(runtime.calls.is_empty());
            for invalid in [
                json!({"previous":["A","A"],"legacy":[],"published":[]}),
                json!({"previous":[],"legacy":[],"published":[],"extra":true}),
                json!([[], [], []]),
            ] {
                runtime.replies.push_back(Ok(invalid));
                assert!(build(&binding, &mut runtime).is_err());
            }
            runtime
                .replies
                .push_back(Ok(json!({"previous":[],"legacy":[],"published":[]})));
            let result = build(&binding, &mut runtime)?;
            assert_eq!(result["lanes"], json!([]));
            assert_eq!(result["observation"], json!([0, 0, 0, 0]));
            assert!(runtime
                .calls
                .iter()
                .all(|(verb, _)| verb == "report-wave-evidence"));
            for invalid in ["0", "65", "-1", "4.0"] {
                assert!(batch_size(Some(invalid)).is_err());
            }
            assert_eq!(batch_size(Some(""))?, 4);
            assert_eq!(batch_size(Some("64"))?, 64);
            assert_eq!(batch_size(Some(" +1_0 "))?, 10);
            assert!(batch_size(Some("18446744073709551616")).is_err());
            Ok(())
        }
    }
}
