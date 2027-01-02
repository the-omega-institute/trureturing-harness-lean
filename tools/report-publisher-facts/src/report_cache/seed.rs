//! Seed the selected final Report lane before entering the protected writer.
//! A missing seed leaves the lane build responsible for the requested members.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    lane < count && schema && report && source && compiler_tag && report_tag
)))]
fn bound(
    lane: usize,
    count: usize,
    schema: bool,
    report: bool,
    source: bool,
    compiler_tag: bool,
    report_tag: bool,
) -> bool {
    lane < count && schema && report && source && compiler_tag && report_tag
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (reported && planned && current && same),
))]
fn matches(reported: bool, planned: bool, current: bool, same: bool) -> bool {
    reported && planned && current && same
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::run;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        backfill::{deadline, pinned},
        base::Reader,
        catalog_checkout,
        restore::{seed_version, Recovery},
        reuse::{self, Names, Result},
    };
    use crate::{coordinator_wave, unique_json};
    use serde::Deserialize;
    use serde_json::Value;
    use std::{env, fs, path::Path};

    const REJECT: &str = "report lane differs from the pinned source or plan";
    fn select(plan: &Value, lane: usize, source: &str, pinned: bool) -> Result<Names> {
        // The installed seed reader decodes every lane and shard before it
        // selects one. A malformed sibling must fail before any remote lookup.
        #[derive(Deserialize)]
        struct Shard<'a> {
            #[serde(borrow)]
            members: Vec<&'a str>,
        }
        let lanes = Vec::<Vec<&str>>::deserialize(&plan["lanes"])?;
        let shards = std::collections::BTreeMap::<&str, Shard<'_>>::deserialize(&plan["shards"])?;
        let version = format!("lean-modules-{source}");
        if !super::bound(
            lane,
            lanes.len(),
            plan["schema"] == "lean-module-shards-v1",
            plan["kind"] == "report",
            pinned && plan["source"] == source,
            plan["compiler_version"] == version,
            plan["version"] == format!("{version}-report"),
        ) {
            return Err(REJECT.into());
        }
        let mut wanted = Names::new();
        for name in &lanes[lane] {
            let shard = shards
                .get(name)
                .ok_or("report lane names an absent shard")?;
            wanted.extend(shard.members.iter().map(|n| (*n).to_owned()));
        }
        Ok(wanted)
    }

    fn verify(plan: &Value, targets: &Value, wanted: &Names) -> Result<()> {
        for n in wanted {
            let actual = &targets[n];
            let planned = plan["targets"][n]["key"].as_str();
            let current = actual["key"].as_str();
            if !super::matches(
                actual
                    .get("report_inputs")
                    .is_some_and(super::super::warm::truthy),
                planned.is_some(),
                current.is_some(),
                current == planned,
            ) {
                return Err("final report inputs differ from the pinned checkout".into());
            }
        }
        Ok(())
    }

    fn restore(root: &Path, source: &str, plan: &Value, wanted: &Names) -> Result<Names> {
        let limit = deadline()?;
        let mut reader = Reader::for_listing(limit)?;
        let tag = format!("lean-modules-{source}-report");
        let assets = reader.wave_catalog(&tag)?;
        if wanted.is_empty()
            || !assets.as_ref().is_some_and(|a| {
                a.contains_key("report-progress-v1.json")
                    || a.contains_key("report-compiler-owners-v1.json")
            })
        {
            return Ok(Names::new());
        }
        let (mathlib, version) = catalog_checkout::mathlib_pin(root)?;
        if plan["mathlib"] != mathlib || plan["mathlib_version"] != version {
            return Err("final report plan differs from the pinned mathlib".into());
        }
        let projection = catalog_checkout::seed(root, &wanted.iter().cloned().collect::<Vec<_>>())?;
        let modules = coordinator_wave::module_rows(&projection)?;
        let targets = &projection["targets"];
        verify(plan, targets, wanted)?;
        let build = root.join(".lake/build");
        let mut recovery = Recovery::new(root, &modules, targets, source, &mathlib, &build)?;
        seed_version(&mut reader, &mut recovery, source, wanted, limit)
    }

    fn seed() -> Result<()> {
        let root = env::current_dir()?;
        let path = env::args_os().nth(3).ok_or(REJECT)?;
        let lane = env::args().nth(5).ok_or(REJECT)?.parse::<usize>()?;
        let plan = unique_json::decode(&fs::read(path)?)?;
        let source = plan["source"].as_str().ok_or(REJECT)?;
        let wanted = select(&plan, lane, source, pinned(&root, source)?)?;
        let count = match restore(&root, source, &plan, &wanted) {
            Ok(done) => done.len(),
            Err(error) => {
                let detail = error.to_string();
                let safe = detail
                    .split('?')
                    .next()
                    .unwrap_or_default()
                    .chars()
                    .take(300)
                    .collect::<String>();
                eprintln!("Early report seed unavailable for final publication: {safe:?}");
                0
            }
        };
        println!(
            "Final report lane {lane}: seeded {count} of {} facets from {source}",
            wanted.len()
        );
        Ok(())
    }

    pub(crate) fn run() -> Result<()> {
        reuse::supervised(
            "TRURETURING_REPORT_SEED_PARENT",
            "report-seed",
            seed,
            || Ok(|| Ok(())),
        )
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;
        fn plan() -> Value {
            json!({"schema":"lean-module-shards-v1","kind":"report","version":"lean-modules-d-report",
                "source":"d","compiler_version":"lean-modules-d","shards":{"a":{"members":["A","B"]},"b":{"members":["B"]}},
                "lanes":[["b"],["a","b"],[]],"targets":{"A":{"key":"a"},"B":{"key":"b"}}})
        }
        #[test]
        fn lane_rejects_a_different_source_or_unknown_shard() {
            let mut input = plan();
            assert_eq!(
                select(&input, 0, "d", true).unwrap(),
                Names::from(["B".into()])
            );
            assert_eq!(select(&input, 1, "d", true).unwrap().len(), 2);
            assert!(select(&input, 2, "d", true).unwrap().is_empty());
            assert!(select(&input, 3, "d", true).is_err());
            assert!(select(&input, 0, "d", false).is_err());
            assert!(select(&input, 0, "a", true).is_err());
            let mut sibling = input.clone();
            sibling["lanes"][1] = json!([123]);
            assert!(select(&sibling, 0, "d", true).is_err());
            sibling = input.clone();
            sibling["shards"]["extra"] = json!({"members":["A",2]});
            assert!(select(&sibling, 0, "d", true).is_err());
            input["lanes"] = json!([["c"]]);
            assert!(select(&input, 0, "d", true).is_err());
        }
        #[test]
        fn require_current_report_inputs_and_matching_keys_for_entire_lane() {
            let input = plan();
            let wanted = select(&input, 1, "d", true).unwrap();
            let mut targets = json!({"A":{"key":"a","report_inputs":["T"]},"B":{"key":"b","report_inputs":["T"]}});
            verify(&input, &targets, &wanted).unwrap();
            targets["A"]["key"] = json!("wrong");
            assert!(verify(&input, &targets, &wanted).is_err());
            targets["A"] = json!({"key":"a","report_inputs":[]});
            assert!(verify(&input, &targets, &wanted).is_err());
        }
    }
}
