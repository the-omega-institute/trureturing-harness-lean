//! A reuse lane may compose local facts, but must never pull another lane's
//! parents or build missing reports before source-pinned setup.
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

mod facts;
#[cfg(not(verus_keep_ghost))]
pub(super) use facts::{fatal, read_fact};

#[cfg_attr(verus_keep_ghost, verus_spec(ready =>
    requires obeys_cmp::<K>(),
    ensures ready == (forall|j:int| 0 <= j < members.len() ==>
        restored@.contains(#[trigger] members@[j])),
))]
pub(super) fn complete<K: Ord>(members: &[K], restored: &BTreeSet<K>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), i <= members.len(),
            forall|j:int| 0 <= j < i ==> restored@.contains(#[trigger] members@[j]),
        decreases members.len() - i,
    ))]
    while i < members.len() {
        if !restored.contains(&members[i]) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!restored@.contains(members@[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::{backfill, save, save_with_parents};
#[cfg(not(verus_keep_ghost))]
type Restore<'a> =
    dyn FnMut(bool, &super::reuse::Names) -> super::reuse::Result<super::reuse::Names> + 'a;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        batch, final_group,
        reuse::{Lane, Names, Result},
        unit_packing,
        unit_writer::Request,
    };
    use super::{complete, facts};
    use crate::report_shard::InstallMask;
    use serde::Deserialize;
    use serde_json::json;
    use std::{collections::BTreeMap, env, path::Path, thread};

    fn prepare(root: &Path, lane: &Lane, restored: &Names) -> Result<Request> {
        request(root, lane, &mut restored.clone(), None)
    }

    fn request(
        root: &Path,
        lane: &Lane,
        restored: &mut Names,
        parents: Option<&mut super::Restore<'_>>,
    ) -> Result<Request> {
        let slots = lane.scope["unit_ids"]
            .as_object()
            .ok_or("missing Report unit assignment")?;
        let mut units = Vec::with_capacity(slots.len());
        let mut modules = BTreeMap::new();
        let mut pending = Names::new();
        for (slot, id) in slots {
            let unit = lane.plan["report_units"]
                .get(slot)
                .filter(|row| &row["id"] == id)
                .ok_or("Report write slot differs from protected assignment")?;
            let names = Vec::<String>::deserialize(&unit["members"])?;
            if complete(&names, restored) {
                if let Some(keys) = unit.get("facts") {
                    pending.extend(
                        keys.as_object()
                            .ok_or("invalid Report facts")?
                            .keys()
                            .cloned(),
                    );
                }
            }
            units.push((slot.clone(), unit.clone()));
        }
        let prepared_facts = match lane.plan.get("fact_graph") {
            Some(graph) if !pending.is_empty() => {
                facts::compose(root, &pending, graph, restored, parents)?
            }
            _ => Names::new(),
        };
        // An ancestor requested during composition may itself be a member
        // of another assigned unit. Prepare its packing metadata afterwards.
        for (_, unit) in &units {
            let names = Vec::<String>::deserialize(&unit["members"])?;
            for name in names {
                if !restored.contains(&name) || modules.contains_key(&name) {
                    continue;
                }
                let [source, build, utility] = lane.modules[&name]
                    .as_array()
                    .ok_or("missing Report module metadata")?
                    .as_slice()
                else {
                    return Err("invalid Report module metadata".into());
                };
                modules.insert(
                    name,
                    json!({
                        "source": source, "build": build, "report": true, "report_utility": utility
                    }),
                );
            }
        }
        Ok(Request {
            source: lane.source.clone(),
            units,
            modules,
            available: restored.clone(),
            prepared_facts,
        })
    }

    pub(in crate::report_cache) fn save(
        root: &Path,
        lane: &Lane,
        restored: &Names,
    ) -> Result<Names> {
        write(root, prepare(root, lane, restored)?)
    }

    pub(in crate::report_cache) fn save_with_parents(
        root: &Path,
        lane: &Lane,
        restored: &mut Names,
        restore: &mut super::Restore<'_>,
    ) -> Result<Names> {
        write(root, request(root, lane, restored, Some(restore))?)
    }

    pub(in crate::report_cache) fn backfill(
        root: &Path,
        lane: &Lane,
        restored: &mut Names,
        restore: &mut super::Restore<'_>,
        order: &[String],
    ) -> Result<(Names, Names)> {
        let mut request = request(root, lane, restored, Some(restore))?;
        let positions: BTreeMap<_, _> = order.iter().enumerate().map(|(i, k)| (k, i)).collect();
        request
            .units
            .sort_by_key(|(key, _)| positions.get(key).copied());
        let plan = super::super::unit_plan::plan(
            &request.units,
            &request.available,
            &request.prepared_facts,
        )?;
        let expected = plan
            .expected
            .ok_or("invalid Report backfill write plan")?
            .into_iter()
            .map(|index| request.units[index].0.clone())
            .collect();
        Ok((write(root, request)?, expected))
    }

    fn write(root: &Path, request: Request) -> Result<Names> {
        // Keep an interrupt pending until the writer drops its batch directory.
        let mut pack_signal = None;
        let mut upload_signal = None;
        request.confirmed(
            root,
            &|key| env::var(key).unwrap_or_default(),
            |program, input| {
                let mask = InstallMask::block()?;
                let result = unit_packing::pack_with(program, input, |cmd, stdin, out, err| {
                    cmd.current_dir(root);
                    final_group::run(&mask, cmd, Some(stdin), Some(out), Some(err))
                });
                if let Err(error) = mask.check() {
                    pack_signal = Some(mask);
                    return Err(error.into());
                }
                result
            },
            &mut |args, seconds| batch::final_read(args, seconds, &mut upload_signal),
            thread::sleep,
        )
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::report_cache::{
            request,
            service_tests::{environment, Service, SOURCE},
        };
        use serde_json::Value;
        use sha2::{Digest, Sha256};
        use std::{fs, time::Duration};

        fn lane() -> Lane {
            let (a, b, c) = ("a".repeat(64), "b".repeat(64), "c".repeat(64));
            let hash = "d".repeat(64);
            Lane {
                source: SOURCE.into(),
                lane: 0,
                width: 1,
                scope: json!({"unit_ids":{"z":b,"a":a,"missing":c},"read_units":["read"]}),
                modules: json!({"A":["A.lean",".",null],"B":["B.lean","pkg",{"claimGid":"B.x"}]}),
                targets: Value::Null,
                plan: json!({"report_units":{
                    "read":{"id":a,"members":["Outside"]},
                    "a":{"id":a,"members":["A"],"fingerprint":hash},
                    "z":{"id":b,"members":["B"],"fingerprint":hash},
                    "missing":{"id":c,"members":["A","C"],"facts":{"A":hash},"fingerprint":hash}
                }}),
            }
        }

        fn protected(key: &str) -> String {
            match key {
                "INPUT_OPERATION" => "reuse".into(),
                "TRURETURING_REPORT_COMPILER" => "/fixed/compiler".into(),
                _ => environment(key),
            }
        }

        #[test]
        fn uses_only_write_slots_and_returns_only_receipted_keys_after_a_partial_timeout(
        ) -> Result<()> {
            let temp = tempfile::tempdir()?;
            let root = temp.path();
            let mut lane = lane();
            // An incomplete row must not start fact composition.
            lane.plan["fact_graph"] = json!([{}, {}]);
            let raw = Names::from(["A".into(), "B".into(), "Outside".into()]);
            let request = prepare(root, &lane, &raw)?;
            let mut packed = Vec::new();
            let mut rounds = Vec::new();
            let mut delays = Vec::new();
            let service = Service::default();
            let saved = request.confirmed(
                root,
                &protected,
                |compiler, input| {
                    assert_eq!(compiler, Path::new("/fixed/compiler"));
                    assert_eq!(input["root"], json!(root));
                    assert_eq!(input["report_facts"], json!([]));
                    let name = input["members"][0].as_str().unwrap();
                    packed.push(name.to_owned());
                    let expected = match name {
                        "A" => json!({"A":{"source":"A.lean","build":".","report":true,"report_utility":null}}),
                        "B" => json!({"B":{"source":"B.lean","build":"pkg","report":true,"report_utility":{"claimGid":"B.x"}}}),
                        _ => panic!("packed unassigned or incomplete unit"),
                    };
                    assert_eq!(input["modules"], expected);
                    fs::write(input["output"].as_str().unwrap(), name)?;
                    Ok(json!({"bytes":name.len(),"sha256":format!("{:x}",Sha256::digest(name.as_bytes()))}))
                },
                &mut |args, seconds| {
                    assert_eq!((&args[0][..], seconds), ("put-unit", 180));
                    let rows: Vec<Value> = serde_json::from_slice(&fs::read(&args[1])?)?;
                    rounds.push(rows.iter().map(|row| row["id"].clone()).collect::<Vec<_>>());
                    if rounds.len() == 1 {
                        request::dispatch(&service, args, protected)?;
                        // The service committed both rows. Only the first acknowledgement survived.
                        fs::write(&args[2], json!([rows[0]["id"]]).to_string())?;
                        Ok(batch::Outcome::Timeout)
                    } else {
                        Ok(batch::Outcome::Interrupted)
                    }
                },
                |delay| delays.push(delay),
            )?;
            assert_eq!(packed, ["A", "B"]);
            let a = &lane.scope["unit_ids"]["a"];
            let b = &lane.scope["unit_ids"]["z"];
            assert_eq!(json!(rounds), json!([[a, b], [b], [b]]));
            assert_eq!(delays, [Duration::from_secs(1), Duration::from_secs(2)]);
            assert_eq!(saved, Names::from(["a".into()]));
            Ok(())
        }

        #[test]
        fn locally_confirmed_fact_reaches_packer_and_a_worker_zip_failure_allows_source_setup(
        ) -> Result<()> {
            use flate2::{Compression, GzBuilder};
            use std::{io::Write, os::unix::process::ExitStatusExt, process::ExitStatus};

            let mut lane = lane();
            let raw = Names::from(["A".into()]);
            let key = "f".repeat(64);
            lane.plan["report_units"]["a"]["facts"] = json!({"A":key});
            lane.plan["fact_graph"] = json!([{"A":key},{"A":[]}]);
            let dir = tempfile::tempdir()?;
            let root = dir.path();
            let folder = root.join(".lake/build/lean-inspector/report-facts");
            fs::create_dir_all(&folder)?;
            let mut out = GzBuilder::new().write(
                fs::File::create(folder.join("A.json.gz"))?,
                Compression::fast(),
            );
            serde_json::to_writer(
                &mut out,
                &json!({
                    "schema":"lean-report-root-facts-v1","module":"A","input":key,
                    "facts":{"A":{"origin":{"report_sha256":"c".repeat(64)}}}
                }),
            )?;
            out.finish()?;
            let request = prepare(root, &lane, &raw)?;
            let failure = request
                .confirmed(
                    root,
                    &protected,
                    |program, input| {
                        unit_packing::pack_with(
                            program,
                            input,
                            |cmd, stdin, mut stdout, mut stderr| {
                                assert_eq!(cmd.get_program(), "/fixed/compiler");
                                assert!(cmd.get_args().eq(["pack-report-shard"]));
                                let req: Value = serde_json::from_reader(stdin)?;
                                assert_eq!(req["report_facts"], json!(["A"]));
                                assert_eq!(req["members"], json!(["A"]));
                                assert_eq!(req["worker_zip_errors"], true);
                                writeln!(stdout, "{}", json!({"bad_zip_file":"bad archive"}))?;
                                writeln!(stderr, "packing failed")?;
                                Ok(ExitStatus::from_raw(1 << 8))
                            },
                        )
                    },
                    &mut |_, _| panic!("failed unit reached upload"),
                    |_| panic!("failed pack retried"),
                )
                .unwrap_err();
            assert_eq!(failure.to_string(), "packing failed");
            assert!(!facts::fatal(&*failure));
            Ok(())
        }

        #[test]
        fn absent_graph_skips_fact_writes_and_mismatched_slot_fails_before_packing() -> Result<()> {
            let mut lane = lane();
            let raw = Names::from(["A".into()]);
            lane.plan["report_units"]["a"]["facts"] = json!({"A":"f".repeat(64)});
            let dir = tempfile::tempdir()?;
            let request = prepare(dir.path(), &lane, &raw)?;
            assert!(request
                .confirmed(
                    dir.path(),
                    &protected,
                    |_, _| panic!("unprepared fact"),
                    &mut |_, _| panic!("unexpected upload"),
                    |_| panic!()
                )?
                .is_empty());
            lane.scope["unit_ids"]["a"] = json!("wrong");
            assert!(prepare(dir.path(), &lane, &raw).is_err());
            Ok(())
        }
    }
}
