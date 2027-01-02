//! Publish eligible physical Report owners for the two protected worker phases.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!published && installed && !empty),
))]
fn pending(published: bool, installed: bool, empty: bool) -> bool {
    !published && installed && !empty
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::publish;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        base::Reader,
        batch,
        final_group::{self, Archive, Destination, Releases},
        inheritance, inherited_read,
        publish_progress::Progress,
        reuse::{Lane, Names, Recovery, Result},
        reuse_units,
        transport::Failure,
        unit_packing,
    };
    use crate::{
        report_shard::InstallMask,
        worker_install::{self, Installation},
    };
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::{
        collections::BTreeMap,
        env,
        path::{Path, PathBuf},
        thread,
        time::Instant,
    };

    fn eligible(lane: &Lane, state: &Recovery) -> Result<Vec<String>> {
        let mut groups = Vec::new();
        for name in lane.plan["shards"]
            .as_object()
            .ok_or("missing Report owners")?
            .keys()
        {
            let members = Vec::<String>::deserialize(&lane.plan["shards"][name]["members"])?;
            if super::pending(
                state.published.contains(name),
                reuse_units::complete(&members, &state.restored),
                members.is_empty(),
            ) {
                groups.push(name.clone());
            }
        }
        Ok(groups)
    }

    // The former report-inherit process turned malformed response bodies
    // into a nonzero exit. Stop the entire write pass and allow source setup.
    // An interrupted worker must still terminate without a completion line.
    fn inherited(copy: Result<bool>) -> Result<bool> {
        copy.map_err(|error| {
            if error
                .downcast_ref::<Failure>()
                .is_some_and(|failure| failure.catalog_framing)
            {
                format!("report-inherit: {error}").into()
            } else {
                error
            }
        })
    }

    fn pack(
        root: &Path,
        lane: &Lane,
        shard: &Value,
        file: &Path,
        mask: &InstallMask,
    ) -> Result<Value> {
        let worker = PathBuf::from(
            env::var_os("TRURETURING_REPORT_WORKER_RUNTIME")
                .ok_or("missing Report source worker")?,
        );
        let program = match worker_install::observe(&worker)? {
            Installation::LegacySingle => PathBuf::from(
                env::var_os("TRURETURING_REPORT_COMPILER").ok_or("missing Report compiler")?,
            ),
            Installation::Dedicated | Installation::LegacyPair => {
                worker.with_file_name("trureturing-compiler-publication")
            }
        };
        let members = Vec::<String>::deserialize(&shard["members"])?;
        let mut modules = BTreeMap::new();
        for name in &members {
            let [source, build, utility] = lane.modules[name]
                .as_array()
                .ok_or("missing Report metadata")?
                .as_slice()
            else {
                return Err("invalid Report metadata".into());
            };
            modules.insert(
                name,
                json!({"source":source,"build":build,"report":true,"report_utility":utility}),
            );
        }
        let req = json!({"root":root,"members":members,"modules":modules,"output":file,"fingerprint":shard["fingerprint"],"report_facts":[]});
        unit_packing::pack_with(&program, &req, |cmd, input, out, err| {
            final_group::run(
                mask,
                cmd.current_dir(root),
                Some(input),
                Some(out),
                Some(err),
            )
        })
    }

    fn mirror(
        lane: &Lane,
        shard: &Value,
        file: &Path,
        row: &Value,
        pending: &mut Option<InstallMask>,
    ) -> Result<()> {
        let units = lane.plan["report_units"]
            .as_object()
            .ok_or("missing Report units")?;
        if units.is_empty() {
            return Ok(());
        }
        let members = Names::deserialize(&shard["members"])?;
        let request = batch::Batch {
            operation: "mirror-unit".into(),
            source: Some(lane.source.clone()),
            directory: file
                .parent()
                .ok_or("missing Report mirror directory")?
                .to_path_buf(),
            entries: json!({"units":units.values().collect::<Vec<_>>(),"names":members,"path":file,"descriptor":row}),
        };
        let response = request.execute(
            &mut |args, seconds| batch::final_read(args, seconds, pending),
            thread::sleep,
            |key| env::var(key).unwrap_or_default(),
        )?;
        let confirmed = Vec::<String>::deserialize(&response)?;
        if !confirmed.is_empty()
            && (confirmed.len() != members.len()
                || confirmed.into_iter().collect::<Names>() != members)
        {
            return Err("invalid Report mirror response".into());
        }
        Ok(())
    }

    fn store(
        remote: &mut impl Releases,
        lane: &Lane,
        name: &str,
        archive: &mut Archive,
        deadline: Instant,
    ) -> Result<bool> {
        // A catalog hit can complete without an HTTP call. Mirror retries
        // and local verification still consume the Release budget.
        if Instant::now() >= deadline {
            return Err("Release operation deadline exhausted".into());
        }
        let shard = &lane.plan["shards"][name];
        let destination = Destination {
            source: lane.source.clone(),
            version: lane.plan["version"]
                .as_str()
                .ok_or("invalid Report version")?
                .to_owned(),
            lane: lane.lane,
            width: lane.width,
        };
        let asset = shard["asset"].as_str().ok_or("missing Report asset")?;
        match destination.save(remote, shard, archive) {
            Ok(tag) => {
                let count = shard["members"]
                    .as_array()
                    .ok_or("invalid Report shard members")?
                    .len();
                println!(
                    "Early report {name}: {count} modules, {tag}/{asset}, sha256 {}",
                    archive.sha
                );
                Ok(true)
            }
            Err(e) if e.to_string() == format!("immutable Release asset conflicts: {asset}") => {
                eprintln!("Early report {name} has conflicting immutable bytes; the final report publisher will rebuild this group.");
                Ok(false)
            }
            Err(e) => Err(e),
        }
    }

    fn save(
        lane: &Lane,
        reports: &mut Reader,
        name: &str,
        packed: (tempfile::TempDir, Value),
        deadline: Instant,
        pending: &mut Option<InstallMask>,
        progress: Option<&Progress>,
    ) -> Result<bool> {
        let shard = &lane.plan["shards"][name];
        let (dir, row) = packed;
        let output = dir.path().join("report.tar.gz");
        let mut archive = Archive::verified(&output, shard, &row, Some(deadline))?;
        if let Some(progress) = progress {
            // Ordinary writes have already been acknowledged by the unit writer.
            progress.activity("publish physical report shard", name)?;
        } else {
            mirror(lane, shard, &output, &row, pending)?;
        }
        dir.close()?;
        store(reports, lane, name, &mut archive, deadline)
    }

    pub(in crate::report_cache) fn publish(
        root: &Path,
        lane: &Lane,
        state: &mut Recovery,
        reports: &mut Reader,
        deadline: Instant,
        progress: Option<&Progress>,
    ) -> Result<()> {
        let groups = eligible(lane, state)?;
        if groups.is_empty() {
            return Ok(());
        }
        let mut pending_signal = None;
        let mut remaining = Vec::new();
        if let Some(base) = state.base.as_ref() {
            let mut reader = None;
            let mut checked = Names::new();
            let keys = lane
                .targets
                .as_object()
                .ok_or("missing Report targets")?
                .iter()
                .map(|(k, v)| {
                    Ok((
                        k.to_owned(),
                        v["key"].as_str().ok_or("invalid Report key")?.to_owned(),
                    ))
                })
                .collect::<Result<BTreeMap<String, String>>>()?;
            let mathlib = lane.plan["mathlib"]
                .as_str()
                .ok_or("missing Report mathlib")?;
            for name in groups {
                if let Some(progress) = progress {
                    progress.activity("check published report shard", &name)?;
                }
                let shard = &lane.plan["shards"][&name];
                if let Some(row) = inheritance::previous(mathlib, base, &keys, shard)? {
                    let tag = base["version"]
                        .as_str()
                        .ok_or("missing promoted Report version")?;
                    let dir = tempfile::tempdir()?;
                    let path = dir.path().join("report.tar.gz");
                    if inherited(inherited_read::copy(
                        Reader::for_worker(&mut reader, deadline)?,
                        &mut checked,
                        tag,
                        &name,
                        row,
                        &path,
                    ))? {
                        if save(
                            lane,
                            reports,
                            &name,
                            (dir, row.clone()),
                            deadline,
                            &mut pending_signal,
                            progress,
                        )? {
                            state.published.insert(name);
                        }
                        continue;
                    }
                }
                remaining.push(name);
            }
        } else {
            remaining = groups;
        }
        for name in remaining {
            if let Some(progress) = progress {
                let count = lane.plan["shards"][&name]["members"]
                    .as_array()
                    .ok_or("missing Report members")?
                    .len();
                progress.activity(
                    "pack physical report shard",
                    &format!("{name}, {count} reports"),
                )?;
            }
            let mask = InstallMask::block()?;
            let dir = tempfile::tempdir()?;
            let path = dir.path().join("report.tar.gz");
            let row = pack(root, lane, &lane.plan["shards"][&name], &path, &mask)?;
            mask.check()?;
            drop(mask);
            if save(
                lane,
                reports,
                &name,
                (dir, row),
                deadline,
                &mut pending_signal,
                progress,
            )? {
                state.published.insert(name);
            }
        }
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::report_cache::{base::Catalog, owner_release_tests::SOURCE};
        use std::cell::Cell;

        const KEY: &str = "shard-report";
        fn lane() -> Lane {
            Lane {
                source: SOURCE.into(),
                lane: 0,
                width: 1,
                modules: Value::Null,
                targets: Value::Null,
                scope: json!({"owners":["A","A","BC","empty","prior"]}),
                plan: json!({"version":format!("lean-modules-{SOURCE}-report"),"shards":{
                    "A":{"key":KEY,"asset":KEY,"artifact_kind":"report","members":["A"]},
                    "BC":{"members":["B","C"]},"empty":{"members":[]},"prior":{"members":["D"]}}}),
            }
        }

        #[test]
        fn inherited_framing_failure_stops_writes_without_masking_interrupts() {
            use crate::report_cache::{reuse_restore::fatal, unit_install::Cancelled};
            let mut broken = Failure::invalid("invalid catalog");
            broken.catalog_framing = true;
            assert!(fatal(&broken));
            let error = inherited(Err(broken.into())).unwrap_err();
            assert!(!fatal(&*error));
            for error in [
                Box::new(Cancelled) as Box<dyn std::error::Error>,
                std::io::Error::from(std::io::ErrorKind::Interrupted).into(),
            ] {
                assert!(fatal(&*inherited(Err(error)).unwrap_err()));
            }
        }

        #[test]
        fn only_complete_unpublished_owners_are_packed() -> Result<()> {
            let mut state = Recovery::default();
            state.restored = Names::from(["A".into(), "B".into(), "D".into()]);
            state.published.insert("prior".into());
            assert_eq!(eligible(&lane(), &state)?, ["A"]);
            state.restored.insert("C".into());
            assert_eq!(eligible(&lane(), &state)?, ["A", "BC"]);
            Ok(())
        }

        #[derive(Default)]
        struct Mock {
            row: Option<Value>,
            reads: Vec<bool>,
            uploads: usize,
            caches: Cell<usize>,
        }
        impl Releases for Mock {
            fn volume(&mut self, tag: &str, refresh: bool) -> Result<Option<(u64, Catalog)>> {
                assert_eq!(tag, format!("lean-modules-{SOURCE}-report"));
                self.reads.push(refresh);
                let mut rows = Catalog::default();
                if let Some(row) = &self.row {
                    Catalog::make_mut(&mut rows).insert(KEY.into(), row.clone());
                }
                Ok(Some((42, rows)))
            }
            fn create(&mut self, _: &str, _: Value) -> Result<(u64, Catalog)> {
                panic!()
            }
            fn upload(&mut self, id: u64, name: &str, a: &mut Archive) -> Result<Value> {
                assert_eq!((id, name), (42, KEY));
                self.uploads += 1;
                self.row = Some(json!({"name":name,"state":"uploaded","size":a.bytes,
                    "digest":format!("sha256:{}",a.sha)}));
                Err("lost response".into())
            }
            fn cache(&self, key: &str, _: &mut Archive) {
                assert_eq!(key, KEY);
                self.caches.set(self.caches.get() + 1);
            }
        }

        #[test]
        fn lost_response_requires_fresh_confirmation_and_conflicts_never_prime_cache() -> Result<()>
        {
            let mut service = Mock::default();
            let mut archive = Archive {
                file: tempfile::tempfile()?,
                bytes: 42,
                sha: "f".repeat(64),
            };
            let until = Instant::now() + std::time::Duration::from_secs(10);
            assert!(store(&mut service, &lane(), "A", &mut archive, until)?);
            assert_eq!(service.reads, [false, true]);
            assert_eq!((service.uploads, service.caches.get()), (1, 1));
            service.reads.clear();
            let expired =
                store(&mut service, &lane(), "A", &mut archive, Instant::now()).unwrap_err();
            assert!(expired.to_string().contains("deadline exhausted"));
            assert!(service.reads.is_empty());
            assert_eq!((service.uploads, service.caches.get()), (1, 1));
            archive.sha = "e".repeat(64);
            assert!(!store(&mut service, &lane(), "A", &mut archive, until)?);
            assert_eq!(service.reads, [false]);
            assert_eq!((service.uploads, service.caches.get()), (1, 1));
            Ok(())
        }
    }
}
