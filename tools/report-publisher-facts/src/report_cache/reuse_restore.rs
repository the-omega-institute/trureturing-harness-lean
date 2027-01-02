//! Recover a protected Report assignment from unit hits and Release shards.
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

// A physical owner needs a fresh check even for a module installed earlier.
#[cfg_attr(verus_keep_ghost, verus_spec(take =>
    requires obeys_cmp::<K>(),
    ensures take <==> assigned@.contains(*name) && (owner || !restored@.contains(*name)),
))]
fn needed<K: Ord>(name: &K, assigned: &BTreeSet<K>, restored: &BTreeSet<K>, owner: bool) -> bool {
    assigned.contains(name) && (owner || !restored.contains(name))
}

// Only the installation just returned by this owner's archive counts. A
// successful union with earlier unit or source hits cannot prove publication.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires obeys_cmp::<K>(), obeys_cmp::<String>(),
    ensures published@ == if owner && members.len() > 0 &&
        (forall|i:int| 0 <= i < members.len() ==> installed@.contains(#[trigger] members@[i])) {
        old(published)@.insert(group)
    } else { old(published)@ },
))]
fn remember<K: Ord>(
    published: &mut BTreeSet<String>,
    group: String,
    owner: bool,
    members: &[K],
    installed: &BTreeSet<K>,
) {
    if owner && !members.is_empty() && super::reuse_units::complete(members, installed) {
        published.insert(group);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(base => ensures
    base == if !combined && count > 0 { Some(index) } else { None },
))]
fn reusable<T>(index: T, combined: bool, count: usize) -> Option<T> {
    if combined || count == 0 {
        None
    } else {
        Some(index)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(stop => ensures
    stop <==> cancelled || interrupted || catalog_framing,
))]
fn terminal(cancelled: bool, interrupted: bool, catalog_framing: bool) -> bool {
    cancelled || interrupted || catalog_framing
}

enum RecoveryRead {
    CurrentShard,
    PreviousIndex,
    PreviousShard { combined: bool },
}

// The current archive verifier can skip an exhausted chunked transfer.
// A malformed catalog has framing damage without a resumable transfer.
#[cfg_attr(verus_keep_ghost, verus_spec(skip => ensures
    skip <==> (origin is CurrentShard) && framing && transfer_interrupted && corrupt,
))]
fn skip_truncation(
    origin: RecoveryRead,
    framing: bool,
    transfer_interrupted: bool,
    corrupt: bool,
) -> bool {
    matches!(origin, RecoveryRead::CurrentShard) && framing && transfer_interrupted && corrupt
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::{fatal, recover, Sources};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        base::Reader,
        evidence::{Checkpoints, History},
        evidence_base::worker_baseline,
        evidence_current::catalog_rows,
        reuse::{Lane, Names, Recovery, Result},
        transport::Failure,
        unit_install::Cancelled,
        unit_restore,
    };
    use super::{needed, remember, reusable, skip_truncation, terminal, RecoveryRead};
    use crate::{archives, final_report, inputs};
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::{collections::BTreeMap, path::Path, time::Instant};

    type Groups = Vec<(String, Value, Names)>;
    type Install<'a, R> = dyn FnMut(&mut R, &Value, &Names, bool) -> Result<Names> + 'a;

    // Each reader keeps its original deadline, including when a missing
    // independent publication redirects the lookup to a compiler release.
    pub(in crate::report_cache) struct Sources<'a, R> {
        pub reports: &'a mut R,
        pub compiler: &'a mut R,
        pub report_deadline: Instant,
        pub compiler_deadline: Instant,
    }

    impl<R> Sources<'_, R> {
        fn reader(&mut self, combined: bool) -> Result<&mut R> {
            let (reader, deadline) = if combined {
                (&mut *self.compiler, self.compiler_deadline)
            } else {
                (&mut *self.reports, self.report_deadline)
            };
            if Instant::now() >= deadline {
                return Err("Release operation deadline exhausted".into());
            }
            Ok(reader)
        }
    }

    impl<R: History> History for Sources<'_, R> {
        fn latest(&mut self, compiler: bool) -> Result<Option<Value>> {
            self.reader(compiler)?.latest(compiler)
        }
        fn published(&mut self, version: &str) -> Result<Option<Value>> {
            self.reader(true)?.published(version)
        }
        fn confirmed(&mut self, compiler: bool, group: &str, row: &Value) -> Result<bool> {
            self.reader(compiler)?.confirmed(compiler, group, row)
        }
    }

    pub(in crate::report_cache) fn fatal(error: &(dyn std::error::Error + 'static)) -> bool {
        terminal(
            error.is::<Cancelled>(),
            final_report::interrupted(error),
            error
                .downcast_ref::<Failure>()
                .is_some_and(|e| e.catalog_framing),
        )
    }

    fn optional<T>(read: Result<T>, what: &str, origin: RecoveryRead) -> Result<Option<T>> {
        match read {
            Ok(value) => Ok(Some(value)),
            Err(error) => {
                if fatal(error.as_ref())
                    && !error.downcast_ref::<Failure>().is_some_and(|e| {
                        skip_truncation(origin, e.catalog_framing, e.interrupted, e.corrupt)
                    })
                {
                    return Err(error);
                }
                eprintln!("Report {what} unavailable: {error}");
                Ok(None)
            }
        }
    }

    fn selected(lane: &Lane, assigned: &Names, restored: &Names, owner: bool) -> Result<Groups> {
        let kind = if owner { "shards" } else { "source_shards" };
        let mut groups = Vec::new();
        for (group, row) in lane.plan[kind]
            .as_object()
            .ok_or("missing assigned Report shards")?
        {
            let mut names = Names::deserialize(&row["members"])?;
            names.retain(|name| needed(name, assigned, restored, owner));
            if !names.is_empty() {
                groups.push((group.clone(), row.clone(), names));
            }
        }
        Ok(groups)
    }

    fn keys(
        lane: &Lane,
        kind: &str,
        assigned: &Names,
        restored: &Names,
    ) -> Result<BTreeMap<String, String>> {
        let mut keys = BTreeMap::new();
        for name in Vec::<String>::deserialize(&lane.scope[kind])? {
            if needed(&name, assigned, restored, false) {
                let key = lane.targets[&name]["key"]
                    .as_str()
                    .ok_or("missing assigned Report key")?;
                keys.insert(name, key.to_owned());
            }
        }
        Ok(keys)
    }

    impl<R: Checkpoints + History> Sources<'_, R> {
        fn shard(
            &mut self,
            group: &str,
            row: &Value,
            names: &Names,
            origin: RecoveryRead,
            install: &mut Install<'_, R>,
        ) -> Result<Option<Names>> {
            let combined = matches!(origin, RecoveryRead::PreviousShard { combined: true });
            let read = self
                .reader(combined)
                .and_then(|r| install(r, row, names, combined));
            let installed = optional(read, group, origin)?;
            if installed
                .as_ref()
                .is_some_and(|hits| !hits.is_subset(names))
            {
                return Err("Report archive returned an unrequested module".into());
            }
            Ok(installed)
        }

        fn current(
            &mut self,
            lane: &Lane,
            groups: Groups,
            owner: bool,
            install: &mut Install<'_, R>,
            result: &mut Recovery,
        ) -> Result<()> {
            if groups.is_empty() {
                return Ok(());
            }
            let version = lane.plan["version"]
                .as_str()
                .ok_or("missing Report version")?;
            let mut wanted = BTreeMap::new();
            for (group, row, _) in &groups {
                let asset = row["asset"].as_str().ok_or("missing Report asset name")?;
                wanted.insert(asset, group.as_str());
            }
            let (rows, _) = catalog_rows(self.reader(false)?, version, &lane.source, wanted)?;
            let (selected, conflicts) = archives::candidates(&rows);
            for group in conflicts {
                eprintln!("Conflicting early Report addresses for {group}");
            }
            for (group, mut row, names) in groups {
                let Some(&(tag, bytes, sha)) = selected.get(group.as_str()) else {
                    continue;
                };
                row["version"] = json!(tag);
                row["bytes"] = json!(bytes);
                row["sha256"] = json!(sha);
                if let Some(installed) =
                    self.shard(&group, &row, &names, RecoveryRead::CurrentShard, install)?
                {
                    let all = Vec::<String>::deserialize(&row["members"])?;
                    remember(&mut result.published, group, owner, &all, &installed);
                    result.restored.extend(installed);
                }
            }
            Ok(())
        }

        fn previous(
            &mut self,
            mathlib: &str,
            keys: BTreeMap<String, String>,
            install: &mut Install<'_, R>,
            result: &mut Recovery,
        ) -> Result<()> {
            if keys.is_empty() {
                return Ok(());
            }
            let keys = keys.into_iter().collect::<Vec<_>>();
            let read = worker_baseline(self, mathlib, &keys);
            let Some(mut previous) = optional(read, "previous index", RecoveryRead::PreviousIndex)?
            else {
                return Ok(());
            };
            let Some(groups) = previous.get("groups") else {
                return Ok(());
            };
            let groups = Vec::<(String, Names)>::deserialize(groups)?;
            let count = groups.len();
            let combined = previous["compiler"]
                .as_bool()
                .ok_or("missing Report origin")?;
            let index = previous["index"].take();
            for (group, names) in groups {
                let row = &index["shards"][&group];
                if let Some(installed) = self.shard(
                    &group,
                    row,
                    &names,
                    RecoveryRead::PreviousShard { combined },
                    install,
                )? {
                    result.restored.extend(installed);
                }
            }
            result.base = reusable(index, combined, count);
            Ok(())
        }

        fn recover_shards(
            &mut self,
            lane: &Lane,
            assigned: &Names,
            confirmed: Names,
            install: &mut Install<'_, R>,
        ) -> Result<Recovery> {
            let mut result = Recovery {
                restored: confirmed.clone(),
                confirmed,
                ..Recovery::default()
            };
            for owner in [false, true] {
                let groups = selected(lane, assigned, &result.restored, owner)?;
                self.current(lane, groups, owner, install, &mut result)?;
            }
            let mathlib = lane.plan["mathlib"]
                .as_str()
                .ok_or("missing Report Mathlib")?;
            let previous = keys(lane, "previous", assigned, &result.restored)?;
            self.previous(mathlib, previous, install, &mut result)?;
            let legacy = keys(lane, "legacy", assigned, &result.restored)?;
            if !legacy.is_empty() {
                let version = lane.plan["version"]
                    .as_str()
                    .ok_or("missing Report version")?;
                if let Some(layout) = self.reader(false)?.assigned_layout(version)? {
                    let rows = inputs::early_groups(json!([layout, lane.source, mathlib, legacy]))?;
                    self.current(
                        lane,
                        serde_json::from_value(rows)?,
                        false,
                        install,
                        &mut result,
                    )?;
                }
            }
            Ok(result)
        }
    }

    pub(in crate::report_cache) fn recover(
        root: &Path,
        lane: &Lane,
        reports: &mut Reader,
        compiler: &mut Reader,
        report_deadline: Instant,
        compiler_deadline: Instant,
    ) -> Result<Recovery> {
        let assigned = Names::deserialize(&lane.scope["modules"])?;
        let confirmed = unit_restore::restore_assigned(root, lane, &assigned)?;
        let mut sources = Sources {
            reports,
            compiler,
            report_deadline,
            compiler_deadline,
        };
        installed(root, lane, |install| {
            sources.recover_shards(lane, &assigned, confirmed, install)
        })
    }

    impl Sources<'_, Reader> {
        // Ordinary publication first verifies complete owners, then recovers
        // prior-generation reports before overlapping current source shards.
        pub(in crate::report_cache) fn ordinary(
            &mut self,
            root: &Path,
            lane: &Lane,
            owned: &Names,
            seeded: Names,
            progress: &super::super::publish_progress::Progress,
        ) -> Result<Recovery> {
            installed(root, lane, |install| {
                let mut result = Recovery::default();
                self.current(
                    lane,
                    selected(lane, owned, &seeded, true)?,
                    true,
                    install,
                    &mut result,
                )?;
                progress.recover(result.restored.len())?;
                result.confirmed = result.restored.clone();
                result.restored.extend(seeded);
                let mathlib = lane.plan["mathlib"]
                    .as_str()
                    .ok_or("missing Report Mathlib")?;
                let previous = keys(lane, "previous", owned, &result.restored)?;
                self.previous(mathlib, previous, install, &mut result)?;
                self.current(
                    lane,
                    selected(lane, owned, &result.restored, false)?,
                    false,
                    install,
                    &mut result,
                )?;
                Ok(result)
            })
        }

        pub(in crate::report_cache) fn parents(
            &mut self,
            root: &Path,
            lane: &Lane,
            missing: &Names,
        ) -> Result<Names> {
            let mathlib = lane.plan["mathlib"]
                .as_str()
                .ok_or("missing Report Mathlib")?;
            let keys = missing
                .iter()
                .map(|n| {
                    Ok((
                        n.clone(),
                        lane.targets[n]["key"]
                            .as_str()
                            .ok_or("missing parent key")?
                            .to_owned(),
                    ))
                })
                .collect::<Result<_>>()?;
            let mut result = Recovery::default();
            installed(root, lane, |install| {
                self.previous(mathlib, keys, install, &mut result)
            })?;
            Ok(result.restored)
        }
    }

    fn installed<T>(
        root: &Path,
        lane: &Lane,
        restore: impl FnOnce(&mut Install<'_, Reader>) -> Result<T>,
    ) -> Result<T> {
        let mut reader = None;
        let result = restore(&mut |remote, row, names, combined| {
            let mut modules = BTreeMap::new();
            for name in names {
                let binding = &lane.modules[name];
                let key = lane.targets[name]["key"]
                    .as_str()
                    .ok_or("missing assigned Report key")?;
                let source = binding[0]
                    .as_str()
                    .ok_or("missing assigned Report source")?;
                modules.insert(
                    name.clone(),
                    (key.to_owned(), source.to_owned(), binding[2].clone()),
                );
            }
            final_report::restore_download(root, remote, row, modules, combined, &mut reader)
        });
        if result.is_err() {
            if let Some(mut stream) = reader {
                stream.stop();
            }
        }
        result
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::report_cache::{
            base::{Catalog, Publications},
            release::Asset,
            transport::{inherited_catalog, REPORT_RELEASE_REPO},
        };
        use std::{
            io::{self, Read, Write},
            time::Duration,
        };
        use ureq::{http::Response, Body};

        struct Truncated;
        impl Read for Truncated {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                Err(io::ErrorKind::UnexpectedEof.into())
            }
        }

        #[derive(Clone, Default)]
        struct Remote {
            compiler: bool,
            catalog: Catalog,
            layout: Option<Value>,
            index: Option<Value>,
            paired: Option<Value>,
            checked: usize,
        }

        impl Remote {
            fn add(&mut self, name: &str) {
                let digest = format!("sha256:{}", "a".repeat(64));
                std::sync::Arc::make_mut(&mut self.catalog).insert(
                    name.into(),
                    json!({"size":75, "state":"uploaded", "digest":digest}),
                );
            }
        }

        impl History for Remote {
            fn latest(&mut self, compiler: bool) -> Result<Option<Value>> {
                assert_eq!(compiler, self.compiler);
                Ok(self.index.take())
            }
            fn published(&mut self, version: &str) -> Result<Option<Value>> {
                assert!(self.compiler);
                assert_eq!(version, "prior");
                Ok(self.paired.take())
            }
            fn confirmed(&mut self, _: bool, _: &str, _: &Value) -> Result<bool> {
                panic!("a promoted seed needs the archive, not a header lookup")
            }
        }

        impl Checkpoints for Remote {
            fn layout(&mut self, version: &str) -> Result<Option<Value>> {
                assert_eq!(version, "version");
                Ok(self.layout.take())
            }
            fn check_tag(&mut self, tag: &str, source: &str) -> Result<()> {
                assert_eq!((tag, source), ("version", "source"));
                self.checked += 1;
                Ok(())
            }
            fn parts(&mut self, version: &str) -> Result<Vec<String>> {
                Ok(vec![version.into()])
            }
            fn assets(&mut self, _: &str) -> Result<Option<Catalog>> {
                Ok(Some(self.catalog.clone()))
            }
            fn matches(&self, _: &str, _: &str, _: &Value, _: &str, _: &str) -> Result<bool> {
                panic!("a header alone cannot acknowledge a publication")
            }
        }

        fn lane() -> Lane {
            Lane {
                source: "source".into(),
                lane: 0,
                width: 1,
                modules: json!({}),
                scope: json!({"read_units":[], "previous":[], "legacy":[]}),
                targets: json!({"A":{"key":"a".repeat(64)}, "B":{"key":"b".repeat(64)}}),
                plan: json!({"version":"version", "mathlib":"math", "shards":{}, "source_shards":{}}),
            }
        }

        fn sources<'a>(reports: &'a mut Remote, compiler: &'a mut Remote) -> Sources<'a, Remote> {
            compiler.compiler = true;
            let end = Instant::now() + Duration::from_secs(60);
            Sources {
                reports,
                compiler,
                report_deadline: end,
                compiler_deadline: end,
            }
        }

        #[test]
        fn source_selects_only_missing_names_and_owner_must_install_its_own_full_set() -> Result<()>
        {
            let mut lane = lane();
            lane.plan["source_shards"] =
                json!({"s":{"asset":"source", "members":["A","B","Outside"]}});
            lane.plan["shards"] = json!({"g":{"asset":"owner", "members":["A","B"]}});
            lane.scope["previous"] = json!(["A", "B", "Outside"]);
            let assigned = Names::from(["A".into(), "B".into()]);
            let hit = Names::from(["A".into()]);
            let mut reports = Remote::default();
            let mut compiler = Remote::default();
            reports.add("owner");
            reports.add("source");
            let mut remote = sources(&mut reports, &mut compiler);
            for retry in [false, true] {
                let mut seen = Vec::new();
                let state = remote.recover_shards(
                    &lane,
                    &assigned,
                    hit.clone(),
                    &mut |_, row, names, combined| {
                        assert!(!combined);
                        assert_eq!(row["version"], "version");
                        assert_eq!(row["sha256"], "a".repeat(64));
                        assert_eq!(row["bytes"], 75);
                        seen.push(json!([row["asset"], names]));
                        if row["asset"] == "owner" && !retry {
                            return Ok(hit.clone());
                        }
                        Ok(names.clone())
                    },
                )?;
                assert_eq!(
                    json!(seen),
                    json!([["source", ["B"]], ["owner", ["A", "B"]]])
                );
                assert_eq!(state.confirmed, hit);
                assert_eq!(state.restored, assigned);
                assert_eq!(state.published.contains("g"), retry);
                assert!(!state.published.contains("s"));
            }
            assert_eq!(reports.checked, 4);
            Ok(())
        }

        #[test]
        fn an_unavailable_promoted_shard_retains_its_paired_index_and_allows_legacy() -> Result<()>
        {
            let mut lane = lane();
            lane.scope["previous"] = json!(["A"]);
            lane.scope["legacy"] = json!(["A"]);
            let a = "a".repeat(64);
            let b = "b".repeat(64);
            let mut shard = inputs::shard_row(json!(["math", "k", [["A", a]]]))?;
            shard["version"] = json!("prior-report");
            let index = json!({"kind":"report", "compiler_version":"prior", "source":"old", "mathlib":"math",
                "targets":{"A":{"key":a,"shard":"G","compiler_input":"i","report_inputs":[]}},
                "shards":{"G":shard}});
            let mut compiler = Remote {
                paired: Some(json!({"kind":"compiler","version":"prior","source":"old",
                "mathlib":"math","targets":{"A":{"key":"i","shard":"G"}},
                "shards":{"G":{"key":"k","members":["A"]}}})),
                ..Remote::default()
            };
            let fp = inputs::shard_fingerprint(json!(["math", [["A", a], ["B", b]]]))?;
            let asset = format!("early-report-{}.tar.gz", fp.as_str().unwrap());
            let mut reports = Remote {
                index: Some(index.clone()),
                layout: Some(json!({
                    "schema":"report-progress-v1", "source":"source","mathlib":"math",
                    "groups":[["old",{"asset":asset, "fingerprint":fp, "members":{"A":a, "B":b}}]]
                })),
                ..Remote::default()
            };
            reports.add(&asset);
            let assigned = Names::from(["A".into()]);
            // A separate promoted Report and a legacy shard both use the
            // Report reader. Only the legacy download may lose its last chunk.
            for truncated in ["prior-report", "version"] {
                let mut attempts = Vec::new();
                let result = sources(&mut reports.clone(), &mut compiler.clone()).recover_shards(
                    &lane,
                    &assigned,
                    Names::new(),
                    &mut |_, row, _, combined| {
                        assert!(!combined);
                        attempts.push(row["version"].clone());
                        if row["version"] == truncated {
                            return Err(Failure::truncated(true).into());
                        }
                        Err("unavailable".into())
                    },
                );
                if truncated == "prior-report" {
                    assert_eq!(attempts, [json!("prior-report")]);
                    assert!(result.is_err_and(|error| fatal(&*error)));
                } else {
                    assert_eq!(attempts, [json!("prior-report"), json!("version")]);
                    assert!(result?.restored.is_empty());
                }
            }
            let mut seen = Vec::new();
            let state = sources(&mut reports, &mut compiler).recover_shards(
                &lane,
                &assigned,
                Names::new(),
                &mut |r, row, names, combined| {
                    assert!(!r.compiler && !combined);
                    assert_eq!(names, &assigned);
                    seen.push(row["version"].clone());
                    if row["version"] == "prior-report" {
                        return Err("incomplete previous download".into());
                    }
                    assert_eq!(row["members"], json!(["A", "B"]));
                    Ok(names.clone())
                },
            )?;
            assert_eq!(seen, [json!("prior-report"), json!("version")]);
            assert_eq!(state.restored, assigned);
            assert!(state.confirmed.is_empty() && state.published.is_empty());
            assert_eq!(state.base, Some(index));
            Ok(())
        }

        #[test]
        fn combined_history_uses_its_own_budget_and_cannot_supply_a_physical_base() -> Result<()> {
            let mut lane = lane();
            lane.scope["previous"] = json!(["A", "B"]);
            let mut reports = Remote::default();
            let mut compiler = Remote {
                index: Some(json!({"mathlib":"math","targets":{
                "A":{"report_inputs":[],"shard":"G","key":"a".repeat(64)},
                "B":{"report_inputs":[],"shard":"G","key":"other"}},
                "shards":{"G":{"version":"combined"}}})),
                ..Remote::default()
            };
            let assigned = Names::from(["A".into(), "B".into()]);
            {
                let mut remote = sources(&mut reports, &mut compiler);
                remote.compiler_deadline = Instant::now();
                let state =
                    remote.recover_shards(&lane, &assigned, Names::new(), &mut |_, _, _, _| {
                        panic!("expired read")
                    })?;
                assert!(state.restored.is_empty() && state.base.is_none());
                assert!(remote.compiler.index.is_some());
            }
            let state = sources(&mut reports, &mut compiler).recover_shards(
                &lane,
                &assigned,
                Names::new(),
                &mut |r, row, names, combined| {
                    assert!(r.compiler && combined);
                    assert_eq!(row["version"], "combined");
                    assert_eq!(json!(names), json!(["A"]));
                    Ok(names.clone())
                },
            )?;
            assert_eq!(json!(state.restored), json!(["A"]));
            assert!(state.base.is_none() && state.published.is_empty());
            Ok(())
        }

        #[test]
        fn truncated_chunked_source_or_owner_skips_only_that_group() -> Result<()> {
            for kind in ["source_shards", "shards"] {
                let root = tempfile::tempdir()?;
                let mut lane = lane();
                lane.plan[kind] = json!({
                    "g":{"asset":"broken","key":"broken","members":["A"],
                         "artifact_kind":"report","fingerprint":"f".repeat(64)},
                    "h":{"asset":"next","members":["B"]}
                });
                let mut reports = Remote::default();
                reports.add("broken");
                reports.add("next");
                let mut compiler = Remote::default();
                let mut seen = Vec::new();
                let state = sources(&mut reports, &mut compiler).recover_shards(
                    &lane,
                    &Names::from(["A".into(), "B".into()]),
                    Names::new(),
                    &mut |remote, row, names, combined| {
                        seen.push(row["asset"].clone());
                        if row["asset"] == "next" {
                            return Ok(names.clone());
                        }
                        let modules = BTreeMap::from([(
                            "A".into(),
                            ("k".into(), "A.lean".into(), Value::Null),
                        )]);
                        final_report::restore_download(
                            root.path(),
                            remote,
                            row,
                            modules,
                            combined,
                            &mut None,
                        )
                    },
                )?;
                assert_eq!(seen, [json!("broken"), json!("next")]);
                assert_eq!(reports.checked, 2);
                assert_eq!(json!(state.restored), json!(["B"]));
                assert!(state.confirmed.is_empty() && !state.published.contains("g"));
                assert_eq!(state.published.contains("h"), kind == "shards");
                assert!(!root.path().join(".lake/build").exists());
            }
            Ok(())
        }

        #[test]
        fn interrupted_or_unrequested_installation_stops_before_the_next_archive() {
            let mut lane = lane();
            lane.plan["shards"] = json!({"g":{"asset":"first", "members":["A"]},
                                         "h":{"asset":"second","members":["B"]}});
            let assigned = Names::from(["A".into(), "B".into()]);
            let mut reports = Remote::default();
            reports.add("first");
            reports.add("second");
            let mut compiler = Remote::default();
            for outcome in [
                Err(Cancelled.into()),
                Err(io::Error::from(io::ErrorKind::Interrupted).into()),
                Err(
                    inherited_catalog(Response::new(Body::builder().reader(Truncated)))
                        .unwrap_err()
                        .into(),
                ),
                Ok(Names::from(["B".into()])),
            ] {
                let mut once = Some(outcome);
                let state = sources(&mut reports, &mut compiler).recover_shards(
                    &lane,
                    &assigned,
                    Names::new(),
                    &mut |_, _, _, _| once.take().expect("second install"),
                );
                assert!(state.is_err() && once.is_none());
            }
        }

        impl Publications for Remote {
            fn index(&mut self, _: &str, _: bool) -> Result<Value> {
                panic!("an addressed archive is already bound")
            }
            fn shard(
                &mut self,
                combined: bool,
                version: &str,
                asset: &str,
                key: &str,
                sha: &str,
                size: u64,
                mut dest: &std::fs::File,
            ) -> Result<()> {
                assert!(!combined);
                if asset == "broken" {
                    self.checked += 1;
                    let mut attempts = 0;
                    let shard = Asset {
                        repo: REPORT_RELEASE_REPO,
                        compiler: None,
                        id: 17,
                        name: asset,
                        version,
                        size,
                        sha,
                    };
                    let error = shard
                        .transfer(
                            dest,
                            Instant::now() + Duration::from_secs(60),
                            |request| {
                                attempts += 1;
                                let mut reply =
                                    Response::builder().header("transfer-encoding", "chunked");
                                let prefix = if attempts == 1 {
                                    assert!(request.range.is_none());
                                    b"abc".as_slice()
                                } else {
                                    assert_eq!(request.range.as_deref(), Some("bytes=3-74"));
                                    reply =
                                        reply.status(206).header("content-range", "bytes 3-74/75");
                                    b"".as_slice()
                                };
                                Ok(reply
                                    .body(Body::builder().reader(prefix.chain(Truncated)))
                                    .unwrap())
                            },
                            |_| {},
                        )
                        .unwrap_err();
                    assert_eq!(attempts, 5);
                    assert!(error.catalog_framing && error.interrupted);
                    assert_eq!(dest.metadata()?.len(), 0);
                    return Err(error.into());
                }
                assert_eq!(
                    (version, asset, key, size),
                    ("version", "archive", "archive", 75)
                );
                self.checked += 1;
                dest.write_all(&[0; 75])?;
                Ok(())
            }
        }

        #[test]
        fn rejects_misbound_inventory_before_download_and_wrong_fingerprint_before_lake(
        ) -> Result<()> {
            let root = tempfile::tempdir()?;
            let mut reports = Remote::default();
            let mut row = json!({"version":"version","asset":"archive","key":"archive","bytes":75,
                "sha256":"e".repeat(64),"members":["B"],"artifact_kind":"report","fingerprint":"f".repeat(64)});
            let modules =
                BTreeMap::from([("A".into(), ("k".into(), "A.lean".into(), Value::Null))]);
            let mut reader = None;
            let run = |r: &mut Remote, row: &Value, reader: &mut _| {
                final_report::restore_download(root.path(), r, row, modules.clone(), false, reader)
            };
            assert!(run(&mut reports, &row, &mut reader).is_err());
            assert_eq!(reports.checked, 0);
            row["members"] = json!(["A", "B"]);
            assert_eq!(
                run(&mut reports, &row, &mut reader)
                    .unwrap_err()
                    .to_string(),
                "wrong report fingerprint"
            );
            assert_eq!(reports.checked, 1);
            assert!(reader.is_none() && !root.path().join(".lake/build").exists());
            Ok(())
        }
    }
}
