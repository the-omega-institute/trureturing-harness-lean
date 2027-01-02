//! Restore the exact compiler selection for an ordinary Report batch.
//! A clean replacement is allowed only after every pending module verifies.
use crate::publication_policy::equal_bytes;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

mod units;

#[cfg(any(test, verus_keep_ghost))]
mod tests;

enum Selection {
    Fresh,
    Keep,
    Replace,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action == Selection::Fresh) == installed.is_none(),
    (action == Selection::Keep) == (installed matches Some(old) && old@ == digest@),
    (action == Selection::Replace) == (installed matches Some(old) && old@ != digest@),
))]
fn select(installed: Option<&[u8]>, digest: &[u8]) -> Selection {
    match installed {
        None => Selection::Fresh,
        Some(previous) if equal_bytes(previous, digest) => Selection::Keep,
        Some(_) => Selection::Replace,
    }
}

// Comparing only lengths would let a sibling replace a missing member.
// The verified path set is collected from the installer's acceptance callback.
#[cfg_attr(verus_keep_ghost, verus_spec(ready =>
    requires obeys_cmp::<K>(),
    ensures ready == (names@ == restored@ && names@ == verified@.dom()),
))]
fn complete<K: Ord, V>(
    names: &BTreeSet<K>,
    restored: &BTreeSet<K>,
    verified: &BTreeMap<K, V>,
) -> bool {
    if names.len() != restored.len() || names.len() != verified.len() {
        return false;
    }
    let mut rows = names.iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(),
            0 <= rows@.0 <= rows@.1.len(),
            rows@.1.to_set() == names@,
            names@.len() == restored@.len() == verified@.dom().len(),
            forall|i:int| 0 <= i < rows@.0 ==> restored@.contains(#[trigger] rows@.1[i])
                && verified@.contains_key(rows@.1[i]),
        decreases rows@.1.len() - rows@.0,
    ))]
    loop {
        let Some(name) = rows.next() else {
            #[cfg(verus_keep_ghost)]
            let restored_finiteness = restored.iter();
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(rows@.0 == rows@.1.len());
                assert forall|k: K| #[trigger] names@.contains(k) implies restored@.contains(k)
                    && verified@.contains_key(k) by {
                    assert(rows@.1.to_set().contains(k));
                    let i = rows@.1.index_of(k);
                    assert(rows@.1[i] == k);
                }
                assert(names@.finite());
                assert(restored_finiteness@.1.to_set() == restored@);
                assert(restored@.finite());
                assert(verified@.dom().finite());
                assert(names@.subset_of(restored@));
                assert(names@.subset_of(verified@.dom()));
                vstd::set_lib::lemma_subset_equality(names@, restored@);
                vstd::set_lib::lemma_subset_equality(names@, verified@.dom());
            }
            return true;
        };
        if !restored.contains(name) || !verified.contains_key(name) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(names@.contains(*name)); }
            return false;
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::Inputs;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{select, units, Selection};
    use crate::{
        compiler_install::runtime::{check_space, field, RestoreRequest, Shard},
        report_cache::{
            base::Publications,
            catalog_checkout::{Source, Sources},
            final_outputs, final_repair,
            publish_progress::{self, Progress},
            reuse::{Names, Result},
            reuse_units,
        },
        report_pair::compiler_key,
        report_shard::InstallMask,
        report_trace,
    };
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::{
        cell::RefCell,
        collections::BTreeMap,
        fs,
        path::{Path, PathBuf},
        time::Instant,
    };

    pub(in crate::report_cache) struct Inputs<'a> {
        pub root: &'a Path,
        pub modules: &'a Value,
        pub targets: &'a Value,
        pub rows: &'a [Value],
        pub progress: &'a Progress,
        pub snapshot: bool,
        pub deadline: Instant,
    }

    struct Group<'a> {
        row: &'a Value,
        names: Names,
        fresh: Names,
    }

    impl Inputs<'_> {
        fn resolve<'a>(&'a self, summary: &'a Value) -> Result<&'a Value> {
            let row = summary["_index"]
                .as_u64()
                .and_then(|i| usize::try_from(i).ok())
                .and_then(|i| self.rows.get(i))
                .ok_or("missing compiler inventory row")?;
            for key in crate::report_cache::publish_inventory::ADDRESS_FIELDS {
                if summary.get(key) != row.get(key) {
                    return Err("compiler inventory differs from its selected row".into());
                }
            }
            Ok(row)
        }

        pub(in crate::report_cache) fn install(
            &self,
            available: &Value,
            needed: &Names,
            installed: &mut BTreeMap<String, String>,
            remote: &mut impl Publications,
        ) -> Result<Option<String>> {
            let mut done = 0;
            let mut groups = BTreeMap::new();
            // The old driver visits combined archives before compiler-only
            // archives. Within each family make unordered membership stable.
            for name in needed {
                let row =
                    self.resolve(available.get(name).ok_or("missing compiler prerequisite")?)?;
                let separate = match row.get("artifact_kind") {
                    None | Some(Value::Null) => false,
                    Some(kind) if kind == "compiler" => true,
                    _ => return Err("invalid report compiler prerequisite kind".into()),
                };
                let digest = field(row, "sha256")?;
                let fresh =
                    match select(installed.get(name).map(String::as_bytes), digest.as_bytes()) {
                        Selection::Fresh => true,
                        Selection::Replace => false,
                        Selection::Keep => {
                            done += 1;
                            continue;
                        }
                    };
                let group = groups
                    .entry((separate, field(row, "version")?, field(row, "asset")?))
                    .or_insert_with(|| Group {
                        row,
                        names: Names::new(),
                        fresh: Names::new(),
                    });
                if field(group.row, "sha256")? != digest || group.row["cache_id"] != row["cache_id"]
                {
                    return Err("conflicting compiler archive addresses".into());
                }
                group.names.insert(name.clone());
                if fresh {
                    group.fresh.insert(name.clone());
                }
            }
            let progress = |done, suffix: &str| {
                self.progress.activity(
                    "install compiler inputs",
                    &format!("installed {done}/{} required modules{suffix}", needed.len()),
                )
            };
            progress(done, "")?;
            for ((_, _, asset), Group { row, names, fresh }) in groups {
                let first = names.first().ok_or("empty compiler group")?;
                progress(done, &format!(", reading {asset} for {first}"))?;
                let digest = field(row, "sha256")?;
                let mut restored = Names::new();
                for clean in [false, true] {
                    let remaining;
                    let pending = if clean {
                        remaining = names.difference(&restored).cloned().collect();
                        &remaining
                    } else {
                        &fresh
                    };
                    if pending.is_empty() {
                        continue;
                    }
                    if clean {
                        let conflicts = pending
                            .intersection(&fresh)
                            .map(String::as_str)
                            .collect::<Vec<_>>();
                        if !conflicts.is_empty() {
                            publish_progress::line(&format!(
                                "Existing runner outputs conflict with {asset} for {}; checking these compiler inputs in an empty directory.",
                                conflicts.join(", ")
                            ))?;
                        }
                    }
                    let Some(added) = self.restore(row, pending, clean, installed, remote)? else {
                        return Ok(Some(units::address(row)?.to_owned()));
                    };
                    if !clean {
                        for name in &added {
                            installed.insert(name.clone(), digest.to_owned());
                        }
                        restored = added;
                    }
                }
                done += names.len();
                progress(done, "")?;
            }
            Ok(None)
        }

        fn modules_for(&self, names: &Names) -> Result<(Sources, Value)> {
            let mut sources = Sources::new();
            let mut modules = serde_json::Map::new();
            for name in names {
                let source = self
                    .modules
                    .get(name)
                    .ok_or("missing compiler worker module")?;
                // report_progress_units.module_inventory projects just these
                // three fields. Compiler-worker overlays are not Report inputs.
                let mut layout = serde_json::Map::new();
                layout.insert("build".into(), source["build"].clone());
                layout.insert("package".into(), source["package"].clone());
                layout.insert("extra_builds".into(), json!([]));
                layout.insert("shared_builds".into(), json!([]));
                layout.insert("plugin_input".into(), json!(false));
                layout.insert("conditional_backends".into(), json!(false));
                sources.insert(
                    name.clone(),
                    Source {
                        source: field(source, "source")?.to_owned(),
                        layout,
                    },
                );
                modules.insert(name.clone(), final_repair::module(&sources, name)?);
            }
            Ok((sources, Value::Object(modules)))
        }

        fn restore(
            &self,
            row: &Value,
            pending: &Names,
            clean: bool,
            installed: &mut BTreeMap<String, String>,
            remote: &mut impl Publications,
        ) -> Result<Option<Names>> {
            let asset = field(row, "asset")?;
            let sha = field(row, "sha256")?;
            let mut members = Vec::new();
            for name in pending {
                let target = self.targets.get(name).ok_or("missing compiler target")?;
                if compiler_key(
                    target.get("compiler_input").map(Value::as_str),
                    target["key"].as_str(),
                )
                .is_some_and(|key| !key.is_empty())
                {
                    members.push(name.clone());
                }
            }
            if members.is_empty() && !clean {
                return Ok(Some(Names::new()));
            }
            // Both the clean stage and the selected download create .lake
            // before the archive's membership is checked.
            let lake = self.root.join(".lake");
            if lake.is_symlink() {
                return Err("unsafe restore destination".into());
            }
            fs::create_dir_all(&lake)?;
            if members.is_empty() {
                return Err(incomplete(asset, pending, &Names::new()));
            }
            let indexed = Names::deserialize(&row["members"])?;
            if !reuse_units::complete(&members, &indexed) {
                return Err("shard content differs from publication index".into());
            }
            let size = row["bytes"].as_u64().ok_or("missing archive size")?;
            check_space(&lake, size)?;
            let version = field(row, "version")?;
            let file = if version == "actions-cache" {
                let Some(file) = units::read(&lake, row, size, self.snapshot, self.deadline)?
                else {
                    return Ok(None);
                };
                file
            } else {
                let file = tempfile::tempfile_in(&lake)?;
                remote.shard(true, version, asset, field(row, "key")?, sha, size, &file)?;
                file
            };
            let (sources, modules) = self.modules_for(pending)?;
            let request = RestoreRequest {
                members,
                candidates: false,
                lake_seeds: Names::new(),
            };
            locked(self.root, |guard| {
                let mask = InstallMask::block()?;
                let scratch = tempfile::tempdir_in(&lake)?;
                let live = lake.join("build");
                let incoming = scratch.path().join("incoming");
                let mut verified = BTreeMap::<String, Names>::new();
                let result = Shard {
                    row,
                    modules: &modules,
                    request: &request,
                    dest: if clean { &incoming } else { &live },
                    scratch: scratch.path(),
                }
                .install(
                    file,
                    |name| (pending.contains(name), false),
                    || Ok(mask.check()?),
                    |files: &[&PathBuf], traces| {
                        report_trace::artifact_readings(
                            &mut None,
                            self.root.to_owned(),
                            json!({"files":files,"localTraces":traces,"traces":[]}),
                            Some(&mask),
                        )
                    },
                    || Ok(mask.check()?),
                    || mask.check(),
                    |name, paths| {
                        if clean {
                            verified.insert(name.to_owned(), Names::deserialize(paths)?);
                        }
                        Ok(())
                    },
                )
                .map_err(crate::final_report::prerequisite_error)?;
                mask.check()?;
                if result.skipped
                    || result.restored.len() + result.conflicts.len() != request.members.len()
                {
                    return Err("incomplete compiler installation result".into());
                }
                if clean {
                    if !super::complete(pending, &result.restored, &verified) {
                        return Err(incomplete(asset, pending, &result.restored));
                    }
                    if !live.try_exists()? {
                        fs::create_dir(&live)?;
                    }
                    let output = RefCell::new(Ok(()));
                    let adopted = final_repair::adopt(
                        guard,
                        &live,
                        &incoming,
                        &sources,
                        &verified,
                        || {
                            if output.borrow().is_err() {
                                return Err(std::io::Error::other(
                                    "compiler progress output failed",
                                ));
                            }
                            mask.check()
                        },
                        |name, displaced| {
                            installed.insert(name.to_owned(), sha.to_owned());
                            let detail = displaced
                                .first()
                                .map(|p| format!(", including {p}"))
                                .unwrap_or_default();
                            let line = format!("Installed verified compiler {name} from {asset} ({sha}) after replacing {} local paths{detail}.\n",displaced.len());
                            *output.borrow_mut() =
                                publish_progress::write_checked(line.as_bytes(), &mask);
                        },
                    );
                    output.into_inner()?;
                    adopted.map_err(|error| {
                        let text = error.to_string();
                        if let Some(path) =
                            text.strip_prefix("unsafe local compiler prerequisite: ")
                        {
                            if let Some((name, _)) =
                                verified.iter().find(|(_, paths)| paths.contains(path))
                            {
                                return format!(
                                    "unsafe local compiler prerequisite {name}: {path}"
                                )
                                .into();
                            }
                        }
                        error
                    })?;
                }
                scratch.close()?;
                mask.check()?;
                Ok(Some(result.restored))
            })
        }
    }

    pub(super) fn locked<T>(
        root: &Path,
        install: impl FnOnce(&fs::File) -> Result<T>,
    ) -> Result<T> {
        let guard = final_outputs::lock(root)?;
        let result = install(&guard);
        // Concurrent process launches can hold the open file description
        // between fork and exec. Release our checkout before the next shard,
        // including when this installation only completed some members.
        guard.unlock()?;
        result
    }

    fn incomplete(asset: &str, pending: &Names, restored: &Names) -> Box<dyn std::error::Error> {
        let missing = pending
            .difference(restored)
            .map(String::as_str)
            .collect::<Vec<_>>();
        format!(
            "incomplete report compiler prerequisites in clean restore of {asset}: {}",
            missing.join(", ")
        )
        .into()
    }
}
