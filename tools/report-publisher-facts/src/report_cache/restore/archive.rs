#![cfg(not(verus_keep_ghost))]
//! Recover early groups, canonical owners and published Report shards. The
//! only cross-batch reuse is an exact address of an immutable published shard.
use super::super::{
    base::Reader,
    batch,
    evidence::Checkpoints,
    evidence_current::catalog_rows,
    lane_restore,
    reuse::{Names, Result},
    unit_install::{Cancelled, Installer},
};
use crate::{archives, final_report, inputs, policy, report_shard};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, VecDeque},
    env, fs,
    path::Path,
    rc::Rc,
    time::Instant,
};
use tempfile::{NamedTempFile, TempPath};

type Selections = BTreeMap<String, Names>;
type Modules = BTreeMap<String, (String, Value)>;

fn observed() -> bool {
    super::observing(
        env::var_os("LEAN_CACHE_OBSERVE").map(|v| v == "1"),
        env::var("GITHUB_ACTIONS").as_deref() == Ok("true"),
        env::var("GITHUB_JOB").as_deref() == Ok("current"),
    )
}

pub(super) fn observe(kind: &str, name: &str, reason: &str) {
    if observed() {
        eprintln!(
            "LEAN_CACHE_OBSERVATION {}",
            json!({"kind":kind,"module":name,"reason":reason})
        );
    }
}

// Keep download time separate from the wait in the prefetch queue. A failed
// download has no verified transport, size, or local restore time.
pub(super) struct Transfer<'a, M> {
    kind: &'static str,
    shard: &'a str,
    members: M,
    cached: Option<bool>,
    size: Option<u64>,
    download: u128,
}

impl<'a, M: ExactSizeIterator<Item = &'a String> + Clone> Transfer<'a, M> {
    fn report(&self, status: &str) {
        for name in self.members.clone() {
            observe(self.kind, name, status);
        }
    }

    fn finish(&self, restore: Option<u128>, ok: bool) {
        if observed() {
            let transport = self.cached.map(|hit| {
                if hit {
                    "actions-cache"
                } else {
                    "github-release"
                }
            });
            eprintln!(
                "LEAN_CACHE_TRANSFER {}",
                json!({"kind":self.kind,"shard":self.shard,"selected":self.members.len(),
                "transport":transport,"archive_bytes":self.size,"download_ns":self.download,
                "restore_ns":restore,"status":if ok{"completed"}else{"failed"}})
            );
        }
    }

    pub(super) fn fetch<T>(
        kind: &'static str,
        shard: &'a str,
        members: M,
        fetch: impl FnOnce() -> Result<(T, Option<bool>, u64)>,
    ) -> Result<(T, Self)> {
        let start = Instant::now();
        let result = fetch();
        let mut transfer = Self {
            kind,
            shard,
            members,
            cached: None,
            size: None,
            download: start.elapsed().as_nanos(),
        };
        let (file, cached, size) = result.inspect_err(|_| {
            transfer.report("download-failed");
            transfer.finish(None, false);
        })?;
        transfer.cached = cached;
        transfer.size = Some(size);
        transfer.report("fetched");
        Ok((file, transfer))
    }

    pub(super) fn install<T>(self, install: impl FnOnce() -> Result<T>) -> Result<T> {
        let start = Instant::now();
        let result = install().inspect_err(|_| self.report("restore-failed"));
        self.finish(Some(start.elapsed().as_nanos()), result.is_ok());
        result
    }
}

pub(in crate::report_cache) fn matching(
    layout: &Value,
    source: &str,
    mathlib: &str,
    wanted: &Names,
    targets: &Value,
) -> Result<(Value, Selections)> {
    let groups = layout["groups"]
        .as_object()
        .ok_or("invalid early report layout")?;
    let layout = json!({"schema":layout["schema"],"source":layout["source"],"mathlib":layout["mathlib"],
        "groups":groups.iter().collect::<Vec<_>>()});
    let current = wanted
        .iter()
        .map(|n| (n, &targets[n]["key"]))
        .collect::<BTreeMap<_, _>>();
    let chosen = inputs::early_groups(json!([layout, source, mathlib, current]))?;
    let mut rows = json!({});
    let mut selections = Selections::new();
    for (group, row, hits) in serde_json::from_value::<Vec<(String, Value, Names)>>(chosen)? {
        rows[&group] = row;
        selections.insert(group, hits);
    }
    Ok((rows, selections))
}

#[derive(Deserialize, PartialEq, Eq)]
struct Address {
    version: String,
    asset: String,
    key: String,
    sha256: String,
    bytes: u64,
}

impl Address {
    fn download(&self, reader: &mut Reader, parent: &Path) -> Result<(Rc<TempPath>, bool)> {
        let file = NamedTempFile::new_in(parent)?;
        let hit = self.fetch(reader, false, file.as_file())?;
        Ok((Rc::new(file.into_temp_path()), hit))
    }

    fn fetch(&self, reader: &mut Reader, combined: bool, file: &fs::File) -> Result<bool> {
        reader.read_shard(
            combined,
            &self.version,
            &self.asset,
            &self.key,
            &self.sha256,
            self.bytes,
            file,
        )
    }
}

// Keep closed paths rather than one descriptor per cached shard. TempPath
// removes only the private copy when the last outstanding use ends.
#[derive(Default)]
struct Archives {
    files: VecDeque<(Address, Rc<TempPath>)>,
    bytes: u64,
}

impl Archives {
    fn free(parent: &Path) -> Result<u128> {
        let stat = rustix::fs::statvfs(parent)?;
        Ok(u128::from(stat.f_bavail) * u128::from(stat.f_frsize))
    }
    fn evict(&mut self, limit: u128) {
        while u128::from(self.bytes) > limit {
            let Some((row, _)) = self.files.pop_front() else {
                break;
            };
            self.bytes -= row.bytes;
        }
    }
    fn get(
        &mut self,
        reader: &mut Reader,
        parent: &Path,
        address: Address,
    ) -> Result<(Rc<TempPath>, Option<bool>)> {
        let limit = (u128::from(self.bytes) + Self::free(parent)?).saturating_sub(6 << 30);
        self.evict(limit);
        if let Some(i) = self.files.iter().position(|(a, _)| a == &address) {
            let (_, path) = self.files.remove(i).ok_or("missing cached Report shard")?;
            self.files.push_back((address, path.clone()));
            return Ok((path, None));
        }
        self.evict(limit.saturating_sub(u128::from(address.bytes)));
        let (file, hit) = address.download(reader, parent)?;
        if super::retain(address.bytes, Self::free(parent)?) {
            self.evict((2 << 30) - u128::from(address.bytes));
            self.bytes += address.bytes;
            self.files.push_back((address, file.clone()));
        }
        Ok((file, Some(hit)))
    }
}

enum Published {
    Separate(Rc<TempPath>),
    Combined(fs::File),
}

pub(in crate::report_cache) struct Recovery<'a> {
    pub(super) root: &'a Path,
    pub(super) destination: &'a Path,
    pub(super) modules: &'a Value,
    pub(super) targets: &'a Value,
    source: &'a str,
    pub(super) mathlib: &'a str,
    archives: Archives,
    pub(super) projections: bool,
    pub(super) trusted: bool,
}

pub(super) fn admit<T: Default>(official: bool, read: Result<T>, what: &str) -> Result<T> {
    let error = read.as_ref().err();
    let cancelled = error.is_some_and(|e| e.is::<Cancelled>());
    let interrupted = error.is_some_and(|e| final_report::interrupted(e.as_ref()));
    super::recover(read, official, cancelled, interrupted, |error| {
        eprintln!("Early report {what}: {error}");
        T::default()
    })
}

pub(super) fn modules_for(modules: &Value, names: &Names) -> Result<Modules> {
    names
        .iter()
        .map(|n| {
            let binding = &modules[n];
            let source = binding[0]
                .as_str()
                .ok_or("requested report is outside the checkout")?;
            Ok((n.to_owned(), (source.to_owned(), binding[2].clone())))
        })
        .collect()
}

impl<'a> Recovery<'a> {
    pub(in crate::report_cache) fn new(
        root: &'a Path,
        modules: &'a Value,
        targets: &'a Value,
        source: &'a str,
        mathlib: &'a str,
        destination: &'a Path,
    ) -> Result<Self> {
        if !root.is_absolute() || !destination.is_absolute() || destination.parent().is_none() {
            return Err("unsafe report destination".into());
        }
        Ok(Self {
            root,
            destination,
            modules,
            targets,
            source,
            mathlib,
            archives: Archives::default(),
            projections: false,
            trusted: false,
        })
    }

    fn parent(&self) -> Result<std::path::PathBuf> {
        let dir = self
            .destination
            .parent()
            .ok_or("missing report destination parent")?;
        if dir.is_symlink() || self.destination.is_symlink() {
            return Err("unsafe report destination".into());
        }
        fs::create_dir_all(dir)?;
        // All three callers have a supervisor that owns the downloads
        // across termination. The installation stage stays beside the build.
        let supervised = [
            "TRURETURING_REPORT_BACKFILL_PARENT",
            "TRURETURING_REPORT_SEED_PARENT",
            "TRURETURING_REPORT_RESTORE_PARENT",
        ]
        .iter()
        .any(|name| std::env::var_os(name).is_some());
        Ok(if supervised {
            std::env::temp_dir()
        } else {
            dir.to_owned()
        })
    }

    fn install(
        &self,
        file: &Path,
        row: &Value,
        wanted: &Names,
        candidates: Names,
    ) -> Result<Names> {
        let modules = modules_for(self.modules, wanted)?;
        let mut installer = Installer::at(
            self.root,
            self.destination,
            &modules,
            false,
            self.projections,
            candidates,
        )?;
        installer.install(file, row, row, wanted)
    }

    pub(in crate::report_cache) fn actions(&mut self, wanted: &Names) -> Result<Names> {
        if wanted.is_empty() {
            return Ok(Names::new());
        }
        let mut keys = BTreeMap::new();
        for name in wanted {
            let key = self.targets[name]["key"]
                .as_str()
                .filter(|s| policy::report_digest(s.as_bytes()))
                .ok_or("invalid report input key for Actions Cache")?;
            keys.insert(key, name);
        }
        let modules = modules_for(self.modules, wanted)?;
        let mut pending = None;
        let mut installer = Installer::at(
            self.root,
            self.destination,
            &modules,
            self.trusted,
            self.projections,
            Names::new(),
        )?;
        lane_restore::install_facets(
            &mut installer,
            self.mathlib,
            keys,
            &mut |args, seconds| batch::facet_read(args, seconds, &mut pending),
            true,
        )
    }

    pub(in crate::report_cache) fn legacy(
        &mut self,
        reader: &mut Reader,
        layout: &Value,
        wanted: &Names,
    ) -> Result<Names> {
        let (rows, selections) = matching(layout, self.source, self.mathlib, wanted, self.targets)?;
        self.verified(reader, &rows, &selections)
    }

    pub(in crate::report_cache) fn verified(
        &mut self,
        reader: &mut Reader,
        rows: &Value,
        selections: &Selections,
    ) -> Result<Names> {
        let mut hits = Names::new();
        if selections.is_empty() {
            return Ok(hits);
        }
        let version = format!("lean-modules-{}-report", self.source);
        let mut wanted = BTreeMap::new();
        for key in selections.keys() {
            wanted.insert(
                rows[key]["asset"]
                    .as_str()
                    .ok_or("missing early report asset")?,
                key.as_str(),
            );
        }
        let (choices, _) = catalog_rows(reader, &version, self.source, wanted)?;
        for (group, (tag, size, digest)) in archives::candidates(&choices).0 {
            let mut row = rows[group].clone();
            row["version"] = json!(tag);
            row["bytes"] = json!(size);
            row["sha256"] = json!(digest);
            let read = (|| {
                let (file, _) = Address::deserialize(&row)?.download(reader, &self.parent()?)?;
                self.install(&file, &row, &selections[group], Names::new())
            })();
            hits.extend(admit(false, read, group)?);
        }
        Ok(hits)
    }

    pub(in crate::report_cache) fn owners(
        &mut self,
        reader: &mut Reader,
        layout: &Value,
        wanted: &Names,
    ) -> Result<Names> {
        let mut hits = Names::new();
        if layout["schema"] != "report-progress-v1"
            || layout["layout_kind"] != "compiler-owners"
            || layout["source"] != self.source
            || layout["mathlib"] != self.mathlib
        {
            return Ok(hits);
        }
        let current = wanted
            .iter()
            .filter(|n| self.targets.get(*n).is_some())
            .map(|n| (n, &self.targets[n]["key"]))
            .collect::<BTreeMap<_, _>>();
        let (keys, requested, expected): (BTreeMap<String, String>, Names, Names) =
            serde_json::from_value(archives::compiler_owners(json!([
                self.mathlib,
                layout["mathlib_version"],
                layout["groups"],
                current
            ]))?)?;
        if requested.is_empty() {
            return Ok(hits);
        }
        let version = format!("lean-modules-{}-report", self.source);
        reader.require_tag(&version, self.source)?;
        let mut candidates = Vec::new();
        for tag in reader.parts(&version)? {
            let Some(assets) = reader.assets(&tag)? else {
                continue;
            };
            let mut matching = expected
                .iter()
                .filter_map(|name| assets.get(name).map(|row| (name, row)))
                .peekable();
            if matching.peek().is_some() && tag != version {
                reader.require_tag(&tag, self.source)?
            }
            for (name, row) in matching {
                candidates.push((
                    name.clone(),
                    tag.clone(),
                    row["state"].clone(),
                    row["size"].clone(),
                    row["digest"].clone(),
                ));
            }
        }
        for (asset, (tag, size, digest)) in archives::candidates(&candidates).0 {
            let read = (|| {
                let mut row = json!({"key":asset,"asset":asset,"version":tag,"sha256":digest,"bytes":size,"artifact_kind":"report"});
                let (file, _) = Address::deserialize(&row)?.download(reader, &self.parent()?)?;
                let members: Names =
                    serde_json::from_value(report_shard::members(json!(&**file))?)?;
                if members.is_empty() || members.iter().any(|n| !keys.contains_key(n)) {
                    return Err("canonical report members are outside the pinned layout".into());
                }
                let selected = members
                    .iter()
                    .filter(|n| super::outstanding(requested.contains(*n), hits.contains(*n)))
                    .cloned()
                    .collect::<Names>();
                if selected.is_empty() {
                    return Ok(Names::new());
                }
                let pairs = members.iter().map(|n| (n, &keys[n])).collect::<Vec<_>>();
                row["fingerprint"] = inputs::shard_fingerprint(json!([self.mathlib, pairs]))?;
                row["members"] = json!(members);
                self.install(&file, &row, &selected, Names::new())
            })();
            hits.extend(admit(false, read, asset)?);
        }
        Ok(hits)
    }

    pub(in crate::report_cache) fn official(
        &mut self,
        reader: &mut Reader,
        index: &Value,
        wanted: &Names,
    ) -> Result<Names> {
        let mut restored = Names::new();
        admit(
            true,
            self.published(reader, index, wanted, &mut restored),
            "published reports",
        )?;
        Ok(restored)
    }

    // Update the caller's set as each verified archive commits. An optional
    // historical lookup may fail after earlier members have been installed.
    pub(super) fn published(
        &mut self,
        reader: &mut Reader,
        index: &Value,
        wanted: &Names,
        restored: &mut Names,
    ) -> Result<()> {
        if index["schema"] != "lean-module-shards-v1"
            || !(index["kind"].is_null() || index["kind"] == "report")
        {
            return Err("unexpected report publication schema".into());
        }
        let separate = index["kind"] == "report";
        let prior = index["targets"]
            .as_object()
            .ok_or("missing published targets")?;
        let mut rows = json!({});
        for n in wanted {
            let published = prior
                .get(n)
                .map(|old| json!([old["key"], old["shard"], old.get("report_inputs").is_some()]));
            rows[n] = json!([self.targets[n]["key"], published]);
        }
        let (groups, candidates, reasons): (Vec<(String, Names)>, Names, BTreeMap<String, String>) =
            serde_json::from_value(archives::published_reports(json!([
                separate,
                self.projections,
                rows
            ]))?)?;
        for (module, reason) in reasons {
            observe("report", &module, &reason);
        }
        let sizes = groups
            .iter()
            .map(|(group, _)| index["shards"][group]["bytes"].as_u64().unwrap_or(u64::MAX))
            .collect::<Vec<_>>();
        let ahead = final_report::prefetch(&sizes);
        let mut pending = Vec::new();
        let mut lake_reader = None;
        for (position, (group, names)) in groups.iter().enumerate() {
            let row = &index["shards"][group];
            let fetch = Transfer::fetch("report", group, names.iter(), || {
                if row["artifact_kind"] != index["kind"]
                    || !names.is_subset(&Names::deserialize(&row["members"])?)
                {
                    return Err("shard content differs from publication index".into());
                }
                let parent = self.parent()?;
                let address = Address::deserialize(row)?;
                let size = address.bytes;
                if separate {
                    let (file, cached) = self.archives.get(reader, &parent, address)?;
                    Ok((Published::Separate(file), cached, size))
                } else {
                    let file = tempfile::tempfile_in(parent)?;
                    let hit = address.fetch(reader, true, &file)?;
                    Ok((Published::Combined(file), Some(hit), size))
                }
            });
            let result = match fetch {
                Ok(piece) => {
                    pending.push((piece, row, names));
                    if ahead && position + 1 < groups.len() {
                        continue;
                    }
                    Ok(())
                }
                Err(error) if final_report::interrupted(error.as_ref()) => return Err(error),
                Err(error) => Err(error),
            };
            // Both publication formats download the same bounded prefix.
            // A failed download is observed before installing its predecessors.
            for ((file, transfer), row, names) in pending.drain(..) {
                let staged = names.intersection(&candidates).cloned().collect::<Names>();
                let added = transfer.install(|| match file {
                    Published::Separate(file) => self.install(&file, row, names, staged),
                    Published::Combined(file) => {
                        let mut modules = BTreeMap::new();
                        for n in names {
                            let key = self.targets[n]["key"]
                                .as_str()
                                .ok_or("missing report key")?;
                            let binding = &self.modules[n];
                            let path = binding[0].as_str().ok_or("missing report source")?;
                            modules.insert(
                                n.clone(),
                                (key.to_owned(), path.to_owned(), binding[2].clone()),
                            );
                        }
                        final_report::restore_combined(
                            self.root,
                            file,
                            row,
                            modules,
                            &mut lake_reader,
                        )
                    }
                })?;
                for name in names {
                    let status = if candidates.contains(name) {
                        "candidate-staged"
                    } else if added.contains(name) {
                        "installed"
                    } else {
                        "conflict"
                    };
                    observe("report", name, status);
                }
                restored.extend(added.difference(&candidates).cloned());
            }
            result?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io;

    #[test]
    fn mandatory_and_cancelled_reads_cannot_be_reported_as_misses() {
        assert_eq!(
            admit(false, Err::<usize, _>("missing".into()), "cache").unwrap(),
            0
        );
        assert_eq!(
            admit(true, Err::<usize, _>("required".into()), "cache")
                .unwrap_err()
                .to_string(),
            "required"
        );
        assert!(admit(false, Err::<usize, _>(Cancelled.into()), "cache")
            .unwrap_err()
            .is::<Cancelled>());
        assert!(admit(
            false,
            Err::<usize, _>(io::Error::from(io::ErrorKind::Interrupted).into()),
            "cache"
        )
        .is_err());
    }

    #[test]
    fn early_layout_binds_all_members_but_selects_only_current_requests() -> Result<()> {
        let mathlib = "b".repeat(40);
        let source = "c".repeat(40);
        let a = "0".repeat(64);
        let b = "1".repeat(64);
        let digest = inputs::shard_fingerprint(json!([mathlib, [["A", a], ["B", b]]]))?;
        let group = json!({"members":{"A":a,"B":b},"fingerprint":digest,"asset":format!("early-report-{}.tar.gz",digest.as_str().unwrap())});
        let mut layout = json!({"schema":"report-progress-v1","source":source,"mathlib":mathlib,"groups":{"G":group}});
        let targets = json!({"A":{"key":a},"B":{"key":"2".repeat(64)}});
        let names = Names::from(["A".into(), "B".into()]);
        let (rows, selected) = matching(&layout, &source, &mathlib, &names, &targets)?;
        assert_eq!(rows["G"]["members"], json!(["A", "B"]));
        assert_eq!(selected["G"], Names::from(["A".into()]));
        assert!(matching(&layout, &"d".repeat(40), &mathlib, &names, &targets).is_err());
        layout["groups"]["Again"] = group;
        assert!(matching(&layout, &source, &mathlib, &names, &targets).is_err());
        Ok(())
    }

    #[test]
    fn both_index_formats_fetch_the_bounded_prefix_before_validating_the_first_archive(
    ) -> Result<()> {
        use crate::report_cache::transport::Http;
        use sha2::{Digest, Sha256};
        use std::sync::{Arc, Mutex};
        use ureq::{
            http::{Request, Response},
            middleware::MiddlewareNext,
            Agent, Body, SendBody,
        };

        for separate in [false, true] {
            for bounded in [false, true] {
                let temp = tempfile::tempdir()?;
                let root = temp.path();
                let build = root.join(".lake/build");
                let suffix = if separate { "-report" } else { "" };
                let tag = format!("lean-modules-{}{suffix}", "a".repeat(40));
                let body = b"bad archive";
                let sha = format!("{:x}", Sha256::digest(body));
                let mut release =
                    json!({"id":1,"tag_name":tag,"draft":false,"prerelease":false,"assets":[]});
                let mut index = json!({"schema":"lean-module-shards-v1","targets":{},"shards":{}});
                if separate {
                    index["kind"] = json!("report");
                }
                let modules = json!({"A":["A.lean",".",null],"B":["B.lean",".",null]});
                let targets = json!({"A":{"key":"a"},"B":{"key":"b"}});
                for (id, module, group) in [(1, "A", "Z"), (2, "B", "A")] {
                    let asset = format!("{group}.tar.gz");
                    let size = if bounded || id == 1 {
                        body.len()
                    } else {
                        1 << 30
                    };
                    release["assets"].as_array_mut().unwrap().push(json!({
                        "name":asset,"id":id,"size":size,"digest":format!("sha256:{sha}"),"state":"uploaded"
                    }));
                    index["targets"][module] = json!({"key":targets[module]["key"],"shard":group,"report_inputs":[module]});
                    let shard = &mut index["shards"][group];
                    *shard = json!({"members":[module],"key":group,"asset":asset,"version":tag,"sha256":sha,"bytes":size});
                    if separate {
                        shard["artifact_kind"] = json!("report");
                        shard["fingerprint"] = json!("f".repeat(64));
                    }
                }
                let paths = Arc::new(Mutex::new(Vec::new()));
                let requests = Arc::clone(&paths);
                let agent = Agent::config_builder()
                    .middleware(move |request: Request<SendBody>, _: MiddlewareNext<'_>| {
                        let path = request.uri().path();
                        let data = if path.contains("/releases/tags/") {
                            serde_json::to_vec(&release).unwrap()
                        } else {
                            requests
                                .lock()
                                .unwrap()
                                .push(path.rsplit('/').next().unwrap().to_owned());
                            body.to_vec()
                        };
                        Ok(Response::builder()
                            .status(200)
                            .header("Content-Length", data.len())
                            .body(Body::builder().data(data))
                            .unwrap())
                    })
                    .build()
                    .new_agent();
                let mut reader = Reader::test_worker(Http::test_reader(agent));
                let mut recovery = Recovery::new(root, &modules, &targets, "", "", &build)?;
                let mut restored = Names::new();
                let wanted = Names::from(["A".into(), "B".into()]);
                let error = recovery
                    .published(&mut reader, &index, &wanted, &mut restored)
                    .unwrap_err();
                assert!(restored.is_empty());
                let expected = if bounded {
                    vec!["Z.tar.gz", "A.tar.gz"]
                } else {
                    vec!["Z.tar.gz"]
                };
                assert_eq!(*paths.lock().unwrap(), expected, "{error}");
            }
        }
        Ok(())
    }

    #[test]
    fn exact_addresses_require_every_bound_field_and_eviction_releases_the_file() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let row = json!({"version":"tag","asset":"name","key":"key","sha256":"hash","bytes":17});
        let address = Address::deserialize(&row)?;
        for field in ["version", "asset", "key", "sha256", "bytes"] {
            let mut bad = row.clone();
            bad[field] = if field == "bytes" {
                json!(18)
            } else {
                json!("other")
            };
            assert!(address != Address::deserialize(&bad)?);
        }
        let mut cache = Archives::default();
        let file = NamedTempFile::new_in(dir.path())?;
        let path = file.path().to_owned();
        cache
            .files
            .push_back((address, Rc::new(file.into_temp_path())));
        cache.bytes = 17;
        cache.evict(17);
        assert!(path.is_file());
        cache.evict(16);
        assert!(!path.exists());
        assert_eq!(cache.bytes, 0);
        Ok(())
    }
}
