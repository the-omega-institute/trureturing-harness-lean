//! Restore base Release shards for the final Report worker.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Report workers address overflow Releases by lane and matrix width.
// Empty assignments are valid, but an empty or oversized matrix is not.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (lane < count && count <= 256),
))]
pub(crate) fn report_lane(lane: usize, count: usize) -> bool {
    lane < count && count <= 256
}

// A specified Report version always wins. A combined compiler is its
// own history, even if it also carries a previous publication pointer.
enum Origin<T> {
    Separate,
    Current(T),
    Previous(String),
    Empty,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route is Separate) == pinned,
    (route is Current) == (!pinned && untyped.is_some()),
    (route is Previous) == (!pinned && untyped.is_none() && previous.is_some()),
    (route is Empty) == (!pinned && untyped.is_none() && previous.is_none()),
    match route {
        Origin::Current(index) => untyped == Some(index),
        Origin::Previous(version) => previous == Some(version),
        _ => true,
    },
))]
fn origin<T>(pinned: bool, untyped: Option<T>, previous: Option<String>) -> Origin<T> {
    if pinned {
        Origin::Separate
    } else if let Some(index) = untyped {
        Origin::Current(index)
    } else if let Some(version) = previous {
        Origin::Previous(version)
    } else {
        Origin::Empty
    }
}

// The installer returns only committed names. A later shard may fail,
// including after a successful prefix was drained from the prefetch queue.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires vstd::laws_cmp::obeys_cmp::<String>(),
    ensures match added {
        Ok(names) => result.is_ok() && restored@ == old(restored)@.union(names@.to_set()),
        Err(reason) => result == Err::<(), E>(reason) && restored@ == old(restored)@,
    },
))]
fn acknowledge<E>(
    restored: &mut std::collections::BTreeSet<String>,
    added: Result<Vec<String>, E>,
) -> Result<(), E> {
    let mut pending = match added {
        Ok(names) => names,
        Err(reason) => return Err(reason),
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            vstd::laws_cmp::obeys_cmp::<String>(),
            restored@.union(pending@.to_set()) == old(restored)@.union((added->Ok_0)@.to_set()),
        decreases pending.len(),
    ))]
    while !pending.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(pending@ =~= pending@.drop_last().push(pending@.last()));
            assert(pending@.to_set() =~= pending@.drop_last().to_set().insert(pending@.last()));
        }
        restored.insert(pending.pop().unwrap());
    }
    Ok(())
}

// Only an exact final-lane selection may enter the Release reader. In
// particular, even a single different module key invalidates that request.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed =>
    requires forall|i: usize| i < count ==> #[trigger] matches.requires((i,)),
    ensures allowed ==> final_lane && separate && count > 0 &&
        forall|i: usize| i < count ==> #[trigger] matches.ensures((i,), true),
        !allowed && final_lane && separate && count > 0 ==>
            exists|i: usize| i < count && #[trigger] matches.ensures((i,), false),
))]
fn admitted(
    final_lane: bool,
    separate: bool,
    count: usize,
    matches: impl Fn(usize) -> bool,
) -> bool {
    final_lane && separate && count > 0 && all_match(count, matches)
}

// Exact coverage also matters for a lane with nothing left to restore.
// The reader supplies one observation for each distinct Report name.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed =>
    requires forall|i: usize| i < count ==> #[trigger] matches.requires((i,)),
    ensures allowed ==> expected == count &&
        forall|i: usize| i < count ==> #[trigger] matches.ensures((i,), true),
        !allowed && expected == count ==>
            exists|i: usize| i < count && #[trigger] matches.ensures((i,), false),
))]
pub(crate) fn agree(expected: usize, count: usize, matches: impl Fn(usize) -> bool) -> bool {
    expected == count && all_match(count, matches)
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed =>
    requires forall|i: usize| i < count ==> #[trigger] matches.requires((i,)),
    ensures allowed ==> forall|i: usize| i < count ==> #[trigger] matches.ensures((i,), true),
        !allowed ==> exists|i: usize| i < count && #[trigger] matches.ensures((i,), false),
))]
pub(crate) fn all_match(count: usize, matches: impl Fn(usize) -> bool) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= count,
            forall|j: usize| j < count ==> #[trigger] matches.requires((j,)),
            forall|j: usize| j < i ==> #[trigger] matches.ensures((j,), true),
        decreases count - i,
    ))]
    while i < count {
        if !matches(i) {
            return false;
        }
        i += 1;
    }
    true
}

// Validate the fetched prefix in order. Its first error wins over a
// subsequent transfer error, except that cancellation must reach the worker.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match transfer {
        Err(error) if cancelled => result == Err::<(), E>(error),
        _ => match prefix {
            Err(error) => result == Err::<(), E>(error),
            Ok(()) => result == transfer,
        },
    },
))]
fn finish_prefix<E>(
    prefix: Result<(), E>,
    transfer: Result<(), E>,
    cancelled: bool,
) -> Result<(), E> {
    if cancelled && transfer.is_err() {
        return transfer;
    }
    prefix?;
    transfer
}

// The 1 GiB budget limits prefetch only. Single or oversized groups are
// still read in full, in the same order, with no following group in flight.
#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) open spec fn total(sizes: Seq<u64>, n: nat) -> nat
        decreases n
    {
        if n == 0 {0} else { total(sizes, (n-1) as nat) + sizes[n-1] as nat }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (sizes.len() > 1 && total(sizes@,sizes.len() as nat) <= 1073741824),
))]
pub(crate) fn prefetch(sizes: &[u64]) -> bool {
    let mut remaining = 1073741824u64;
    let mut fits = true;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= sizes.len(),
            fits ==> remaining + total(sizes@,i as nat) == 1073741824,
            !fits ==> total(sizes@,i as nat) > 1073741824,
        decreases sizes.len()-i,
    ))]
    while i < sizes.len() {
        if sizes[i] > remaining {
            fits = false;
        } else {
            remaining -= sizes[i];
        }
        i += 1;
    }
    fits && i > 1
}

// The lane consumes confirmed pending groups in assignment order. For
// individual inputs, select the complement of the confirmed installations.
// With sorted names the first index is the first missing prerequisite.
#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) open spec fn selected<K>(names: Seq<K>, known: Set<K>, include: bool, n: nat) -> Seq<usize>
        recommends n <= names.len()
        decreases n
    {
        if n == 0 { Seq::empty() }
        else {
            let prior = selected(names, known, include, (n - 1) as nat);
            if known.contains(names[n - 1]) == include { prior.push((n - 1) as usize) } else { prior }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(indices =>
    requires vstd::laws_cmp::obeys_cmp::<K>(),
    ensures
        indices@ == selected(names@, known@, include, names.len() as nat),
        forall|i: int| 0 <= i < indices.len() ==> (#[trigger] indices@[i]) < names.len()
            && known@.contains(names@[indices@[i] as int]) == include,
        forall|j: int| 0 <= j < names.len() && known@.contains(#[trigger] names@[j]) == include ==>
            indices.len() > 0 && indices@[0] <= j,
))]
pub(crate) fn positions<K: Ord>(
    names: &[K],
    known: &std::collections::BTreeSet<K>,
    include: bool,
) -> Vec<usize> {
    let mut indices: Vec<usize> = Vec::new();
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            vstd::laws_cmp::obeys_cmp::<K>(), i <= names.len(),
            indices@ == selected(names@, known@, include, i as nat),
            forall|j: int| 0 <= j < indices.len() ==> (#[trigger] indices@[j]) < i
                && known@.contains(names@[indices@[j] as int]) == include,
            forall|j: int| 0 <= j < i && known@.contains(#[trigger] names@[j]) == include ==>
                indices.len() > 0 && indices@[0] <= j,
        decreases names.len() - i,
    ))]
    while i < names.len() {
        if known.contains(&names[i]) == include {
            indices.push(i);
        }
        i += 1;
    }
    indices
}

enum Failure<E> {
    Member(usize, E),
    Lake(E),
    Install(E),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn checked<T, E, F: Fn(usize) -> Result<T,E>>(read: F, rows: Seq<T>) -> bool {
        forall|i: usize| i < rows.len() ==> #[trigger] read.ensures((i,), Ok(rows[i as int]))
    }
}

// File reads and the Lake exchange are observations. Stop on the first bad
// member. The installer receives only a complete batch accepted by Lake.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        forall|i: usize| i < count ==> #[trigger] read.requires((i,)),
        forall|rows: Vec<T>| rows.len() == count && checked(read, rows@)
            ==> #[trigger] lake.requires((rows,)),
        forall|ok: B| #[trigger] install.requires((ok,)),
    ensures match result {
        Err(Failure::Member(i, e)) => i < count && read.ensures((i,), Err(e))
            && exists|prior: Vec<T>| prior.len() == i && #[trigger] checked(read, prior@),
        _ => exists|rows: Vec<T>| rows.len() == count && #[trigger] checked(read, rows@)
            && match result {
                Err(Failure::Lake(e)) => lake.ensures((rows,), Err(e)),
                _ => exists|ok: B| #[trigger] lake.ensures((rows,), Ok(ok))
                    && match result {
                        Ok(names) => install.ensures((ok,), Ok(names)),
                        Err(Failure::Install(e)) => install.ensures((ok,), Err(e)),
                        _ => false,
                    },
            },
    },
))]
fn restore<T, B, R, E, F, L, I>(count: usize, read: F, lake: L, install: I) -> Result<R, Failure<E>>
where
    F: Fn(usize) -> Result<T, E>,
    L: FnOnce(Vec<T>) -> Result<B, E>,
    I: FnOnce(B) -> Result<R, E>,
{
    let mut rows = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rows.len() <= count,
            checked(read, rows@),
            forall|i: usize| i < count ==> #[trigger] read.requires((i,)),
        decreases count - rows.len(),
    ))]
    while rows.len() < count {
        let i = rows.len();
        match read(i) {
            Ok(row) => rows.push(row),
            Err(e) => return Err(Failure::Member(i, e)),
        }
    }
    let accepted = match lake(rows) {
        Ok(value) => value,
        Err(e) => return Err(Failure::Lake(e)),
    };
    match install(accepted) {
        Ok(names) => Ok(names),
        Err(e) => Err(Failure::Install(e)),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    interrupted, prerequisite_error, publish, restore_combined, restore_download, run,
};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{origin, restore, Failure, Origin};
    use crate::publication_policy::{addressed_tag, matches_plan};
    use crate::report_cache::base::{outstanding, Checkpoints, Publications, Reader};
    use crate::report_cache::catalog_checkout::{self, Projection, Sources};
    use crate::report_cache::lane_restore::{Facets, Imports};
    use crate::report_cache::{final_group, final_outputs, final_repair};
    use crate::report_pair::runtime::{CompilerIndex, Groups, Target};
    use crate::{inputs, report_shard, report_source, report_trace};
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::{
        collections::{BTreeMap, BTreeSet, VecDeque},
        env, fs,
        io::{self, BufRead, Seek, Write},
        os::unix::fs::PermissionsExt,
        path::{Path, PathBuf},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Names = BTreeSet<String>;

    // The owner passes the full *base* group, but only supplies checkout
    // bindings (current key, source, utility claim) for the selected names.
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        archive: PathBuf,
        descriptor: Descriptor,
        mathlib: String,
        keys: BTreeMap<String, String>,
        modules: Modules,
    }

    #[derive(Deserialize)]
    struct Descriptor {
        artifact_kind: String,
        members: Vec<String>,
        fingerprint: String,
        bytes: u64,
        sha256: String,
    }

    impl Descriptor {
        fn validate(
            &self,
            final_lane: bool,
            mathlib: &str,
            keys: &BTreeMap<String, String>,
            modules: &Modules,
        ) -> Result<()> {
            let row = self;
            let wanted: Vec<_> = modules.keys().collect();
            if !super::admitted(
                final_lane,
                row.artifact_kind == "report" && row.members.len() == keys.len(),
                wanted.len(),
                |i| keys.get(wanted[i]) == Some(&modules[wanted[i]].0),
            ) {
                return Err(
                    "base Report restoration requires finalize-lane and matching Report keys"
                        .into(),
                );
            }
            let pairs: Vec<_> = row
                .members
                .iter()
                .map(|name| (name, keys.get(name)))
                .collect();
            if inputs::shard_fingerprint(json!([mathlib, pairs]))? != row.fingerprint {
                return Err("base Report fingerprint differs from index".into());
            }
            Ok(())
        }
    }

    // The compiler inventory includes siblings and compiler outputs. Only a
    // selected member must declare a Report, and only its triplet is staged.
    fn combined_paths(name: &str, row: &Value, selected: bool) -> Result<Names> {
        use crate::compiler_paths::{archive_owner, runtime::declared_paths};
        if !inputs::report_name(name) || (selected && row["report"] != true) {
            return Err("invalid combined module".into());
        }
        let allowed = declared_paths(name, row, true, !selected)?;
        let mut files = Names::new();
        for path in row["paths"]
            .as_array()
            .ok_or("missing combined file inventory")?
        {
            let path = path.as_str().ok_or("invalid combined path")?;
            if !archive_owner(allowed.contains(path), files.insert(path.to_owned())) {
                return Err("unsafe or repeated combined file".into());
            }
        }
        if files.is_empty() {
            return Err("empty combined file inventory".into());
        }
        Ok(files)
    }

    fn combined_manifest(descriptor: &Value) -> report_shard::Combined<'_> {
        report_shard::Combined {
            descriptor,
            provenance: crate::compiler_paths::runtime::provenance,
            paths: combined_paths,
        }
    }

    struct Selection<'a> {
        indexed: Names,
        modules: Modules,
        combined: Option<&'a Value>,
    }

    impl Selection<'_> {
        fn install<R: io::Read>(
            self,
            root: &Path,
            reader: &mut Option<report_trace::Reader>,
            open: impl FnOnce() -> Result<R>,
        ) -> Result<Value> {
            // Keep the mask through staging cleanup and child reaping.
            // Lake may already have replied when a later link is interrupted.
            let mask = report_shard::InstallMask::block()?;
            let result = self.install_masked(root, reader, open, &mask);
            if let Err(error) = mask.check() {
                if let Some(mut stream) = reader.take() {
                    stream.stop();
                }
                return Err(error.into());
            }
            result
        }

        fn install_masked<R: io::Read>(
            self,
            root: &Path,
            reader: &mut Option<report_trace::Reader>,
            open: impl FnOnce() -> Result<R>,
            mask: &report_shard::InstallMask,
        ) -> Result<Value> {
            let Self {
                indexed,
                modules,
                combined,
            } = self;
            let lake = root.join(".lake");
            let live = lake.join("build");
            if lake.is_symlink() || live.is_symlink() {
                return Err("unsafe restore destination".into());
            }
            fs::create_dir_all(&lake)?;
            let temp = tempfile::Builder::new()
                .permissions(fs::Permissions::from_mode(0o700))
                .tempdir_in(&lake)?;
            let stage = temp.path().join("verified");
            let (mut groups, _, order) = report_shard::extract(
                indexed,
                modules.keys().cloned().collect(),
                &stage,
                Names::new(),
                true,
                combined.map(combined_manifest),
                open,
            )?;
            let directory = stage.join("lean-inspector/modules");
            let inspect = |i: usize| -> Result<_> {
                mask.check()?;
                let name = &order[i];
                let (_, source, utility) = &modules[name];
                let bytes = fs::read(directory.join(format!("{name}.zip.trace")))?;
                let (trace, hash) = report_trace::staged_trace(&directory, name, &bytes, false)
                    .map_err(|_| "invalid Lake report trace or hash")?;
                let archive = directory.join(format!("{name}.zip"));
                report_source::verify_final(root, &archive, name, source, utility)?;
                // Do not retain every member's input tree and diagnostics while
                // waiting for the batch. Only these fields identify a local trace.
                let identity = report_trace::identity(&trace);
                Ok((
                    name.clone(),
                    hash.ok_or("missing staged report hash")?,
                    identity,
                ))
            };
            let check = |rows: Vec<(String, String, [Value; 3])>| {
                let mut local = Vec::new();
                let mut invalid = Names::new();
                let mut hashes = Vec::with_capacity(rows.len());
                // A local link must never be read as a trace. The installer
                // checks all parents and leaves before linking any member.
                let dir = live.join("lean-inspector/modules");
                let safe = !live.is_symlink()
                    && !live.join("lean-inspector").is_symlink()
                    && !dir.is_symlink();
                for (name, hash, trace) in rows {
                    let path = dir.join(format!("{name}.zip.trace"));
                    if safe && fs::symlink_metadata(&path).is_ok_and(|m| m.is_file()) {
                        local.push(name.clone());
                        if !fs::read(path)
                            .is_ok_and(|bytes| report_trace::matches_trace(&bytes, &trace))
                        {
                            invalid.insert(name.clone());
                        }
                    }
                    hashes.push((name, hash));
                }
                report_trace::read_ordered(
                    reader,
                    root.to_owned(),
                    &stage,
                    &live,
                    &hashes,
                    local,
                    invalid,
                    Some(mask),
                )
            };
            let install = |bad: Names| {
                let selected = order
                    .iter()
                    .map(|name| groups.remove_entry(name))
                    .collect::<Option<Vec<_>>>()
                    .ok_or("incomplete Report inventory")?;
                report_shard::install_groups(
                    &live,
                    &stage,
                    selected,
                    &bad,
                    report_shard::Install::Final(mask),
                )
            };
            let installed = restore(order.len(), inspect, check, install).map_err(|e| match e {
                Failure::Member(i, e) => format!("{e}: {}", order[i]),
                Failure::Lake(e) => format!("Lake report verification failed: {e}"),
                Failure::Install(e) => format!("Report installation failed: {e}"),
            })?;
            temp.close()?;
            Ok(installed)
        }
    }

    type Modules = BTreeMap<String, (String, String, Value)>;

    #[derive(Deserialize)]
    struct Plan {
        source: String,
        mathlib: String,
        compiler_version: String,
        #[serde(deserialize_with = "base_version")]
        base_version: Option<String>,
    }

    // The planner writes an explicit null for a missing base. A missing
    // field is a truncated plan, not permission to discard its base.
    fn base_version<'de, D: serde::Deserializer<'de>>(
        d: D,
    ) -> std::result::Result<Option<String>, D::Error> {
        Ok(Option::<String>::deserialize(d)?.filter(|s| !s.is_empty()))
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Start {
        plan: Value,
        lane: usize,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Selected {
        shard: String,
    }

    type Queue = VecDeque<(String, Modules, Value)>;

    fn publication(root: &Path, start: &Start) -> Result<()> {
        let plan = &start.plan;
        let lanes = plan["lanes"].as_array().ok_or("missing Report lanes")?;
        crate::archives::publication(json!([
            root,
            plan["source"],
            plan["mathlib"],
            plan["mathlib_version"],
            [start.lane, lanes.len()]
        ]))?;
        Ok(())
    }

    fn checkout(root: &Path, start: &Start) -> Result<(Sources, Projection)> {
        publication(root, start)?;
        // Only the protected worker can prepare the assigned inputs. Its
        // first complete checkout follows any changes made by Lake.
        if crate::report_cache::lane_restore::prepare(root, &start.plan, start.lane)? {
            publication(root, start)?;
        }
        catalog_checkout::full(root)
    }

    // The checkout includes ordinary compiler support. Only the Report
    // projection participates in the equality test, across *all* lanes.
    fn checked_modules(
        start: &Start,
        (sources, projection): &(Sources, Projection),
    ) -> Result<Modules> {
        let planned = start.plan["targets"]
            .as_object()
            .ok_or("missing Report targets")?;
        let Projection {
            targets,
            reported,
            utilities,
            ..
        } = projection;
        let rows: Vec<_> = targets
            .iter()
            .filter(|(_, row)| row.get("report_inputs").is_some())
            .collect();
        if !super::agree(planned.len(), rows.len(), |i| {
            let (name, fields) = rows[i];
            let Some(plan) = planned.get(name).and_then(Value::as_object) else {
                return false;
            };
            plan.contains_key("shard")
                && !fields.contains_key("shard")
                && plan.len() - 1 == fields.len()
                && fields
                    .iter()
                    .all(|(key, value)| plan.get(key) == Some(value))
        }) {
            return Err("worker compiler inputs differ from its plan".into());
        }
        // Retain source and utility material only for this lane. Ownership
        // is independently checked against the published compiler below.
        let lane: BTreeSet<&str> = start.plan["lanes"][start.lane]
            .as_array()
            .ok_or("missing Report assignment")?
            .iter()
            .filter_map(Value::as_str)
            .collect();
        let mut bindings = Modules::new();
        for (name, row) in rows {
            let key = row
                .get("key")
                .and_then(Value::as_str)
                .ok_or("missing Report key")?;
            let source = &sources.get(name).ok_or("missing Report module")?.source;
            let path = reported.get(name).ok_or("unregistered Report module")?;
            let group = planned[name]["shard"]
                .as_str()
                .ok_or("missing Report owner")?;
            if !lane.contains(group) {
                continue;
            }
            let utility = utilities.get(path).cloned().unwrap_or(Value::Null);
            bindings.insert(name.clone(), (key.to_owned(), source.clone(), utility));
        }
        Ok(bindings)
    }

    // The worker submits the already checked plan itself, never a mutable
    // path. Validate its complete layout against the current compiler, then
    // retain only the bindings needed for this lane.
    struct Work {
        version: String,
        shards: BTreeMap<String, Value>,
        inherited: BTreeMap<String, Value>,
        scheduled: Names,
        assigned: Vec<(String, Modules)>,
    }

    impl Work {
        fn bind(
            mut start: Start,
            plan: &Plan,
            current: &CompilerIndex,
            mut bindings: Modules,
        ) -> Result<Self> {
            let value = &mut start.plan;
            let version: String = serde_json::from_value(value["version"].take())?;
            let lanes: Vec<Vec<String>> = serde_json::from_value(value["lanes"].take())?;
            let lane = lanes.get(start.lane).ok_or("invalid final Report lane")?;
            let mut owners = Groups::new();
            let mut targets = BTreeMap::new();
            for (name, row) in value["targets"]
                .as_object_mut()
                .ok_or("missing Report targets")?
            {
                let group = row["shard"].as_str().ok_or("missing Report target owner")?;
                if !inputs::report_name(name) || !inputs::report_name(group) {
                    return Err("invalid Report target".into());
                }
                owners
                    .entry(group.to_owned())
                    .or_default()
                    .push(name.clone());
                targets.insert(name.clone(), serde_json::from_value::<Target>(row.take())?);
            }
            let groups = current.groups(
                "report",
                &plan.source,
                &plan.mathlib,
                &targets,
                Some(&owners),
            )?;
            let shards: BTreeMap<String, Value> = serde_json::from_value(value["shards"].take())?;
            if groups.len() != shards.len() {
                return Err("invalid Report plan coverage".into());
            }
            let mut assets = Names::new();
            for (group, names) in &groups {
                let row = shards.get(group).ok_or("missing planned Report group")?;
                let key = current
                    .shard_key(group)
                    .filter(|s| !s.is_empty())
                    .ok_or("missing compiler key")?;
                let pairs: Vec<_> = names.iter().map(|n| (n, &targets[n].key)).collect();
                let expected = inputs::shard_row(json!([plan.mathlib, key, pairs]))?;
                if !matches_plan(row, &expected, true)
                    || row["asset"] != expected["asset"]
                    || row["artifact_kind"] != "report"
                    || !assets.insert(format!("{key}-report"))
                {
                    return Err(format!("invalid planned Report group: {group}").into());
                }
            }
            let mut assigned = Vec::new();
            let mut scheduled = Names::new();
            for name in lanes.iter().flatten() {
                if !groups.contains_key(name) || !scheduled.insert(name.clone()) {
                    return Err("invalid Report lane assignment".into());
                }
            }
            for name in lane {
                let modules = groups[name]
                    .iter()
                    .map(|n| bindings.remove_entry(n))
                    .collect::<Option<Modules>>()
                    .ok_or("missing Report binding")?;
                assigned.push((name.clone(), modules));
            }
            Ok(Self {
                version,
                shards,
                inherited: serde_json::from_value(value["inherited"].take())?,
                scheduled,
                assigned,
            })
        }

        fn pending(self, remote: &mut impl Checkpoints) -> Result<Queue> {
            let mut missing = Vec::new();
            for (name, group) in &self.shards {
                if self
                    .inherited
                    .get(name)
                    .is_some_and(|row| matches_plan(row, group, true))
                {
                    continue;
                }
                let asset = group["asset"].as_str().ok_or("missing Report asset")?;
                let fingerprint = group["fingerprint"]
                    .as_str()
                    .ok_or("missing Report fingerprint")?;
                missing.push((name.as_str(), asset, fingerprint));
            }
            let pending_groups = outstanding(remote, &self.version, &missing)?;
            // The planner assigns every unconfirmed group. A truncated
            // assignment must not turn a missing sibling into success.
            for &name in &pending_groups {
                if !self.scheduled.contains(name) {
                    return Err(format!("unassigned pending Report group: {name}").into());
                }
            }
            let groups: Vec<_> = self
                .assigned
                .iter()
                .map(|(name, _)| name.as_str())
                .collect();
            let pending = super::positions(&groups, &pending_groups, true);
            let mut assigned = self.assigned;
            let mut shards = self.shards;
            pending
                .into_iter()
                .map(|i| {
                    let (name, modules) = std::mem::take(&mut assigned[i]);
                    let planned = shards.remove(&name).ok_or("missing planned Report group")?;
                    Ok((name, modules, planned))
                })
                .collect()
        }
    }

    #[derive(Deserialize)]
    struct Shard {
        version: String,
        key: String,
        asset: String,
        members: Vec<String>,
        bytes: u64,
        sha256: String,
    }

    impl Shard {
        fn download(
            &self,
            lake: &Path,
            remote: &mut impl Publications,
            combined: bool,
        ) -> Result<fs::File> {
            let file = tempfile::tempfile_in(lake)?;
            remote.shard(
                combined,
                &self.version,
                &self.asset,
                &self.key,
                &self.sha256,
                self.bytes,
                &file,
            )?;
            Ok(file)
        }
    }

    // The worker has already bound current members to the plan or matched
    // their keys against a promoted index. Validate the full physical
    // inventory, even when this lane needs only a subset of the reports.
    pub(crate) fn restore_download(
        root: &Path,
        remote: &mut impl Publications,
        raw: &Value,
        modules: Modules,
        combined: bool,
        reader: &mut Option<report_trace::Reader>,
    ) -> Result<Names> {
        restore_with(root, raw, modules, combined, reader, |row, lake| {
            row.download(lake, remote, combined)
        })
    }

    // Hosted restore may already have fetched a bounded prefix of combined
    // archives. Keep their private handles and the same verification path.
    pub(crate) fn restore_combined(
        root: &Path,
        file: fs::File,
        raw: &Value,
        modules: Modules,
        reader: &mut Option<report_trace::Reader>,
    ) -> Result<Names> {
        restore_with(root, raw, modules, true, reader, |_, _| Ok(file))
    }

    fn restore_with(
        root: &Path,
        raw: &Value,
        modules: Modules,
        combined: bool,
        reader: &mut Option<report_trace::Reader>,
        fetch: impl FnOnce(&Shard, &Path) -> Result<fs::File>,
    ) -> Result<Names> {
        let mut row = Shard::deserialize(raw)?;
        let fingerprint = match (combined, raw.get("artifact_kind")) {
            (false, Some(kind)) if kind == "report" => Some(
                raw["fingerprint"]
                    .as_str()
                    .ok_or("missing Report fingerprint")?,
            ),
            (true, None) => None,
            _ => return Err("shard content differs from publication index".into()),
        };
        let count = row.members.len();
        let indexed: Names = std::mem::take(&mut row.members).into_iter().collect();
        if indexed.len() != count
            || modules.is_empty()
            || !modules.keys().all(|name| indexed.contains(name))
        {
            return Err("invalid indexed Report shard selection".into());
        }
        let selection = Selection {
            indexed,
            modules,
            combined: combined.then_some(raw),
        };
        let lake = root.join(".lake");
        if lake.is_symlink() || lake.join("build").is_symlink() {
            return Err("unsafe restore destination".into());
        }
        fs::create_dir_all(&lake)?;
        let file = fetch(&row, &lake)?;
        let installed = selection.install(root, reader, || {
            downloaded(file, row.bytes, &row.sha256, fingerprint)
        })?;
        Ok(serde_json::from_value(installed)?)
    }

    // Ownership is checked for the whole paired index. Decode and check
    // physical metadata only when that group reaches its download turn.
    struct Group {
        key: String,
        members: Vec<String>,
        row: Value,
    }

    enum Base {
        Separate(Paired),
        Combined(Value),
        Empty,
    }

    struct Paired {
        mathlib: String,
        targets: BTreeMap<String, (String, String)>,
        shards: BTreeMap<String, Group>,
    }

    impl Plan {
        fn current(
            &self,
            remote: &mut impl Publications,
        ) -> Result<(CompilerIndex, Origin<Value>)> {
            if !addressed_tag(
                self.compiler_version.as_bytes(),
                self.source.as_bytes(),
                false,
            ) {
                return Err("invalid pinned compiler version".into());
            }
            let current = remote.index(&self.compiler_version, true)?;
            if current["source"] != self.source
                || current["mathlib"] != self.mathlib
                || current["version"] != self.compiler_version
            {
                return Err("published compiler prerequisite unavailable".into());
            }
            let pinned = self.base_version.is_some();
            let previous = current["combined_report_version"]
                .as_str()
                .filter(|s| !s.is_empty())
                .map(str::to_owned);
            // Retain the raw index only when the current compiler is
            // itself the combined archive. Consume all split indexes.
            let (layout, untyped) = if !pinned && current.get("kind").is_none() {
                (CompilerIndex::deserialize(&current)?, Some(current))
            } else {
                (serde_json::from_value(current)?, None)
            };
            Ok((layout, origin(pinned, untyped, previous)))
        }
    }

    impl Base {
        fn paired(
            plan: Plan,
            (current, history): (&CompilerIndex, Origin<Value>),
            remote: &mut impl Publications,
        ) -> Result<Self> {
            match history {
                Origin::Current(index) => return Ok(Self::Combined(index)),
                Origin::Empty => return Ok(Self::Empty),
                Origin::Previous(version) => {
                    let historical = remote.index(&version, true).and_then(|index| {
                        if index.get("kind").is_some()
                            || index["schema"] != "lean-module-shards-v1"
                            || index["version"] != version
                            || index["mathlib"] != plan.mathlib
                        {
                            return Err("ineligible historical combined module publication".into());
                        }
                        Ok(index)
                    });
                    return match historical {
                        Ok(index) => Ok(Self::Combined(index)),
                        Err(error) if interrupted(error.as_ref()) => Err(error),
                        Err(error) => {
                            eprintln!("Historical reports unavailable: {error}");
                            Ok(Self::Empty)
                        }
                    };
                }
                Origin::Separate => (),
            }
            let version = plan
                .base_version
                .ok_or("missing independent Report version")?;
            // Only an exact same-source base can use the current compiler.
            let current =
                (version == format!("{}-report", plan.compiler_version)).then_some(current);
            let mut report = remote.index(&version, false)?;
            let field = |name: &str| report[name].as_str().ok_or("missing base Report identity");
            let paired = field("compiler_version")?;
            let source = field("source")?.to_owned();
            let mathlib = field("mathlib")?.to_owned();
            if field("kind")? != "report"
                || field("version")? != version
                || !crate::publication_policy::addressed_tag(
                    version.as_bytes(),
                    source.as_bytes(),
                    true,
                )
                || !crate::publication_policy::addressed_tag(
                    paired.as_bytes(),
                    source.as_bytes(),
                    false,
                )
            {
                return Err("invalid base Report identity".into());
            }
            let other;
            let compiler = match current {
                Some(index) if index.version == paired => index,
                Some(_) => return Err("invalid base compiler version".into()),
                None => {
                    other = serde_json::from_value(remote.index(paired, true)?)?;
                    &other
                }
            };
            let mut saved = Groups::new();
            for (name, row) in report["targets"]
                .as_object()
                .ok_or("missing base Report targets")?
            {
                let owner = row["shard"].as_str().ok_or("missing Report owner")?;
                if !inputs::report_name(name) || !inputs::report_name(owner) {
                    return Err("invalid report module".into());
                }
                saved
                    .entry(owner.to_owned())
                    .or_default()
                    .push(name.clone());
            }
            let mut rows: BTreeMap<String, Target> =
                serde_json::from_value(report["targets"].take())?;
            let groups = compiler.groups("report", &source, &mathlib, &rows, Some(&saved))?;
            drop(saved);
            let mut targets = BTreeMap::new();
            let physical = report["shards"]
                .as_object_mut()
                .ok_or("missing Report shards")?;
            if physical.len() != groups.len() {
                return Err("invalid Report shard coverage".into());
            }
            let mut shards = BTreeMap::new();
            for (name, members) in groups {
                let row = physical.remove(&name).ok_or("missing Report shard")?;
                let key = compiler
                    .shard_key(&name)
                    .filter(|s| !s.is_empty())
                    .ok_or("missing compiler shard key")?;
                for member in &members {
                    let input = rows.remove(member).ok_or("unknown base Report member")?;
                    targets.insert(member.clone(), (input.key, name.clone()));
                }
                shards.insert(
                    name,
                    Group {
                        key: format!("{key}-report"),
                        members,
                        row,
                    },
                );
            }
            Ok(Self::Separate(Paired {
                mathlib,
                targets,
                shards,
            }))
        }

        fn restore_selected(
            &self,
            root: &Path,
            final_lane: bool,
            modules: Modules,
            remote: &mut impl Publications,
            reader: &mut Option<report_trace::Reader>,
        ) -> Result<Names> {
            if !final_lane {
                return Err("base Report restoration requires finalize-lane".into());
            }
            let mut restored = Names::new();
            if let Err(error) = self.restore_into(root, modules, remote, reader, &mut restored) {
                if !matches!(self, Self::Combined(_)) || interrupted(error.as_ref()) {
                    return Err(error);
                }
                eprintln!("Historical report shard unavailable: {error}");
            }
            Ok(restored)
        }

        fn restore_into(
            &self,
            root: &Path,
            mut modules: Modules,
            remote: &mut impl Publications,
            reader: &mut Option<report_trace::Reader>,
            restored: &mut Names,
        ) -> Result<()> {
            let combined = matches!(self, Self::Combined(_));
            let mut rows = Vec::with_capacity(modules.len());
            for (name, (key, _, _)) in &modules {
                let previous = match self {
                    Self::Separate(base) => base
                        .targets
                        .get(name)
                        .map(|(old, owner)| (old.clone(), owner.clone(), true)),
                    Self::Combined(index) => {
                        let targets = index["targets"]
                            .as_object()
                            .ok_or("missing combined targets")?;
                        let Some(row) = targets.get(name) else {
                            continue;
                        };
                        // The old worker reads the key only for a report, and
                        // the owner only for an exact match. A missing required
                        // field aborts selection before the first download.
                        if key.is_empty() {
                            continue;
                        }
                        // Membership on a non-iterable target failed the
                        // whole historical lookup, even after a valid row.
                        match row {
                            Value::Object(fields) if !fields.contains_key("report_inputs") => {
                                continue
                            }
                            Value::String(s) if !s.contains("report_inputs") => continue,
                            Value::Array(items) if !items.iter().any(|v| v == "report_inputs") => {
                                continue
                            }
                            Value::Object(_) => (),
                            _ => return Err("invalid combined target".into()),
                        }
                        let old = row.get("key").ok_or("missing combined key")?;
                        let Some(old) = old.as_str() else {
                            continue;
                        };
                        let owner = match row["shard"].as_str() {
                            Some(owner) => owner,
                            None if old != key => continue,
                            None => return Err("missing combined owner".into()),
                        };
                        Some((old.to_owned(), owner.to_owned(), true))
                    }
                    Self::Empty => return Ok(()),
                };
                rows.push((name.clone(), (Some(key.clone()), previous)));
            }
            let selected = crate::archives::final_groups(rows, !combined);
            if selected.is_empty() {
                return Ok(());
            }
            let lake = root.join(".lake");
            // The download directory must itself be safe. Check the live
            // destination only at installation, after the download has succeeded.
            if lake.is_symlink() {
                return Err("unsafe restore destination".into());
            }
            fs::create_dir_all(&lake)?;
            let physical = |name: &str| -> &Value {
                match self {
                    Self::Separate(base) => &base.shards[name].row,
                    Self::Combined(index) => &index["shards"][name],
                    Self::Empty => &Value::Null,
                }
            };
            let sizes: Vec<_> = selected
                .iter()
                .map(|(name, _)| physical(name)["bytes"].as_u64().unwrap_or(u64::MAX))
                .collect();
            let prefetch = super::prefetch(&sizes);
            in_order(
                selected,
                prefetch,
                |(name, members)| {
                    let raw = physical(&name);
                    let mut row = Shard::deserialize(raw)?;
                    let bindings = members
                        .into_iter()
                        .map(|n| modules.remove_entry(&n).ok_or("missing Report binding"))
                        .collect::<std::result::Result<Modules, _>>()?;
                    let fingerprint = match self {
                        Self::Separate(base) => {
                            let group = &base.shards[&name];
                            if row.key != group.key
                                || row.asset != group.key
                                || row.members != group.members
                            {
                                return Err(
                                    "Report shard differs from paired compiler release".into()
                                );
                            }
                            let keys = group
                                .members
                                .iter()
                                .map(|n| (n.clone(), base.targets[n].0.clone()))
                                .collect();
                            let descriptor = Descriptor::deserialize(raw)?;
                            descriptor.validate(true, &base.mathlib, &keys, &bindings)?;
                            Some(descriptor.fingerprint)
                        }
                        Self::Combined(_) if raw.get("artifact_kind").is_none() => None,
                        _ => return Err("shard content differs from publication index".into()),
                    };
                    let indexed: Names = std::mem::take(&mut row.members).into_iter().collect();
                    if !bindings.keys().all(|name| indexed.contains(name)) {
                        return Err("requested module is outside the indexed shard".into());
                    }
                    let selection = Selection {
                        indexed,
                        modules: bindings,
                        combined: combined.then_some(raw),
                    };
                    // Discard a failed transfer before draining the verified
                    // prefix, even if it filled the disk.
                    let file = row.download(&lake, remote, combined)?;
                    let archive = Download::keep(file, row.bytes, prefetch)?;
                    Ok((selection, archive, row.bytes, row.sha256, fingerprint))
                },
                |(selection, archive, size, sha, fingerprint)| {
                    let installed = match archive {
                        Download::Single(file) => selection.install(root, reader, || {
                            downloaded(file, size, &sha, fingerprint.as_deref())
                        }),
                        Download::Pending(data) => selection.install(root, reader, || {
                            report_shard::check_archive(
                                data.as_slice(),
                                io::sink(),
                                size,
                                &sha,
                                fingerprint.as_deref(),
                            )?;
                            Ok(io::Cursor::new(data))
                        }),
                    };
                    super::acknowledge(
                        restored,
                        installed.and_then(|value| Ok(serde_json::from_value(value)?)),
                    )
                },
            )
        }
    }

    pub(crate) fn interrupted(error: &(dyn std::error::Error + 'static)) -> bool {
        error
            .downcast_ref::<io::Error>()
            .is_some_and(|e| e.kind() == io::ErrorKind::Interrupted)
    }

    // Finish bounded transfers before spending the Release deadline on
    // local checks. Keep only compressed bytes, never an open descriptor
    // per pending archive. Single or oversized batches stay file-backed.
    enum Download {
        Single(fs::File),
        Pending(Vec<u8>),
    }

    impl Download {
        fn keep(mut file: fs::File, length: u64, prefetch: bool) -> Result<Self> {
            use std::io::Read;
            private_file(&file, length)?;
            if !prefetch {
                return Ok(Self::Single(file));
            }
            if length == 0 || length > 1 << 30 {
                return Err("invalid Report prefetch size".into());
            }
            let length = usize::try_from(length)?;
            let mut data = Vec::new();
            data.try_reserve_exact(length)?;
            data.resize(length, 0);
            file.rewind()?;
            file.read_exact(&mut data)?;
            Ok(Self::Pending(data))
        }
    }

    fn private_file(file: &fs::File, length: u64) -> Result<()> {
        use std::os::unix::fs::MetadataExt;
        let stat = file.metadata()?;
        if !stat.is_file() || stat.nlink() != 0 {
            return Err("invalid private Report download".into());
        }
        if stat.len() != length {
            return Err("shard length or checksum mismatch".into());
        }
        Ok(())
    }

    // Only the lane's own unlinked download can be decoded in place.
    // A local path still needs a private snapshot to prevent replacement.
    fn downloaded(
        mut file: fs::File,
        length: u64,
        digest: &str,
        fingerprint: Option<&str>,
    ) -> Result<fs::File> {
        private_file(&file, length)?;
        file.rewind()?;
        report_shard::check_archive(&mut file, io::sink(), length, digest, fingerprint)?;
        file.rewind()?;
        Ok(file)
    }

    // Never install beyond the first failed transfer or validation.
    fn in_order<G, T>(
        groups: Vec<G>,
        prefetch: bool,
        mut fetch: impl FnMut(G) -> Result<T>,
        mut install: impl FnMut(T) -> Result<()>,
    ) -> Result<()> {
        let mut pending = Vec::new();
        let mut result = Ok(());
        for group in groups {
            match fetch(group) {
                Ok(piece) if prefetch => pending.push(piece),
                Ok(piece) => install(piece)?,
                Err(error) => {
                    result = Err(error);
                    break;
                }
            }
        }
        let cancelled = result
            .as_ref()
            .is_err_and(|error| interrupted(error.as_ref()));
        let prefix = pending.into_iter().try_for_each(install);
        super::finish_prefix(prefix, result, cancelled)
    }

    // The installer masks signals until local rollback and cleanup finish.
    // Let Git receive signals normally and reap it on parent-only cancellation.
    fn checkout_git(
        root: &Path,
        args: &[&str],
        mask: &report_shard::InstallMask,
    ) -> io::Result<Vec<u8>> {
        use std::io::Read;
        use std::process::{Command, Stdio};
        use std::time::{Duration, Instant};
        mask.check()?;
        let mut stdout = tempfile::tempfile()?;
        let mut cmd = Command::new("git");
        cmd.current_dir(root)
            .args(args)
            .stdin(Stdio::null())
            .stdout(stdout.try_clone()?);
        mask.restore_in_child(&mut cmd);
        let child = crate::child::Managed(cmd.spawn()?);
        let status = child.wait_checked(Instant::now() + Duration::from_secs(360 * 60), || {
            mask.check()
        })?;
        if !status.is_some_and(|s| s.success()) {
            return Err(io::Error::other("cannot inspect report checkout"));
        }
        stdout.rewind()?;
        let mut data = Vec::new();
        stdout.read_to_end(&mut data)?;
        Ok(data)
    }

    pub(crate) fn prerequisite_error(
        error: Box<dyn std::error::Error>,
    ) -> Box<dyn std::error::Error> {
        use crate::compiler_install::runtime::ArtifactError;
        match error.downcast_ref::<ArtifactError>() {
            Some(ArtifactError::UnsafeLink(path)) => {
                format!("unsafe local compiler artifact: {path}").into()
            }
            Some(ArtifactError::Digest) => "shard length or checksum mismatch".into(),
            None => error,
        }
    }

    // The current compiler is paired before the first checkpoint lookup.
    // It stays distinct from the optional older Report or combined base.
    struct Prerequisites {
        index: CompilerIndex,
        sources: Sources,
        projection: Projection,
        identity: Value,
        imports: Imports,
        ambiguous: Names,
        installed: Names,
        verified: Option<BTreeMap<String, Names>>,
    }

    impl Prerequisites {
        fn new(
            index: CompilerIndex,
            (sources, projection): (Sources, Projection),
            identity: Value,
            imports: Imports,
        ) -> Self {
            let mut seen = BTreeSet::new();
            let mut ambiguous = Names::new();
            for member in index.shards.values().flat_map(|s| &s.members) {
                if !seen.insert(member) {
                    ambiguous.insert(member.clone());
                }
            }
            Self {
                index,
                sources,
                projection,
                identity,
                imports,
                ambiguous,
                installed: Names::new(),
                verified: None,
            }
        }

        fn groups(&self, scope: &[String]) -> Vec<(String, Vec<String>)> {
            let rows = super::positions(scope, &self.installed, false)
                .into_iter()
                .map(|i| {
                    let name = &scope[i];
                    let row = &self.projection.targets[name];
                    use crate::report_pair::compiler_key;
                    let local = compiler_key(
                        row.get("compiler_input").map(Value::as_str),
                        row.get("key").and_then(Value::as_str),
                    )
                    .map(str::to_owned);
                    let published = self.index.targets.get(name).and_then(|target| {
                        let key = compiler_key(
                            target.compiler_input.as_ref().map(Option::as_ref),
                            Some(&target.key),
                        )?;
                        Some((key.clone(), target.shard.clone(), true))
                    });
                    (name.clone(), (local, published))
                })
                .collect();
            crate::archives::final_groups(rows, true)
        }

        fn restore(
            &mut self,
            root: &Path,
            names: &[String],
            reports: &Names,
            remote: &mut impl Publications,
            reader: &mut Option<report_trace::Reader>,
        ) -> Result<Option<Facets>> {
            let Some(facets) = Facets::pending(names, reports, &self.projection)? else {
                return Ok(None);
            };
            let scope = self.imports.scope(&facets)?;
            for (owner, members) in self.groups(&scope) {
                // Never prefetch compiler shards or retry a conflict by unlinking.
                // A later group may need other members of this very same shard.
                let installed = self.install(root, None, &owner, members, remote, reader);
                super::acknowledge(&mut self.installed, installed)?;
            }
            if let Some(&i) = super::positions(&scope, &self.installed, false).first() {
                return Err(Missing(scope[i].clone()).into());
            }
            Ok(Some(facets))
        }

        fn install(
            &mut self,
            root: &Path,
            replacement: Option<(&fs::File, &Names)>,
            owner: &str,
            members: Vec<String>,
            remote: &mut impl Publications,
            reader: &mut Option<report_trace::Reader>,
        ) -> Result<Vec<String>> {
            use crate::compiler_install::runtime::{check_space, field, RestoreRequest, Shard};
            let shard = self
                .index
                .shards
                .get(owner)
                .ok_or("missing compiler archive owner")?;
            let row = serde_json::to_value(shard)?;
            let indexed: BTreeSet<_> = shard.members.iter().collect();
            if indexed.len() != shard.members.len()
                || !members
                    .iter()
                    .all(|n| indexed.contains(n) && !self.ambiguous.contains(n))
                || match &self.index.kind {
                    Some(kind) => row["artifact_kind"] != *kind,
                    None => row.get("artifact_kind").is_some_and(|v| !v.is_null()),
                }
            {
                return Err("shard content differs from publication index".into());
            }
            let size = row["bytes"].as_u64().ok_or("missing archive size")?;
            let lake = root.join(".lake");
            if lake.is_symlink() {
                return Err("unsafe restore destination".into());
            }
            fs::create_dir_all(&lake)?;
            check_space(&lake, size)?;
            let file = tempfile::tempfile_in(&lake)?;
            remote.shard(
                true,
                field(&row, "version")?,
                field(&row, "asset")?,
                &shard.key,
                field(&row, "sha256")?,
                size,
                &file,
            )?;
            private_file(&file, size)?;
            let mut modules = serde_json::Map::new();
            for name in &members {
                modules.insert(name.clone(), final_repair::module(&self.sources, name)?);
            }
            let request = RestoreRequest {
                members,
                candidates: false,
                lake_seeds: Names::new(),
            };
            let mask = report_shard::InstallMask::block()?;
            // The same signal mask must cover staging, adoption and cleanup.
            // In particular there must be no named clean tree during transfer.
            let scratch = tempfile::tempdir_in(&lake)?;
            let live = lake.join("build");
            let clean = scratch.path().join("incoming");
            let result = Shard {
                row: &row,
                modules: &Value::Object(modules),
                request: &request,
                dest: if replacement.is_some() { &clean } else { &live },
                scratch: scratch.path(),
            }
            .install(
                file,
                |name| (self.index.targets[name].shard == owner, false),
                || self.projection.recheck(root),
                |files, traces| {
                    report_trace::artifact_readings(
                        reader,
                        root.to_owned(),
                        json!({"files":files,"localTraces":traces,"traces":[]}),
                        Some(&mask),
                    )
                },
                || Self::recheck(root, &mask, &self.identity, &self.projection),
                || mask.check(),
                |member, files| {
                    if let Some(verified) = &mut self.verified {
                        let verified = verified.entry(member.to_owned()).or_default();
                        for path in files.as_array().ok_or("missing verified compiler files")? {
                            verified.insert(
                                path.as_str()
                                    .ok_or("invalid verified compiler file")?
                                    .to_owned(),
                            );
                        }
                    }
                    Ok(())
                },
            );
            let result = result.map_err(prerequisite_error).and_then(|installed| {
                mask.check()?;
                if installed.skipped
                    || installed.restored.len() + installed.conflicts.len() != request.members.len()
                {
                    return Err("incomplete compiler installation result".into());
                }
                if let Some((guard, pending)) = replacement {
                    // An ineligible key remains pending even when every
                    // requested archive entry was valid. Adopt nothing then.
                    if installed.restored == *pending {
                        let verified = self.verified.take().ok_or("missing staged compiler inventory")?;
                        if !verified.keys().eq(pending.iter()) {
                            return Err("incomplete staged compiler inventory".into());
                        }
                        drop(reader.take());
                        Self::recheck(root, &mask, &self.identity, &self.projection)?;
                        mask.check()?;
                        let asset = field(&row, "asset")?;
                        let sha = field(&row, "sha256")?;
                        final_repair::adopt(
                            guard, &live, &clean, &self.sources, &verified,
                            || mask.check(),
                            |name, displaced| {
                                let detail = displaced.first().map(|p| format!(", including {p}")).unwrap_or_default();
                                eprintln!("Installed verified compiler {name} from {asset} ({sha}) after replacing {} local paths{detail}.", displaced.len());
                            },
                        )?;
                    }
                }
                Ok(installed.restored.into_iter().collect())
            });
            let cleanup = scratch.close();
            if let Err(error) = mask.check() {
                if let Some(mut stream) = reader.take() {
                    stream.stop()
                }
                return Err(error.into());
            }
            let restored = result?;
            cleanup?;
            Ok(restored)
        }
    }

    // Only the exact missing-member result can start repair. A transport,
    // cancellation, cleanup or publisher error with similar text cannot.
    #[derive(Debug)]
    struct Missing(String);

    impl std::fmt::Display for Missing {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(f, "{}{}", crate::archives::REPAIR_PREFIX, self.0)
        }
    }
    impl std::error::Error for Missing {}

    struct Repair {
        compiler: Prerequisites,
        required: Names,
        repaired: Names,
    }

    impl Repair {
        fn load(
            start: &Start,
            current: &Prerequisites,
            remote: &mut impl Publications,
            checkout: impl FnOnce() -> Result<(Sources, Projection)>,
        ) -> Result<Option<Self>> {
            let plan = Plan::deserialize(&start.plan)?;
            let index = remote.index(&plan.compiler_version, true)?;
            if index["source"] != plan.source
                || index["version"] != plan.compiler_version
                || index["mathlib"] != plan.mathlib
                || index["schema"] != "lean-module-shards-v1"
                || index.get("kind").is_some_and(|k| k != "compiler")
            {
                return Ok(None);
            }
            let index = serde_json::from_value(index)?;
            let checked = checkout()?;
            let imports = Imports::new(&checked.1)?;
            let wanted = crate::report_cache::lane_restore::members(&start.plan, start.lane)?;
            // Use every assigned report, including hits and the saved prefix.
            let Some(all) = Facets::pending(&wanted, &Names::new(), &current.projection)? else {
                return Ok(None);
            };
            let required = imports.scope(&all)?.into_iter().collect();
            Ok(Some(Self {
                compiler: Prerequisites::new(index, checked, current.identity.clone(), imports),
                required,
                repaired: Names::new(),
            }))
        }

        fn attempt(
            &mut self,
            missing: &str,
            root: &Path,
            acquire: impl FnOnce() -> Result<fs::File>,
            remote: &mut impl Publications,
        ) -> Result<bool> {
            let compiler = &mut self.compiler;
            let Some((owner, names)) =
                final_repair::select(missing, &self.required, &compiler.index)
            else {
                return Ok(false);
            };
            let group = owner.clone();
            final_repair::once(&mut self.repaired, owner, || {
                let guard = acquire()?;
                compiler.repair(root, &guard, &group, names, remote)
            })
        }
    }

    impl Prerequisites {
        // Use the original repair index for both destinations. Re-evaluate
        // every selected key, including keys omitted by the first restore.
        fn restore_subset(
            &mut self,
            root: &Path,
            guard: Option<&fs::File>,
            owner: &str,
            mut pending: Names,
            remote: &mut impl Publications,
            reader: &mut Option<report_trace::Reader>,
        ) -> Result<Names> {
            let members = pending.iter().cloned().collect::<Vec<_>>();
            for (group, selected) in self.groups(&members) {
                if group != owner {
                    return Err("compiler repair owner changed".into());
                }
                let replacement = guard.map(|file| (file, &pending));
                for name in self.install(root, replacement, &group, selected, remote, reader)? {
                    pending.remove(&name);
                }
            }
            Ok(pending)
        }

        fn repair(
            &mut self,
            root: &Path,
            guard: &fs::File,
            owner: &str,
            names: Names,
            remote: &mut impl Publications,
        ) -> Result<()> {
            let mut reader = None;
            self.verified = None;
            let conflicts = self.restore_subset(root, None, owner, names, remote, &mut reader)?;
            if conflicts.is_empty() {
                return Ok(());
            }
            self.verified = Some(BTreeMap::new());
            let remaining =
                self.restore_subset(root, Some(guard), owner, conflicts, remote, &mut reader)?;
            if !remaining.is_empty() {
                let row = serde_json::to_value(&self.index.shards[owner])?;
                let asset = crate::compiler_install::runtime::field(&row, "asset")?;
                let missing = remaining.into_iter().collect::<Vec<_>>().join(", ");
                return Err(format!("incomplete report compiler prerequisites in clean restore of {asset}: {missing}").into());
            }
            Ok(())
        }

        fn recheck(
            root: &Path,
            mask: &report_shard::InstallMask,
            identity: &Value,
            projection: &Projection,
        ) -> Result<()> {
            crate::archives::publication_with(
                json!([root, identity[0], identity[1], identity[2], null]),
                |dir, args| checkout_git(dir, args, mask),
            )?;
            // Lake and Git may have waited after the staged-file checks.
            projection.recheck(root)
        }
    }

    struct Lane<R> {
        remote: R,
        base: Base,
        queue: Queue,
        compiler: Prerequisites,
    }

    impl<R: Publications + Checkpoints> Lane<R> {
        fn open(
            start: Start,
            read: impl FnOnce(&Start) -> Result<(Sources, Projection)>,
            connect: impl FnOnce() -> Result<R>,
        ) -> Result<Self> {
            let plan = Plan::deserialize(&start.plan)?;
            let value = &start.plan;
            if value["kind"] != "report"
                || value["schema"] != "lean-module-shards-v1"
                || value["source_only"] != true
                || !value["version"]
                    .as_str()
                    .is_some_and(|s| addressed_tag(s.as_bytes(), plan.source.as_bytes(), true))
                || !value["lanes"]
                    .as_array()
                    .is_some_and(|lanes| super::report_lane(start.lane, lanes.len()))
            {
                return Err("invalid source-only Report plan or lane".into());
            }
            let checkout = read(&start)?;
            let bindings = checked_modules(&start, &checkout)?;
            let imports = Imports::new(&checkout.1)?;
            let identity = json!([value["source"], value["mathlib"], value["mathlib_version"]]);
            let mut remote = connect()?;
            let current = plan.current(&mut remote)?;
            let work = Work::bind(start, &plan, &current.0, bindings)?;
            let base = Base::paired(plan, (&current.0, current.1), &mut remote)?;
            let queue = work.pending(&mut remote)?;
            Ok(Self {
                remote,
                base,
                queue,
                compiler: Prerequisites::new(current.0, checkout, identity, imports),
            })
        }

        // Preparing a group does not commit it. A worker still needs to
        // pack the entire group even when the facet request is absent.
        fn prepare_group(
            &mut self,
            root: &Path,
            request: Selected,
            reader: &mut Option<report_trace::Reader>,
        ) -> Result<(Names, Option<Facets>)> {
            let (name, modules, _) = self.queue.front().ok_or("no pending Report group")?;
            if name != &request.shard {
                return Err("Report request differs from next pending group".into());
            }
            let result = self.base.restore_selected(
                root,
                true,
                modules.clone(),
                &mut self.remote,
                reader,
            )?;
            let names: Vec<_> = modules.keys().cloned().collect();
            let facets = self
                .compiler
                .restore(root, &names, &result, &mut self.remote, reader)?;
            Ok((result, facets))
        }

        // This protocol acknowledges restoration only. It must never invoke
        // the generator, save a Release or authorize a cache write.
        fn selected(
            &mut self,
            root: &Path,
            request: Selected,
            reader: &mut Option<report_trace::Reader>,
        ) -> Result<Names> {
            let (result, _) = self.prepare_group(root, request, reader)?;
            self.queue.pop_front();
            Ok(result)
        }
    }

    impl<R: Publications + Checkpoints + final_group::Releases> Lane<R> {
        fn publish_groups(
            &mut self,
            root: &Path,
            worker: &final_group::Worker,
            destination: &final_group::Destination,
        ) -> Result<Value> {
            let mut reader = None;
            let mut generated = 0;
            let mut saved = 0;
            let mut outputs = final_outputs::Outputs::default();
            self.compiler.verified = Some(BTreeMap::new());
            while let Some((name, _, _)) = self.queue.front() {
                let name = name.clone();
                let guard = final_outputs::lock(root)?;
                let (restored, facets) = self.prepare_group(
                    root,
                    Selected {
                        shard: name.clone(),
                    },
                    &mut reader,
                )?;
                // Previously installed dependencies can be reused only if
                // their verified files still have their original identities.
                if let Some(request) = &facets {
                    let verified = self
                        .compiler
                        .verified
                        .as_ref()
                        .ok_or("missing compiler inventory")?;
                    for name in self.compiler.imports.scope(request)? {
                        let files = verified
                            .get(&name)
                            .ok_or("missing verified compiler input")?;
                        outputs.capture(&guard, files.iter().cloned())?;
                    }
                }
                outputs.reports(&guard, restored.iter())?;
                let count = facets.as_ref().map_or(0, Facets::count);
                // Keep the same validated assignment across restoration, generation
                // and packing. Never expand an inherited group into a new write.
                let (_, modules, planned) = self.queue.front().ok_or("missing assigned group")?;
                let group = final_group::Group {
                    name: &name,
                    planned,
                    sources: &self.compiler.sources,
                    modules,
                };
                let receipt = worker.publish(root, guard, group, facets, &mut outputs, |archive| {
                    let identity = &self.compiler.identity;
                    crate::archives::publication(json!([
                        root,
                        identity[0],
                        identity[1],
                        identity[2],
                        [destination.lane, destination.width]
                    ]))?;
                    self.compiler.projection.recheck(root)?;
                    let physical = destination.save(&mut self.remote, planned, archive)?;
                    eprintln!("Final Report group {name} saved in {physical}");
                    Ok(())
                });
                // Each planned group has unique members and enters this prefix once.
                if final_outputs::commit(receipt, count, &mut saved, &mut generated, || {
                    outputs.after_save(root)
                })? {
                    self.compiler.installed.clear();
                    self.compiler.verified = Some(BTreeMap::new());
                }
                self.queue.pop_front();
            }
            Ok(json!({"compiled_modules":0,"saved_shards":saved,"prepared_reports":generated}))
        }
    }

    // The launcher feeds the selected plan through an already opened file.
    // Neither format accepted by report-restore-base can invoke this driver.
    pub(crate) fn publish() -> Result<()> {
        final_group::supervised(publish_lane)
    }

    fn publish_lane() -> Result<()> {
        let root = env::current_dir()?;
        let worker = final_group::Worker::installed(&root)?;
        let lane = env::var("MODULE_LANE")?.parse::<usize>()?;
        let mut raw = Vec::new();
        io::Read::read_to_end(&mut io::stdin().lock(), &mut raw)?;
        let plan = crate::unique_json::decode(&raw)?;
        let destination = final_group::Destination {
            source: crate::compiler_install::runtime::field(&plan, "source")?.to_owned(),
            version: crate::compiler_install::runtime::field(&plan, "version")?.to_owned(),
            lane,
            width: plan["lanes"]
                .as_array()
                .ok_or("missing Report lanes")?
                .len(),
        };
        let mut work = Lane::open(
            Start { plan, lane },
            |start| checkout(&root, start),
            Reader::new,
        )?;
        let mut repair = None;
        loop {
            let error = match work.publish_groups(&root, &worker, &destination) {
                Ok(counts) => {
                    writeln!(io::stdout().lock(), "{counts}")?;
                    return Ok(());
                }
                Err(error) => error,
            };
            // Require both the local error type and the same parser used by
            // the deployed repair reader. Never classify arbitrary I/O text.
            let Some(missing) = prerequisite(error.as_ref()) else {
                return Err(error);
            };
            let start = Start {
                plan: crate::unique_json::decode(&raw)?,
                lane,
            };
            {
                let acquire = || -> Result<fs::File> {
                    let guard = final_outputs::lock(&root)?;
                    publication(&root, &start)?;
                    work.compiler.projection.recheck(&root)?;
                    Ok(guard)
                };
                // Hold the guard through the first index and checkout read.
                // On re-entry reject a repeated or unrelated owner before any
                // new lock or checkout failure can hide the missing member.
                let first = if repair.is_none() {
                    let guard = acquire()?;
                    repair = Repair::load(&start, &work.compiler, &mut work.remote, || {
                        catalog_checkout::compiler(&root)
                    })?;
                    Some(guard)
                } else {
                    None
                };
                let Some(state) = &mut repair else {
                    return Err(error);
                };
                if !state.attempt(
                    missing,
                    &root,
                    || first.map_or_else(acquire, Ok),
                    &mut work.remote,
                )? {
                    return Err(error);
                }
            }
            // Keep the original deadline. Drop all attempt-local installation
            // and counter state, then consult the saved prefix again. The
            // warmup is deliberately confined to the initial checkout.
            let Lane { remote, .. } = work;
            work = Lane::open(
                start,
                |start| {
                    publication(&root, start)?;
                    catalog_checkout::full(&root)
                },
                || Ok(remote),
            )?;
        }
    }

    fn prerequisite<'a>(error: &'a (dyn std::error::Error + 'static)) -> Option<&'a str> {
        let missing = error.downcast_ref::<Missing>()?;
        let message = missing.to_string();
        crate::archives::repair_name(message.as_bytes())?;
        Some(&missing.0)
    }

    pub(crate) fn run() -> Result<()> {
        serve(
            &env::current_dir()?,
            env::var("INPUT_OPERATION").as_deref() == Ok("finalize-lane"),
            io::stdin().lock(),
            io::stdout().lock(),
            checkout,
            Reader::new,
        )
    }

    // Serde also deserializes a struct from a positional array. The lane
    // protocol requires named fields. Keep the issued Local decoder intact.
    fn lane_request<T: serde::de::DeserializeOwned>(line: &str) -> Result<T> {
        if !crate::report_cache::starts_object(line.as_bytes()) {
            return Err("expected a final Report request object".into());
        }
        Ok(serde_json::from_value(crate::unique_json::decode(
            line.as_bytes(),
        )?)?)
    }

    fn serve<R: Publications + Checkpoints>(
        root: &Path,
        final_lane: bool,
        input: impl BufRead,
        mut output: impl Write,
        read: impl FnOnce(&Path, &Start) -> Result<(Sources, Projection)>,
        connect: impl FnOnce() -> Result<R>,
    ) -> Result<()> {
        let mut reader = None;
        let mut lines = input.lines();
        let Some(first) = lines.next().transpose()? else {
            return Ok(());
        };
        if let Ok(request) = serde_json::from_str::<Request>(&first) {
            let mut local = |request: Request| -> Result<()> {
                let row = request.descriptor;
                row.validate(
                    final_lane,
                    &request.mathlib,
                    &request.keys,
                    &request.modules,
                )?;
                let selection = Selection {
                    indexed: row.members.into_iter().collect(),
                    modules: request.modules,
                    combined: None,
                };
                let restored = selection.install(root, &mut reader, || {
                    report_shard::snapshot(
                        &request.archive,
                        row.bytes,
                        &row.sha256,
                        &row.fingerprint,
                    )
                })?;
                writeln!(output, "{restored}")?;
                output.flush()?;
                Ok(())
            };
            local(request)?;
            for line in lines {
                local(serde_json::from_str(&line?)?)?;
            }
            return Ok(());
        }
        if !final_lane {
            return Err("base Report restoration requires finalize-lane".into());
        }

        let start = lane_request(&first)?;
        drop(first);
        let mut lane = Lane::open(start, |start| read(root, start), connect)?;
        let pending: Vec<_> = lane.queue.iter().map(|(name, _, _)| name).collect();
        writeln!(output, "{}", json!({"pending":pending}))?;
        output.flush()?;
        for line in lines {
            let request = lane_request(&line?)?;
            let restored = lane.selected(root, request, &mut reader)?;
            writeln!(output, "{}", json!(restored))?;
            output.flush()?;
        }
        if !lane.queue.is_empty() {
            return Err("incomplete final Report lane".into());
        }
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::cell::RefCell;

        #[test]
        fn only_typed_installer_errors_get_report_diagnostics() {
            use crate::compiler_install::runtime::ArtifactError;
            let bad_link = ArtifactError::UnsafeLink("lib/lean/A.olean".into());
            assert_eq!(
                prerequisite_error(bad_link.into()).to_string(),
                "unsafe local compiler artifact: lib/lean/A.olean"
            );
            assert_eq!(
                prerequisite_error(ArtifactError::Digest.into()).to_string(),
                "shard length or checksum mismatch"
            );
            let other = io::Error::other("compiler archive digest mismatch");
            assert!(prerequisite_error(other.into()).is::<io::Error>());
        }

        #[test]
        fn only_bounded_multi_shard_plans_prefetch_and_keep_the_first_error() {
            const CAP: u64 = 1 << 30;
            for (items, allowed) in [
                (&[][..], false),
                (&[CAP][..], false),
                (&[1, CAP - 1][..], true),
                (&[1, CAP][..], false),
                (&[u64::MAX, 1][..], false),
                (&[1, u64::MAX, 1][..], false),
            ] {
                assert_eq!(super::super::prefetch(items), allowed);
            }
            for prefetch in [false, true] {
                for invalid in [false, true] {
                    let order = RefCell::new(Vec::new());
                    let result = in_order(
                        vec![1, 2, 3],
                        prefetch,
                        |i| {
                            order.borrow_mut().push(i);
                            if i == 2 {
                                return Err("download".into());
                            }
                            Ok(i)
                        },
                        |i| {
                            order.borrow_mut().push(-i);
                            if invalid {
                                return Err("install".into());
                            }
                            Ok(())
                        },
                    );
                    assert_eq!(
                        result.unwrap_err().to_string(),
                        if invalid { "install" } else { "download" }
                    );
                    assert_eq!(
                        order.into_inner(),
                        if prefetch {
                            vec![1, 2, -1]
                        } else if invalid {
                            vec![1, -1]
                        } else {
                            vec![1, -1, 2]
                        }
                    );
                }
            }
        }

        #[test]
        fn cancelled_transfer_is_not_a_history_miss_when_the_prefix_also_fails() {
            for (first, later) in [
                (io::ErrorKind::InvalidData, io::ErrorKind::Interrupted),
                (io::ErrorKind::Interrupted, io::ErrorKind::UnexpectedEof),
            ] {
                let mut attempts = Vec::new();
                let error = in_order(
                    vec![1, 2, 3, 4],
                    true,
                    |i| match i {
                        1 | 2 => Ok(i),
                        3 => Err(io::Error::from(later).into()),
                        _ => panic!("read beyond the failed transfer"),
                    },
                    |i| {
                        attempts.push(i);
                        Err(io::Error::from(first).into())
                    },
                )
                .unwrap_err();
                assert!(interrupted(error.as_ref()));
                assert_eq!(attempts, [1]);
            }
        }

        #[test]
        fn queued_archives_keep_order_and_release_the_download_handles() {
            let dir = tempfile::tempdir().unwrap();
            let fetched = std::cell::Cell::new(0);
            let mut installed = 0;
            in_order(
                (0..256u32).collect(),
                true,
                |n| {
                    let mut file = tempfile::tempfile_in(dir.path())?;
                    file.write_all(&n.to_le_bytes())?;
                    fetched.set(fetched.get() + 1);
                    Download::keep(file, 4, true)
                },
                |archive| {
                    assert_eq!(fetched.get(), 256);
                    let Download::Pending(data) = archive else {
                        panic!("prefetch retained an open file");
                    };
                    assert_eq!(data.as_slice(), u32::to_le_bytes(installed));
                    installed += 1;
                    Ok(())
                },
            )
            .unwrap();
            assert_eq!(installed, 256);
            assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
        }

        #[test]
        fn only_private_downloads_reuse_the_checked_file() {
            use sha2::{Digest, Sha256};
            use std::{io::Read, os::unix::fs::MetadataExt};
            let key = "a".repeat(64);
            let mut bytes = [0; 80];
            bytes[..4].copy_from_slice(&[31, 139, 8, 8]);
            bytes[10..74].copy_from_slice(key.as_bytes());
            let digest = format!("{:x}", Sha256::digest(bytes));
            let len = bytes.len() as u64;

            let mut named = tempfile::NamedTempFile::new().unwrap();
            named.write_all(&bytes).unwrap();
            assert!(downloaded(named.reopen().unwrap(), len, &digest, Some(&key)).is_err());
            let mut copy = report_shard::snapshot(named.path(), len, &digest, &key).unwrap();
            named.as_file().set_len(0).unwrap();
            let mut read = Vec::new();
            copy.read_to_end(&mut read).unwrap();
            assert_eq!(read, bytes);

            let private = || {
                let mut file = tempfile::tempfile().unwrap();
                file.write_all(&bytes).unwrap();
                file
            };
            assert!(downloaded(private(), len, &key, Some(&key)).is_err());
            assert!(downloaded(private(), len, &digest, Some(&"f".repeat(64))).is_err());
            assert_eq!(
                downloaded(private(), len - 1, &digest, Some(&key))
                    .unwrap_err()
                    .to_string(),
                "shard length or checksum mismatch"
            );
            let file = private();
            let inode = file.metadata().unwrap().ino();
            let mut ready = downloaded(file, len, &digest, Some(&key)).unwrap();
            assert_eq!(ready.metadata().unwrap().ino(), inode);
            read.clear();
            ready.read_to_end(&mut read).unwrap();
            assert_eq!(read, bytes);
        }

        #[test]
        fn failed_shard_releases_its_private_file_before_installing_the_prefix() {
            use std::{cell::Cell, os::unix::fs::MetadataExt};
            let dir = tempfile::tempdir().unwrap();
            let live = Cell::new(0);
            struct Piece<'a>(fs::File, &'a Cell<u32>);
            impl Drop for Piece<'_> {
                fn drop(&mut self) {
                    self.1.set(self.1.get() - 1);
                }
            }
            let result = in_order(
                vec![1, 2, 3],
                true,
                |n| {
                    let mut piece = Piece(tempfile::tempfile_in(dir.path())?, &live);
                    live.set(live.get() + 1);
                    assert_eq!(piece.0.metadata()?.nlink(), 0);
                    piece.0.write_all(&[n; 4096])?;
                    if n == 3 {
                        return Err(io::Error::from_raw_os_error(libc::ENOSPC).into());
                    }
                    Ok(piece)
                },
                |mut piece| {
                    use std::io::Read;
                    let mut b = [0];
                    piece.0.rewind()?;
                    piece.0.read_exact(&mut b)?;
                    assert_eq!(live.get(), 3 - u32::from(b[0]));
                    Ok(())
                },
            );
            assert_eq!(
                result
                    .unwrap_err()
                    .downcast::<io::Error>()
                    .unwrap()
                    .raw_os_error(),
                Some(libc::ENOSPC)
            );
            assert_eq!(live.get(), 0);
            assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
        }

        impl Base {
            fn open(plan: Plan, remote: &mut impl Publications) -> Result<Self> {
                let current = plan.current(remote)?;
                Self::paired(plan, (&current.0, current.1), remote)
            }
        }

        struct Source {
            report: Value,
            compiler: Value,
            calls: Vec<String>,
            checkpoints: BTreeMap<String, Value>,
        }

        impl Checkpoints for Source {
            fn volumes(&self, version: &str) -> Result<Value> {
                Ok(json!([{"ref": format!("refs/tags/{version}-part-2")}]))
            }

            fn fresh(
                &mut self,
                version: &str,
            ) -> Result<Option<crate::report_cache::base::Catalog>> {
                self.calls.push(format!("fresh {version}"));
                self.checkpoints
                    .get(version)
                    .map(|page| {
                        Ok(crate::report_cache::base::Catalog::new(
                            serde_json::from_value(page.clone())?,
                        ))
                    })
                    .transpose()
            }

            fn header(&self, _: &str, _: &str, _: &Value, _: &str) -> Result<[u8; 75]> {
                panic!("all fixture checkpoints have labels")
            }
        }

        impl Publications for Source {
            fn index(&mut self, tag: &str, compiler: bool) -> Result<Value> {
                self.calls.push(tag.to_owned());
                if !compiler || self.compiler["combined_report_version"] == tag {
                    return if self.report.is_null() {
                        Err("unavailable index".into())
                    } else {
                        Ok(self.report.clone())
                    };
                }
                let mut row = self.compiler.clone();
                row["version"] = json!(tag);
                row["source"] = json!(tag.strip_prefix("lean-modules-").unwrap());
                Ok(row)
            }
            fn shard(
                &mut self,
                combined: bool,
                version: &str,
                asset: &str,
                key: &str,
                _: &str,
                _: u64,
                _: &fs::File,
            ) -> Result<()> {
                if combined {
                    assert_eq!(
                        (version, asset, key),
                        ("physical-part-2", "old.tgz", "old-key")
                    );
                    self.calls.push(key.to_owned());
                    return Err("historical shard unavailable".into());
                }
                assert_eq!(version, "older");
                assert_eq!(key, "Z.tar.gz-report");
                assert_eq!(key, asset);
                self.calls.push(asset.to_owned());
                Err("download failed".into())
            }
        }
        fn fixture(same: bool) -> (Plan, Source) {
            let source = "a".repeat(40);
            let base = if same { source.clone() } else { "b".repeat(40) };
            let plan = Plan {
                compiler_version: format!("lean-modules-{source}"),
                base_version: Some(format!("lean-modules-{base}-report")),
                source,
                mathlib: "math".into(),
            };
            let mut compiler = json!({"schema":"lean-module-shards-v1","kind":"compiler","mathlib":"math","targets":{},"shards":{}});
            let mut report = json!({"kind":"report","version":plan.base_version,"compiler_version":format!("lean-modules-{base}"),
                "source":base,"mathlib":"math","targets":{},"shards":{}});
            for (name, owner) in [("A", "Z"), ("B", "Y")] {
                compiler["targets"][name] = json!({"key":"input","shard":owner});
                compiler["shards"][owner] =
                    json!({"key":format!("{owner}.tar.gz"),"members":[name]});
                report["targets"][name] =
                    json!({"key":"c".repeat(64),"compiler_input":"input","shard":owner});
                let key = format!("{owner}.tar.gz-report");
                report["shards"][owner] = json!({"key":key,"asset":key,"members":[name],"artifact_kind":"report",
                    "version":"older","sha256":"1".repeat(64),"bytes":1,"fingerprint":inputs::shard_fingerprint(json!(["math",[[name,"c".repeat(64)]]])).unwrap()});
            }
            (
                plan,
                Source {
                    compiler,
                    report,
                    calls: vec![],
                    checkpoints: BTreeMap::new(),
                },
            )
        }

        fn assigned() -> (Start, Source) {
            let (plan, remote) = fixture(false);
            let mut value = json!({"schema":"lean-module-shards-v1", "kind":"report",
                "source_only":true, "source":plan.source,"version":format!("{}-report",plan.compiler_version),
                "mathlib":plan.mathlib, "compiler_version":plan.compiler_version,"base_version":plan.base_version,
                "targets":remote.report["targets"],"shards":{}, "inherited":{}, "lanes":[["Z","Y"]]});
            for (member, group) in [("A", "Z"), ("B", "Y")] {
                let key = "d".repeat(64);
                value["targets"][member]["key"] = json!(key);
                value["targets"][member]["deps"] = json!(["Other", "Support"]);
                value["targets"][member]["report_inputs"] = json!([member]);
                value["shards"][group] =
                    inputs::shard_row(json!(["math", format!("{group}.tar.gz"), [[member, key]]]))
                        .unwrap();
            }
            (
                Start {
                    plan: value,
                    lane: 0,
                },
                remote,
            )
        }

        #[test]
        fn cross_lane_conflict_precedes_any_response_even_if_this_lane_is_complete() {
            let (mut start, mut remote) = assigned();
            start.plan["lanes"] = json!([["Z"], ["Y"]]);
            start.plan["inherited"]["Z"] = start.plan["shards"]["Z"].clone();
            let version = start.plan["version"].as_str().unwrap();
            let mut page = json!({"Y.tar.gz-report":{"state":"uploaded","size":1,"digest":"e".repeat(64),
                "label":start.plan["shards"]["Y"]["fingerprint"]}});
            remote.checkpoints.insert(version.into(), page.clone());
            page["Y.tar.gz-report"]["digest"] = json!("f".repeat(64));
            remote.checkpoints.insert(format!("{version}-part-2"), page);
            assert_eq!(
                Lane::open(start, observed, || Ok(remote))
                    .err()
                    .unwrap()
                    .to_string(),
                "conflicting partials for module shard: Y"
            );
        }

        #[test]
        fn an_unassigned_group_must_be_complete_even_outside_this_lane() {
            let (mut start, remote) = assigned();
            start.plan["lanes"] = json!([["Z"]]);
            start.plan["inherited"]["Z"] = start.plan["shards"]["Z"].clone();
            let err = Lane::open(start, observed, || Ok(remote)).err().unwrap();
            assert_eq!(err.to_string(), "unassigned pending Report group: Y");
        }

        #[test]
        fn a_retry_refreshes_all_missing_groups_and_inherited_identity_is_semantic() {
            for field in ["asset", "key", "fingerprint", "members", "assembly"] {
                let (mut start, remote) = assigned();
                start.plan["shards"]["Z"]["assembly"] = json!("a");
                start.plan["inherited"] = start.plan["shards"].clone();
                start.plan["inherited"]["Z"][field] = json!("different");
                let retry = Start {
                    plan: start.plan.clone(),
                    lane: 0,
                };
                let active = Lane::open(start, observed, || Ok(remote)).unwrap();
                if field == "asset" {
                    assert!(active.queue.is_empty());
                    assert_eq!(active.remote.calls.len(), 3);
                    continue;
                }
                assert_eq!(active.queue.len(), 1);
                assert_eq!(active.queue[0].0, "Z");
                assert_eq!(active.remote.calls.len(), 5);
                let mut remote = active.remote;
                let version = retry.plan["version"].as_str().unwrap();
                remote.checkpoints.insert(
                    version.to_owned(),
                    json!({"Z.tar.gz-report":{"label":retry.plan["shards"]["Z"]["fingerprint"],
                    "size":100,"state":"uploaded","digest":"f".repeat(64)}}),
                );
                let active = Lane::open(retry, observed, || Ok(remote)).unwrap();
                assert!(active.queue.is_empty());
                assert_eq!(active.remote.calls.len(), 10);
            }
        }

        fn observed(_: &Start) -> Result<(Sources, Projection)> {
            let (original, _) = assigned();
            let mut targets = original.plan["targets"].clone();
            for name in ["A", "B"] {
                targets[name].as_object_mut().unwrap().remove("shard");
            }
            targets["Other"] = json!({"key":"support","deps":[]});
            Ok((
                serde_json::from_value(json!({
                    "A":{"source":"src/A.lean","report_utility":null},
                    "B":{"source":"src/B.lean"}
                }))?,
                serde_json::from_value(json!({
                    "targets":targets,
                    "reported":{"A":"registered/A","B":"registered/B"},
                    "utilities":{"registered/A":{"claimModule":"Other"}}
                }))?,
            ))
        }

        #[test]
        fn a_sibling_target_change_stops_before_compiler_lookup_even_when_complete() {
            for field in [
                "key",
                "compiler_input",
                "deps",
                "report_inputs",
                "extra",
                "absent",
                "additional",
            ] {
                let (mut start, _) = assigned();
                start.plan["lanes"] = json!([["Z"], ["Y"]]);
                start.plan["inherited"] = start.plan["shards"].clone();
                let targets = &mut start.plan["targets"];
                match field {
                    "absent" => {
                        targets.as_object_mut().unwrap().remove("B");
                    }
                    "additional" => targets["C"] = targets["B"].clone(),
                    "deps" => targets["B"][field] = json!(["Support", "Other"]),
                    "report_inputs" => targets["B"][field] = json!(["B", "Other"]),
                    _ => targets["B"][field] = json!("changed"),
                }
                let err =
                    Lane::<Source>::open(start, observed, || panic!("unexpected compiler read"))
                        .err()
                        .unwrap();
                assert_eq!(
                    err.to_string(),
                    "worker compiler inputs differ from its plan",
                    "{field}"
                );
            }
        }

        #[test]
        fn a_missing_source_or_registration_is_not_a_cache_miss() {
            for failure in ["reader", "source", "registration"] {
                let (start, _) = assigned();
                let read = |start: &Start| {
                    let (mut sources, mut projected) = observed(start)?;
                    match failure {
                        "source" => {
                            sources.remove("A");
                        }
                        "registration" => {
                            projected.reported.remove("B");
                        }
                        _ => return Err("reader failed".into()),
                    }
                    Ok((sources, projected))
                };
                assert!(
                    Lane::<Source>::open(start, read, || panic!("unexpected compiler read"))
                        .is_err()
                );
            }
            let (mut start, _) = assigned();
            start.plan["lanes"] = json!([["Z"], ["Y"]]);
            let bindings = checked_modules(&start, &observed(&start).unwrap()).unwrap();
            assert_eq!(bindings.keys().collect::<Vec<_>>(), ["A"]);
        }

        // Exercise the base protocol independently of the compiler service.
        // These checkout rows declare no compiler inputs.
        fn base_only() -> (Start, Source) {
            let (mut start, remote) = assigned();
            for name in ["A", "B"] {
                start.plan["targets"][name]["report_inputs"] = json!([]);
            }
            (start, remote)
        }

        fn base_checkout(start: &Start) -> Result<(Sources, Projection)> {
            let (sources, mut projection) = observed(start)?;
            for name in ["A", "B"] {
                projection
                    .targets
                    .get_mut(name)
                    .unwrap()
                    .insert("report_inputs".into(), json!([]));
            }
            Ok((sources, projection))
        }

        #[test]
        fn malformed_support_rows_fail_before_the_first_publication_read() {
            let (start, _) = assigned();
            let opened = Lane::<Source>::open(
                start,
                |start| {
                    let (sources, mut projection) = observed(start)?;
                    projection.targets.get_mut("Other").unwrap().remove("deps");
                    Ok((sources, projection))
                },
                || panic!("unexpected index lookup"),
            );
            assert_eq!(
                opened.err().unwrap().to_string(),
                "missing compiler imports"
            );
        }

        #[test]
        fn ambiguous_support_member_stops_before_fetch_and_does_not_advance() -> Result<()> {
            let (start, mut remote) = assigned();
            // Other is compiler-only, so Report pairing alone cannot reject it.
            remote.compiler["targets"]["Other"] = json!({"key":"support","shard":"Z"});
            for group in ["Y", "Z"] {
                remote.compiler["shards"][group]["members"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!("Other"));
            }
            let mut lane = Lane::open(
                start,
                |start| {
                    let (sources, mut projection) = observed(start)?;
                    projection.targets.insert(
                        "Support".into(),
                        serde_json::from_value(json!({"deps":[],"key":"aux"}))?,
                    );
                    Ok((sources, projection))
                },
                || Ok(remote),
            )?;
            let root = tempfile::tempdir()?;
            let calls = lane.remote.calls.clone();
            let result = lane.selected(root.path(), Selected { shard: "Z".into() }, &mut None);
            assert_eq!(
                result.unwrap_err().to_string(),
                "shard content differs from publication index"
            );
            assert!(lane.compiler.installed.is_empty());
            assert_eq!(lane.queue.front().unwrap().0, "Z");
            assert_eq!(lane.remote.calls, calls);
            assert!(!root.path().join(".lake").exists());
            Ok(())
        }

        #[test]
        fn unresolved_input_keeps_the_group_and_sends_no_reply() -> Result<()> {
            let (start, remote) = assigned();
            let root = tempfile::tempdir()?;
            let mut lane = Lane::open(start, observed, || Ok(remote))?;
            let previous = lane.remote.calls.clone();
            let result = lane.selected(root.path(), Selected { shard: "Z".into() }, &mut None);
            assert_eq!(result.unwrap_err().to_string(), "unknown Report input");
            assert_eq!(lane.queue.front().unwrap().0, "Z");
            assert_eq!(lane.remote.calls, previous);
            assert!(lane.compiler.installed.is_empty());
            assert!(!root.path().join(".lake").exists());
            Ok(())
        }

        #[test]
        fn repair_is_typed_and_not_triggered_by_transport_diagnostics() {
            assert_eq!(prerequisite(&Missing("D5.A".into())), Some("D5.A"));
            for invalid in ["D5..A", "D5.A\n", "", "A: conflict"] {
                assert_eq!(prerequisite(&Missing(invalid.to_owned())), None);
            }
            let message = Missing("A".into()).to_string();
            assert_eq!(prerequisite(&io::Error::other(message)), None);
        }

        #[test]
        fn repair_rejects_a_mismatched_publication_before_reading_the_checkout() -> Result<()> {
            for (field, value) in [
                ("mathlib", "other"),
                ("kind", "report"),
                ("schema", "unrecognized"),
            ] {
                let (start, remote) = assigned();
                let mut lane = Lane::open(start, observed, || Ok(remote))?;
                let (start, _) = assigned();
                let before = lane.remote.calls.len();
                lane.remote.compiler[field] = json!(value);
                let state = Repair::load(&start, &lane.compiler, &mut lane.remote, || {
                    panic!("unbound checkout")
                })?;
                assert!(state.is_none());
                assert_eq!(lane.remote.calls.len(), before + 1);
            }
            Ok(())
        }

        #[test]
        fn repair_reads_one_compiler_index_and_covers_all_assigned_reports() -> Result<()> {
            let (start, remote) = assigned();
            let mut lane = Lane::open(start, observed, || Ok(remote))?;
            let (start, _) = assigned();
            let before = lane.remote.calls.len();
            let mut state = Repair::load(&start, &lane.compiler, &mut lane.remote, || {
                let (sources, mut compiler) = observed(&start)?;
                compiler.targets.insert(
                    "Support".into(),
                    serde_json::from_value(json!({"key":"aux","deps":[]}))?,
                );
                Ok((sources, compiler))
            })?
            .unwrap();
            assert_eq!(
                state
                    .required
                    .iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>(),
                ["A", "B", "Other", "Support"]
            );
            assert_eq!(lane.remote.calls.len(), before + 1);
            // Neither an out-of-scope name nor a repeated owner can ask for
            // the archive or authorize a retry.
            state.repaired.insert("Z".into());
            let root = tempfile::tempdir()?;
            for name in ["A", "unknown"] {
                assert!(!state.attempt(
                    name,
                    root.path(),
                    || panic!("unexpected checkout lock"),
                    &mut lane.remote
                )?);
            }
            assert_eq!(lane.remote.calls.len(), before + 1);
            assert!(!root.path().join(".lake").exists());
            Ok(())
        }

        #[test]
        fn compiler_scope_uses_report_misses_and_only_confirmed_installs() -> Result<()> {
            let (start, remote) = assigned();
            let root = tempfile::tempdir()?;
            let mut lane = Lane::open(
                start,
                |start| {
                    let (sources, mut projection) = observed(start)?;
                    projection.targets.insert(
                        "Support".into(),
                        serde_json::from_value(json!({"key":"shared","deps":["Other","A"]}))?,
                    );
                    Ok((sources, projection))
                },
                || Ok(remote),
            )?;
            let c = &mut lane.compiler;
            let names = vec!["A".to_owned(), "B".to_owned()];
            let all = names.iter().cloned().collect();
            assert!(c
                .restore(root.path(), &names, &all, &mut lane.remote, &mut None)?
                .is_none());
            assert!(c.installed.is_empty());
            c.installed.insert("A".into());
            // B's Report hit cannot satisfy A's imports. The cycle closes at A.
            let hit = Names::from(["B".into()]);
            for name in ["Other", "Support"] {
                let err = c
                    .restore(root.path(), &names, &hit, &mut lane.remote, &mut None)
                    .unwrap_err();
                assert_eq!(
                    err.to_string(),
                    format!("published compiler prerequisite unavailable: {name}")
                );
                c.installed.insert(name.to_owned());
            }
            let request = c.restore(root.path(), &names, &hit, &mut lane.remote, &mut None)?;
            assert_eq!(serde_json::to_value(request)?, json!([["A"], ["A"]]));
            assert!(c.groups(&names) == vec![("Y".into(), vec!["B".into()])]);
            let row = c.projection.targets.get_mut("B").unwrap();
            row.insert("key".into(), json!("input"));
            row.remove("compiler_input");
            assert_eq!(c.groups(&names).len(), 1);
            for value in [json!(null), json!("old"), json!("")] {
                c.projection
                    .targets
                    .get_mut("B")
                    .unwrap()
                    .insert("compiler_input".into(), value);
                assert!(c.groups(&names).is_empty());
            }
            c.projection
                .targets
                .get_mut("B")
                .unwrap()
                .remove("compiler_input");
            c.index.targets.get_mut("B").unwrap().compiler_input = Some(None);
            assert!(c.groups(&names).is_empty());
            assert!(!root.path().join(".lake").exists());
            Ok(())
        }

        #[test]
        fn only_the_next_group_with_its_checkout_bindings_can_advance_a_lane() {
            let (start, remote) = base_only();
            let mut active = Lane::open(start, base_checkout, || Ok(remote)).unwrap();
            assert_eq!(active.queue.len(), 2);
            assert_eq!(
                active.queue[0].1["A"],
                (
                    "d".repeat(64),
                    "src/A.lean".into(),
                    json!({"claimModule":"Other"})
                )
            );
            assert_eq!(active.queue[1].1["B"].2, Value::Null);
            let root = tempfile::tempdir().unwrap();
            let mut reader = None;
            let (restored, pending) = active
                .prepare_group(root.path(), Selected { shard: "Z".into() }, &mut reader)
                .unwrap();
            assert!(restored.is_empty());
            // A report without direct compiler inputs still needs generation.
            assert_eq!(json!(pending), json!([["A"], []]));
            assert_eq!(active.queue.front().unwrap().0, "Z");
            let mut select = |shard: &str| {
                active.selected(
                    root.path(),
                    Selected {
                        shard: shard.into(),
                    },
                    &mut reader,
                )
            };
            assert!(select("Y").is_err());
            assert!(select("Z").unwrap().is_empty());
            assert!(select("Z").is_err());
            assert!(select("Y").unwrap().is_empty());
            assert!(select("Y").is_err());
            assert!(active.queue.is_empty());
            assert!(root.path().read_dir().unwrap().next().is_none());
        }

        #[test]
        fn lane_stream_distinguishes_completed_groups_from_empty_restores() {
            let dir = tempfile::tempdir().unwrap();
            let (start, _) = base_only();
            let request = json!({"lane":0,"plan":start.plan});
            let z = json!({"shard":"Z"});
            let y = json!({"shard":"Y"});
            let forged = json!({"shard":"Z","modules":{"A":["d".repeat(64),"wrong.lean",null]}});
            let local = json!({"archive":"unused","descriptor":start.plan["shards"]["Z"],"mathlib":"math","keys":{},"modules":{}});
            let check = |input: String, ok: bool, replies: &[Value]| {
                let (_, remote) = base_only();
                let mut output = Vec::new();
                let result = serve(
                    dir.path(),
                    true,
                    input.as_bytes(),
                    &mut output,
                    |_, start| base_checkout(start),
                    || Ok(remote),
                );
                assert_eq!(result.is_ok(), ok, "{result:?}");
                let actual: Vec<Value> = serde_json::Deserializer::from_slice(&output)
                    .into_iter()
                    .collect::<std::result::Result<_, _>>()
                    .unwrap();
                assert_eq!(actual, replies);
            };
            let pending = json!({"pending":["Z","Y"]});
            check(
                format!("{request}\n{z}\n{y}\n"),
                true,
                &[pending.clone(), json!([]), json!([])],
            );
            for extra in [
                String::new(),
                request.to_string(),
                local.to_string(),
                forged.to_string(),
                json!(["Z"]).to_string(),
                y.to_string(),
            ] {
                check(
                    format!("{request}\n{extra}"),
                    false,
                    std::slice::from_ref(&pending),
                );
            }
            check(format!("{request}\n{z}\n{z}"), false, &[pending, json!([])]);
            let mut complete = request.clone();
            complete["plan"]["inherited"] = start.plan["shards"].clone();
            let empty = json!({"pending":[]});
            check(complete.to_string(), true, std::slice::from_ref(&empty));
            check(json!([complete["plan"], 0]).to_string(), false, &[]);
            check(format!("{complete}\n{z}"), false, &[empty]);
            let duplicate = format!(r#"{{"lane":0,"lane":1,"plan":{}}}"#, start.plan);
            check(duplicate, false, &[]);
            assert!(dir.path().read_dir().unwrap().next().is_none());
        }

        #[test]
        fn invalid_source_layout_or_assignment_cannot_skip_groups() {
            // The old Remote rejects an invalid matrix before any preparation,
            // even when every group in this particular lane is already saved.
            for (count, lane) in [(0, 0), (256, 256), (257, 0), (257, 256)] {
                let (mut start, _) = assigned();
                start.plan["lanes"] = Value::Array(vec![json!([]); count]);
                start.lane = lane;
                assert!(Lane::<Source>::open(
                    start,
                    |_| panic!("unexpected preparation"),
                    || panic!("unexpected Release lookup")
                )
                .is_err());
            }
            let (mut start, remote) = assigned();
            let mut lanes = vec![json!([]); 256];
            lanes[0] = json!(["Z", "Y"]);
            start.plan["lanes"] = Value::Array(lanes);
            start.lane = 255;
            let lane = Lane::open(start, observed, || Ok(remote)).unwrap();
            assert!(lane.queue.is_empty());

            for field in [
                "source_only",
                "source",
                "version",
                "owner",
                "asset",
                "members",
                "target",
                "duplicate",
                "unknown",
                "lane",
            ] {
                let (mut start, remote) = assigned();
                match field {
                    "source_only" => start.plan[field] = json!(false),
                    "owner" => start.plan["targets"]["A"]["shard"] = json!("Y"),
                    "asset" | "members" => start.plan["shards"]["Z"][field] = json!("unbound"),
                    "target" => start.plan["targets"]["A"]["key"] = json!("unbound"),
                    "duplicate" => start.plan["lanes"] = json!([["Z"], ["Z"]]),
                    "unknown" => start.plan["lanes"] = json!([["X"]]),
                    "lane" => start.lane = 1,
                    _ => start.plan[field] = json!("unbound"),
                }
                assert!(
                    Lane::open(start, observed, || Ok(remote)).is_err(),
                    "{field}"
                );
            }
        }

        #[test]
        fn failed_download_precedes_an_unsafe_live_destination() {
            let dir = tempfile::tempdir().unwrap();
            fs::create_dir(dir.path().join(".lake")).unwrap();
            std::os::unix::fs::symlink("elsewhere", dir.path().join(".lake/build")).unwrap();
            let (plan, mut remote) = fixture(true);
            let base = Base::open(plan, &mut remote).unwrap();
            let modules = Modules::from([(
                "A".to_owned(),
                ("c".repeat(64), "A.lean".into(), Value::Null),
            )]);
            let err = base
                .restore_selected(dir.path(), true, modules, &mut remote, &mut None)
                .unwrap_err();
            assert_eq!(err.to_string(), "download failed");
            assert!(dir.path().join(".lake/build").is_symlink());
            assert!(!dir.path().join(".lake/elsewhere").exists());
        }

        #[test]
        fn only_selected_physical_rows_can_fail_and_the_fingerprint_precedes_transfer() {
            let dir = tempfile::tempdir().unwrap();
            for field in ["bytes", "asset", "members", "fingerprint"] {
                let (plan, mut remote) = fixture(true);
                remote.report["shards"]["Y"][field] = Value::Null;
                if field == "fingerprint" {
                    remote.report["shards"]["Y"][field] = json!("f".repeat(64));
                }
                let base = Base::open(plan, &mut remote).unwrap();
                let restore = |names: &[&str], remote: &mut Source| {
                    let modules = names
                        .iter()
                        .map(|&n| (n.to_owned(), ("c".repeat(64), "A.lean".into(), Value::Null)))
                        .collect();
                    base.restore_selected(dir.path(), true, modules, remote, &mut None)
                };
                assert!(restore(&[], &mut remote).unwrap().is_empty());
                let e = restore(&["B"], &mut remote).unwrap_err();
                if field == "fingerprint" {
                    assert!(e.to_string().contains("fingerprint"));
                }
                assert_eq!(remote.calls.len(), 2);
                assert_eq!(
                    restore(&["A", "B"], &mut remote).unwrap_err().to_string(),
                    "download failed"
                );
                assert_eq!(remote.calls.len(), 3);
            }
        }

        #[test]
        fn no_base_allows_only_the_current_or_linked_combined_index() -> Result<()> {
            let previous = format!("lean-modules-{}", "e".repeat(40));
            for case in [
                "current",
                "earlier",
                "absent",
                "unpublished",
                "split",
                "mathlib",
                "version",
                "pinned",
                "truncated",
            ] {
                let (mut start, mut remote) = base_only();
                let current = start.plan["compiler_version"].as_str().unwrap().to_owned();
                let mut expected = vec![current];
                if case != "absent" {
                    remote.compiler["combined_report_version"] = json!(previous);
                }
                if case == "pinned" {
                    let tag = start.plan["base_version"].as_str().unwrap().to_owned();
                    remote.report = Value::Null;
                    let plan = Plan::deserialize(&start.plan)?;
                    assert!(Base::open(plan, &mut remote).is_err());
                    assert_eq!(remote.calls, [expected[0].clone(), tag]);
                    continue;
                }
                start.plan["base_version"] = Value::Null;
                remote.report =
                    json!({"schema":"lean-module-shards-v1","version":previous,"mathlib":"math"});
                match case {
                    "truncated" => {
                        start.plan.as_object_mut().unwrap().remove("base_version");
                        assert!(Lane::<Source>::open(start, |_| panic!(), || panic!()).is_err());
                        continue;
                    }
                    "current" => {
                        remote.compiler.as_object_mut().unwrap().remove("kind");
                    }
                    "unpublished" => remote.report = Value::Null,
                    "split" => remote.report["kind"] = json!("compiler"),
                    "mathlib" => remote.report["mathlib"] = json!("different"),
                    "version" => remote.report["version"] = json!("wrong"),
                    _ => (),
                }
                if !matches!(case, "absent" | "current") {
                    expected.push(previous.clone());
                }
                let mut lane = Lane::open(start, base_checkout, || Ok(remote))?;
                assert_eq!(
                    matches!(lane.base, Base::Combined(_)),
                    matches!(case, "earlier" | "current")
                );
                assert_eq!(&lane.remote.calls[..expected.len()], expected);
                assert_eq!(lane.remote.calls.len(), expected.len() + 2);
                let dir = tempfile::tempdir()?;
                for shard in ["Z", "Y"] {
                    assert!(lane
                        .selected(
                            dir.path(),
                            Selected {
                                shard: shard.into()
                            },
                            &mut None
                        )?
                        .is_empty());
                }
                assert!(!dir.path().join(".lake").exists());
            }
            Ok(())
        }

        #[test]
        fn combined_uses_the_old_key_only_for_report_inputs_and_keeps_the_committed_prefix(
        ) -> Result<()> {
            let (_, mut source) = fixture(false);
            let dir = tempfile::tempdir()?;
            let bind = |name: &str| {
                (
                    name.to_owned(),
                    ("match".to_owned(), format!("{name}.lean"), Value::Null),
                )
            };
            let modules = ["A", "B", "C"].map(bind).into_iter().collect::<Modules>();
            let mut raw = json!({"targets":{
                "A":{"key":"match","shard":"A"},
                "B":{"key":"changed","shard":"B","report_inputs":[]},
                "C":{"key":"match","shard":"C","report_inputs":[]}
            },"shards":{}});
            for name in ["A", "B", "C"] {
                raw["shards"][name] = json!({"version":"physical-part-2","members":[name],"key":"old-key",
                    "asset":"old.tgz","bytes":100,"sha256":"a".repeat(64)});
            }
            for invalid in ["owner", "kind", "missing-owner", "missing-key", "valid"] {
                let mut index = raw.clone();
                match invalid {
                    "missing-owner" | "missing-key" => {
                        let row = index["targets"]["A"].as_object_mut().unwrap();
                        row.insert("report_inputs".into(), json!([]));
                        row.remove(if invalid == "missing-owner" {
                            "shard"
                        } else {
                            "key"
                        });
                    }
                    "owner" => index["shards"]["C"]["members"] = json!(["D"]),
                    "kind" => index["shards"]["C"]["artifact_kind"] = json!("compiler"),
                    _ => (),
                }
                let base = Base::Combined(index);
                assert!(base
                    .restore_selected(dir.path(), true, modules.clone(), &mut source, &mut None)?
                    .is_empty());
                assert_eq!(source.calls.len(), usize::from(invalid == "valid"));
            }
            for prefetch in [false, true] {
                let mut restored = Names::new();
                let result = in_order(vec!["A", "B", "C"], prefetch, Ok, |name| {
                    let added = match name {
                        "A" => Ok(vec![name.to_owned()]),
                        "B" => Err("damaged second shard".into()),
                        _ => panic!("processed after a damaged shard"),
                    };
                    super::super::acknowledge(&mut restored, added)
                });
                assert_eq!(result.unwrap_err().to_string(), "damaged second shard");
                assert_eq!(restored, Names::from(["A".to_string()]));
            }
            Ok(())
        }

        #[test]
        fn later_invalid_combined_target_stops_selection_before_the_first_download() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let modules: Modules = ["A", "Z"]
                .map(|n| {
                    (
                        n.to_owned(),
                        ("match".to_owned(), format!("{n}.lean"), Value::Null),
                    )
                })
                .into_iter()
                .collect();
            for (last, downloads) in [
                (Value::Null, 0),
                (json!(true), 0),
                (json!(2), 0),
                (json!(["report_inputs"]), 0),
                (json!("report_inputs"), 0),
                (json!([]), 1),
                (json!(""), 1),
                (json!({"key":"match","report_inputs":[]}), 0),
                (json!({"shard":"Z","report_inputs":[]}), 0),
                (json!({"key":"different","report_inputs":[]}), 1),
                (json!({}), 1),
            ] {
                let (_, mut source) = fixture(false);
                let base = Base::Combined(json!({
                    "targets":{"A":{"key":"match","shard":"A","report_inputs":[]},"Z":last},
                    "shards":{"A":{"version":"physical-part-2","members":["A"],"key":"old-key",
                        "asset":"old.tgz","bytes":100,"sha256":"a".repeat(64)}}
                }));
                assert!(base
                    .restore_selected(dir.path(), true, modules.clone(), &mut source, &mut None,)?
                    .is_empty());
                assert_eq!(source.calls.len(), downloads, "{last}");
            }
            Ok(())
        }

        #[test]
        fn combined_checks_compiler_siblings_but_extracts_only_selected_triplets() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let triple =
                ["", ".hash", ".trace"].map(|s| format!("lean-inspector/modules/A.zip{s}"));
            let extra = "variant/lib/lean/A.olean";
            let sibling = "lib/lean/B.olean";
            for case in [
                "valid",
                "duplicate",
                "missing",
                "truncated",
                "undeclared",
                "facts",
                "no-report",
                "wrong-origin",
                "no-origin",
            ] {
                let stage = dir.path().join(case);
                let mut manifest = json!({
                    "A":{"build":".","extra_builds":["variant"],"report":true,
                         "paths":[triple[0], triple[1], triple[2], extra]},
                    "B":{"build":".","paths":[sibling]}
                });
                manifest["A"]["compiler_assembly"] =
                    json!({"group":"A","origins":{"A":"revision"}});
                match case {
                    "duplicate" => manifest["A"]["paths"][3] = json!(triple[0]),
                    "missing" => manifest["A"]["paths"][1] = json!("lib/lean/A.trace"),
                    "undeclared" => manifest["B"]["paths"][0] = json!("../entry"),
                    "facts" => manifest["B"]["report_facts"] = json!(true),
                    "no-report" => manifest["A"]["report"] = json!(false),
                    "wrong-origin" => manifest["A"]["compiler_assembly"]["group"] = json!("B"),
                    "no-origin" => {
                        manifest["A"]
                            .as_object_mut()
                            .unwrap()
                            .remove("compiler_assembly");
                    }
                    _ => (),
                }
                let gzip = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::fast());
                let mut tar = tar::Builder::new(gzip);
                let mut add = |path: &str, data: &[u8]| {
                    let mut header = tar::Header::new_ustar();
                    header.set_mode(0o644);
                    header.set_size(data.len() as u64);
                    tar.append_data(&mut header, path, data)
                };
                // Assembly belongs to the least name, even with B first on the wire.
                let header = format!(r#"{{"B":{},"A":{}}}"#, manifest["B"], manifest["A"]);
                add("shard-members.json", header.as_bytes())?;
                for path in &triple {
                    add(path, b"report")?;
                }
                add(extra, b"compiler")?;
                if case != "truncated" {
                    add(sibling, b"other")?;
                }
                let data = tar.into_inner()?.finish()?;
                use sha2::{Digest, Sha256};
                let sha = format!("{:x}", Sha256::digest(&data));
                let verify = |fp| {
                    report_shard::check_archive(&data[..], io::sink(), data.len() as u64, &sha, fp)
                };
                verify(None)?;
                assert!(verify(Some(&"a".repeat(64))).is_err());
                let descriptor = json!({"group":"A","origins":{"A":"revision"}});
                let result = report_shard::extract(
                    Names::from(["A".into(), "B".into()]),
                    Names::from(["A".into()]),
                    &stage,
                    Names::new(),
                    true,
                    Some(combined_manifest(&descriptor)),
                    || Ok(&data[..]),
                );
                assert!(!stage.join(extra).exists() && !stage.join(sibling).exists());
                if case == "valid" {
                    let (groups, _, order) = result?;
                    assert_eq!(order, ["A"]);
                    assert_eq!(groups["A"], Names::from(triple.clone()));
                    for path in &triple {
                        assert_eq!(fs::read(stage.join(path))?, b"report");
                    }
                } else {
                    assert!(result.is_err(), "{case}");
                }
            }
            Ok(())
        }

        #[test]
        fn paired_compiler_is_reused_only_for_the_same_version_and_mismatches_are_fatal() {
            for same in [false, true] {
                let (plan, mut remote) = fixture(same);
                let mut expected = vec![
                    plan.compiler_version.clone(),
                    plan.base_version.clone().unwrap(),
                ];
                if !same {
                    expected.push(remote.report["compiler_version"].as_str().unwrap().into());
                }
                let base = Base::open(plan, &mut remote).unwrap();
                assert_eq!(remote.calls, expected);
                let dir = tempfile::tempdir().unwrap();
                let bind = |key: &str| (key.to_owned(), "A.lean".into(), Value::Null);
                let mut modules = Modules::from([
                    ("A".into(), bind("changed")),
                    ("C".into(), bind(&"c".repeat(64))),
                ]);
                let mut reader = None;
                assert!(base
                    .restore_selected(dir.path(), true, modules.clone(), &mut remote, &mut reader)
                    .unwrap()
                    .is_empty());
                assert!(!dir.path().join(".lake").exists());
                assert_eq!(remote.calls, expected);
                modules.insert("B".into(), bind(&"c".repeat(64)));
                modules.insert("A".into(), bind(&"c".repeat(64)));
                let err = base
                    .restore_selected(dir.path(), true, modules, &mut remote, &mut reader)
                    .unwrap_err();
                assert_eq!(err.to_string(), "download failed");
                expected.push("Z.tar.gz-report".into());
                assert_eq!(remote.calls, expected);
                assert_eq!(fs::read_dir(dir.path().join(".lake")).unwrap().count(), 0);
            }
            for case in [
                "compiler",
                "null",
                "owner",
                "coverage",
                "version",
                "duplicate",
            ] {
                let (plan, mut r) = fixture(true);
                match case {
                    "compiler" => r.compiler["mathlib"] = json!("different"),
                    "null" => r.compiler["targets"]["B"]["compiler_input"] = Value::Null,
                    "owner" => r.report["targets"]["A"]["shard"] = json!("Y"),
                    "coverage" => {
                        r.report["shards"].as_object_mut().unwrap().remove("Z");
                    }
                    "version" => {
                        r.report["compiler_version"] =
                            json!(format!("lean-modules-{}", "b".repeat(40)))
                    }
                    "duplicate" => r.compiler["shards"]["Z"]["members"] = json!(["A", "B"]),
                    _ => unreachable!(),
                }
                assert!(Base::open(plan, &mut r).is_err(), "{case}");
                assert!(r.calls.len() <= 2);
            }
        }
    }
}
