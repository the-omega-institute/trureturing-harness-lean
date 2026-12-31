//! Restore base Release shards for the final Report worker.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
    if !final_lane || !separate || count == 0 {
        return false;
    }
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

// The 1 GiB budget limits prefetch only. Single or oversized groups are
// still read in full, in the same order, with no following group in flight.
#[cfg(verus_keep_ghost)]
verus! {
    spec fn total(sizes: Seq<u64>, n: nat) -> nat
        decreases n
    {
        if n == 0 {0} else { total(sizes, (n-1) as nat) + sizes[n-1] as nat }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (sizes.len() > 1 && total(sizes@,sizes.len() as nat) <= 1073741824),
))]
fn prefetch(sizes: &[u64]) -> bool {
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
pub(crate) use native::run;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{restore, Failure};
    use crate::report_cache::base::{Publications, Reader};
    use crate::{inputs, report_shard, report_source, report_trace};
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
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
    struct Request<A = PathBuf> {
        archive: A,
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

    impl<A> Request<A> {
        fn validate(&self, final_lane: bool) -> Result<()> {
            let Self {
                descriptor: row,
                mathlib,
                keys,
                modules,
                ..
            } = self;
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

        fn install<R: io::Read>(
            self,
            root: &Path,
            reader: &mut Option<report_trace::Reader>,
            open: impl FnOnce(A, &Descriptor) -> Result<R>,
        ) -> Result<Value> {
            // Keep the mask through staging cleanup and child reaping.
            // Lake may already have replied when a later link is interrupted.
            let mask = report_shard::InstallMask::block()?;
            let result = self.install_masked(root, reader, open, &mask);
            if mask.check().is_err() {
                if let Some(mut stream) = reader.take() {
                    stream.stop();
                }
            }
            result
        }

        fn install_masked<R: io::Read>(
            self,
            root: &Path,
            reader: &mut Option<report_trace::Reader>,
            open: impl FnOnce(A, &Descriptor) -> Result<R>,
            mask: &report_shard::InstallMask,
        ) -> Result<Value> {
            let Self {
                archive,
                descriptor: row,
                modules,
                ..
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
                row.members.iter().cloned().collect(),
                modules.keys().cloned().collect(),
                &stage,
                Names::new(),
                true,
                || open(archive, &row),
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

    #[derive(Deserialize, PartialEq)]
    #[serde(deny_unknown_fields)]
    struct Plan {
        source: String,
        mathlib: String,
        compiler_version: String,
        base_version: String,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Selected {
        plan: Plan,
        modules: Modules,
    }

    #[derive(Deserialize)]
    struct Shard {
        version: String,
        key: String,
        asset: String,
        #[serde(flatten)]
        descriptor: Descriptor,
    }

    // Ownership is checked for the whole paired index. Decode and check
    // physical metadata only when that group reaches its download turn.
    struct Group {
        key: String,
        members: Vec<String>,
        row: Value,
    }

    struct Base {
        plan: Plan,
        mathlib: String,
        targets: BTreeMap<String, (String, String)>,
        shards: BTreeMap<String, Group>,
    }

    impl Base {
        fn open(plan: Plan, remote: &mut impl Publications) -> Result<Self> {
            use crate::report_pair::runtime::{CompilerIndex, Groups, Target};
            if !crate::publication_policy::addressed_tag(
                plan.compiler_version.as_bytes(),
                plan.source.as_bytes(),
                false,
            ) {
                return Err("invalid pinned compiler version".into());
            }
            let current = remote.index(&plan.compiler_version, true)?;
            if current["source"] != plan.source
                || current["mathlib"] != plan.mathlib
                || current["version"] != plan.compiler_version
            {
                return Err("published compiler prerequisite unavailable".into());
            }
            // Drop the current compiler's full JSON tree before opening
            // the Report index. Only an exact same-source base can use it.
            let current = if plan.base_version == format!("{}-report", plan.compiler_version) {
                Some(serde_json::from_value::<CompilerIndex>(current)?)
            } else {
                drop(current);
                None
            };
            let mut report = remote.index(&plan.base_version, false)?;
            let field = |name: &str| report[name].as_str().ok_or("missing base Report identity");
            let paired = field("compiler_version")?;
            let source = field("source")?.to_owned();
            let mathlib = field("mathlib")?.to_owned();
            if field("kind")? != "report"
                || field("version")? != plan.base_version
                || !crate::publication_policy::addressed_tag(
                    plan.base_version.as_bytes(),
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
            let compiler = match current {
                Some(index) if index.version == paired => index,
                Some(_) => return Err("invalid base compiler version".into()),
                None => serde_json::from_value(remote.index(paired, true)?)?,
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
            Ok(Self {
                plan,
                mathlib,
                targets,
                shards,
            })
        }

        fn restore_selected(
            &self,
            root: &Path,
            final_lane: bool,
            mut modules: Modules,
            remote: &mut impl Publications,
            reader: &mut Option<report_trace::Reader>,
        ) -> Result<Names> {
            let rows = modules
                .iter()
                .map(|(name, (key, _, _))| {
                    let previous = self
                        .targets
                        .get(name)
                        .map(|(old, owner)| (old.clone(), owner.clone(), true));
                    (name.clone(), (Some(key.clone()), previous))
                })
                .collect();
            let selected = crate::archives::final_groups(rows);
            if selected.is_empty() {
                return Ok(Names::new());
            }
            let lake = root.join(".lake");
            // The download directory must itself be safe. Check the live
            // destination only at installation, after the download has succeeded.
            if lake.is_symlink() {
                return Err("unsafe restore destination".into());
            }
            fs::create_dir_all(&lake)?;
            let sizes: Vec<_> = selected
                .iter()
                .map(|(name, _)| self.shards[name].row["bytes"].as_u64().unwrap_or(u64::MAX))
                .collect();
            let mut restored = Names::new();
            let prefetch = super::prefetch(&sizes);
            in_order(
                selected,
                prefetch,
                |(name, members)| {
                    let group = &self.shards[&name];
                    let row = Shard::deserialize(&group.row)?;
                    if row.key != group.key
                        || row.asset != group.key
                        || row.descriptor.members != group.members
                    {
                        return Err("Report shard differs from paired compiler release".into());
                    }
                    let keys = group
                        .members
                        .iter()
                        .map(|n| (n.clone(), self.targets[n].0.clone()))
                        .collect();
                    let bindings = members
                        .into_iter()
                        .map(|n| modules.remove_entry(&n).ok_or("missing Report binding"))
                        .collect::<std::result::Result<_, _>>()?;
                    let request = Request {
                        archive: (),
                        descriptor: row.descriptor,
                        mathlib: self.mathlib.clone(),
                        keys,
                        modules: bindings,
                    };
                    request.validate(final_lane)?;
                    // Discard a failed transfer before draining the verified
                    // prefix, even if it filled the disk.
                    let file = tempfile::tempfile_in(&lake)?;
                    remote.shard(
                        &row.version,
                        &row.asset,
                        &row.key,
                        &request.descriptor.sha256,
                        request.descriptor.bytes,
                        &file,
                    )?;
                    let archive = Download::keep(file, request.descriptor.bytes, prefetch)?;
                    Ok((request, archive))
                },
                |(request, archive)| {
                    let installed = match archive {
                        Download::Single(file) => request.install(root, reader, |(), row| {
                            downloaded(file, row.bytes, &row.sha256, &row.fingerprint)
                        })?,
                        Download::Pending(data) => request.install(root, reader, |(), row| {
                            report_shard::check_archive(
                                data.as_slice(),
                                io::sink(),
                                row.bytes,
                                &row.sha256,
                                &row.fingerprint,
                            )?;
                            // Drop this buffer with the decoder, before source
                            // checks, the Lake exchange and the installation.
                            Ok(io::Cursor::new(data))
                        })?,
                    };
                    let names: Names = serde_json::from_value(installed)?;
                    restored.extend(names);
                    Ok(())
                },
            )?;
            Ok(restored)
        }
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
        if !stat.is_file() || stat.nlink() != 0 || stat.len() != length {
            return Err("invalid private Report download".into());
        }
        Ok(())
    }

    // Only the lane's own unlinked download can be decoded in place.
    // A local path still needs a private snapshot to prevent replacement.
    fn downloaded(
        mut file: fs::File,
        length: u64,
        digest: &str,
        fingerprint: &str,
    ) -> Result<fs::File> {
        private_file(&file, length)?;
        file.rewind()?;
        report_shard::check_archive(&mut file, io::sink(), length, digest, fingerprint)?;
        file.rewind()?;
        Ok(file)
    }

    // A later download failure cannot mask an earlier validation failure.
    // Drain only the successfully downloaded prefix before returning it.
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
        for piece in pending {
            install(piece)?;
        }
        result
    }

    #[derive(Deserialize)]
    #[serde(untagged)]
    enum Input {
        Local(Request),
        Selected(Selected),
    }

    struct Lane<R> {
        remote: R,
        base: Base,
    }

    impl<R: Publications> Lane<R> {
        fn open(mut remote: R, plan: Plan) -> Result<Self> {
            let base = Base::open(plan, &mut remote)?;
            Ok(Self { remote, base })
        }
    }

    pub(crate) fn run() -> Result<()> {
        let root = env::current_dir()?;
        let mut reader = None;
        let mut output = io::stdout().lock();
        let mut lane: Option<Lane<Reader>> = None;
        let mut selected_mode = None;
        let final_lane = env::var("INPUT_OPERATION").as_deref() == Ok("finalize-lane");
        for line in io::stdin().lock().lines() {
            let input = serde_json::from_str::<Input>(&line?)?;
            // A local archive must never bypass a lane's pinned base.
            let selected = matches!(input, Input::Selected(_));
            if *selected_mode.get_or_insert(selected) != selected {
                return Err("cannot mix local and selected Report requests".into());
            }
            let restored = match input {
                Input::Local(request) => {
                    request.validate(final_lane)?;
                    request.install(&root, &mut reader, |path, row| {
                        report_shard::snapshot(&path, row.bytes, &row.sha256, &row.fingerprint)
                    })?
                }
                Input::Selected(Selected { plan, modules }) => {
                    if !final_lane {
                        return Err("base Report restoration requires finalize-lane".into());
                    }
                    let active = match &mut lane {
                        Some(active) if active.base.plan != plan => {
                            return Err("final Report plan changed within lane".into())
                        }
                        Some(active) => active,
                        None => lane.insert(Lane::open(Reader::new()?, plan)?),
                    };
                    json!(active.base.restore_selected(
                        &root,
                        final_lane,
                        modules,
                        &mut active.remote,
                        &mut reader
                    )?)
                }
            };
            writeln!(output, "{restored}")?;
            output.flush()?;
        }
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::cell::RefCell;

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
            assert!(downloaded(named.reopen().unwrap(), len, &digest, &key).is_err());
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
            assert!(downloaded(private(), len, &key, &key).is_err());
            assert!(downloaded(private(), len, &digest, &"f".repeat(64)).is_err());
            assert!(downloaded(private(), len - 1, &digest, &key).is_err());
            let file = private();
            let inode = file.metadata().unwrap().ino();
            let mut ready = downloaded(file, len, &digest, &key).unwrap();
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

        struct Source {
            report: Value,
            compiler: Value,
            calls: Vec<String>,
        }

        impl Publications for Source {
            fn index(&mut self, tag: &str, compiler: bool) -> Result<Value> {
                self.calls.push(tag.to_owned());
                if !compiler {
                    return Ok(self.report.clone());
                }
                let mut row = self.compiler.clone();
                row["version"] = json!(tag);
                row["source"] = json!(tag.strip_prefix("lean-modules-").unwrap());
                Ok(row)
            }
            fn shard(
                &mut self,
                version: &str,
                asset: &str,
                key: &str,
                _: &str,
                _: u64,
                _: &fs::File,
            ) -> Result<()> {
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
                base_version: format!("lean-modules-{base}-report"),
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
                },
            )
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
        fn paired_compiler_is_reused_only_for_the_same_version_and_mismatches_are_fatal() {
            for same in [false, true] {
                let (plan, mut remote) = fixture(same);
                let mut expected = vec![plan.compiler_version.clone(), plan.base_version.clone()];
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
