//! Restore one authenticated base Release shard for the final Report worker.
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
    use crate::{inputs, report_shard, report_source, report_trace};
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env, fs,
        io::{self, BufRead, Write},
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
        modules: BTreeMap<String, (String, String, Value)>,
    }

    #[derive(Deserialize)]
    struct Descriptor {
        artifact_kind: String,
        members: Vec<String>,
        fingerprint: String,
        bytes: u64,
        sha256: String,
    }

    impl Request {
        fn install(self, root: &Path, reader: &mut Option<report_trace::Reader>) -> Result<Value> {
            let Self {
                archive,
                descriptor: row,
                mathlib,
                keys,
                modules,
            } = self;
            let wanted: Vec<_> = modules.keys().collect();
            if !super::admitted(
                env::var("INPUT_OPERATION").as_deref() == Ok("finalize-lane"),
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
            let request = json!([
                archive,
                row.bytes,
                row.sha256,
                row.fingerprint,
                row.members,
                wanted,
                stage
            ]);
            let (mut groups, _, order) = report_shard::extract(request, Names::new(), true)?;
            let directory = stage.join("lean-inspector/modules");
            let inspect = |i: usize| -> Result<_> {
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
                    report_shard::Install::Final,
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

    pub(crate) fn run() -> Result<()> {
        let root = env::current_dir()?;
        let mut reader = None;
        let mut output = io::stdout().lock();
        for line in io::stdin().lock().lines() {
            let request: Request = serde_json::from_str(&line?)?;
            let restored = request.install(&root, &mut reader)?;
            writeln!(output, "{restored}")?;
            output.flush()?;
        }
        Ok(())
    }
}
