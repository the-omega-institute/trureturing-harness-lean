use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (regular && size > 0 && size <= 134217728),
))]
pub fn report_manifest(regular: bool, size: u64) -> bool {
    regular && size > 0 && size <= 134217728
}

type Names = BTreeSet<String>;

// The filesystem reader observes every file in the original order before
// allowing any write. Only a missing path can contribute a new link.
enum LocalFile {
    Missing(String),
    Occupied,
    Trace,
    Compared(bool),
}

type Member = (String, Vec<LocalFile>);

struct Installation {
    restored: Names,
    install: Names,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn compatible(files: Seq<LocalFile>, invalid: bool) -> bool {
        !files.contains(LocalFile::Occupied) && !files.contains(LocalFile::Compared(false))
            && !(invalid && files.contains(LocalFile::Trace))
    }

    spec fn absent(files: Seq<LocalFile>) -> Set<String>
        decreases files.len(),
    {
        if files.len() == 0 { Set::empty() }
        else {
            let rest = absent(files.drop_last());
            match files.last() {
                LocalFile::Missing(path) => rest.insert(path),
                _ => rest,
            }
        }
    }

    spec fn planned(rows: Seq<Member>, end: nat, invalid: Set<String>) -> (Set<String>, Set<String>)
        recommends end <= rows.len()
        decreases end,
    {
        if end == 0 { (Set::empty(), Set::empty()) }
        else {
            let prior = planned(rows, (end - 1) as nat, invalid);
            let (name, files) = rows[end - 1];
            if compatible(files@, invalid.contains(name)) {
                (prior.0.insert(name), prior.1.union(absent(files@)))
            } else { prior }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == compatible(files@, invalid),
))]
fn compatible_files(files: &[LocalFile], invalid: bool) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= files.len(),
            forall|j: int| 0 <= j < i ==> {
                let file = #[trigger] files@[j];
                file != LocalFile::Occupied && file != LocalFile::Compared(false)
                    && (!invalid || file != LocalFile::Trace)
            },
        decreases files.len() - i,
    ))]
    while i < files.len() {
        match &files[i] {
            LocalFile::Occupied | LocalFile::Compared(false) => return false,
            LocalFile::Trace if invalid => return false,
            _ => {}
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<String>(), invalid@.finite(),
    ensures result.install@.finite(),
        (result.restored@, result.install@) == planned(rows@, rows.len() as nat, invalid@),
))]
fn installation_plan(rows: Vec<Member>, invalid: &Names) -> Installation {
    let mut plan = Installation {
        restored: Names::new(),
        install: Names::new(),
    };
    let mut inputs = rows.into_iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<String>(), invalid@.finite(),
            plan.install@.finite(), inputs@.1 == rows@, 0 <= inputs@.0 <= rows.len(),
            (plan.restored@, plan.install@) == planned(rows@, inputs@.0 as nat, invalid@),
        decreases rows.len() - inputs@.0,
    ))]
    loop {
        let Some((name, files)) = inputs.next() else {
            return plan;
        };
        if compatible_files(&files, invalid.contains(&name)) {
            plan.restored.insert(name);
            plan.include_missing(files);
        }
    }
}

impl Installation {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires obeys_cmp::<String>(), old(self).install@.finite(),
        ensures self.install@.finite(), self.restored@ == old(self).restored@,
            self.install@ == old(self).install@.union(absent(files@)),
    ))]
    fn include_missing(&mut self, files: Vec<LocalFile>) {
        let mut pending = files;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                obeys_cmp::<String>(),
                self.install@.finite(), self.restored@ == old(self).restored@,
                self.install@.union(absent(pending@)) == old(self).install@.union(absent(files@)),
            decreases pending.len(),
        ))]
        while !pending.is_empty() {
            if let LocalFile::Missing(path) = pending.pop().unwrap() {
                self.install.insert(path);
            }
        }
    }

    // Return success only after the entire write has committed.
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires self.install@.finite(), !self.install@.is_empty() ==> write.requires((self.install,)),
        ensures match result {
            Ok(names) => names@ == self.restored@ &&
                (self.install@.is_empty() || write.ensures((self.install,), Ok(()))),
            Err(e) => !self.install@.is_empty() && write.ensures((self.install,), Err(e)),
        },
    ))]
    fn commit<E, F: FnOnce(Names) -> Result<(), E>>(self, write: F) -> Result<Names, E> {
        if !self.install.is_empty() {
            write(self.install)?;
        }
        Ok(self.restored)
    }
}

// A checkpoint after the last journaled link is the commit decision.
// Previously masked or ignored signals belong to the caller.
struct InstallSignal {
    blocked: bool,
    ignored: bool,
    pending: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == ((!interrupt.pending || interrupt.blocked || interrupt.ignored)
        && (!terminate.pending || terminate.blocked || terminate.ignored)),
))]
fn install_allowed(interrupt: InstallSignal, terminate: InstallSignal) -> bool {
    !(interrupt.pending && !interrupt.blocked && !interrupt.ignored
        || terminate.pending && !terminate.blocked && !terminate.ignored)
}

// The path formatter supplies four distinct names. Manifest order is free,
// but a repeated path must never replace one of the required files.
struct MemberPaths<K> {
    archive: K,
    hash: K,
    trace: K,
    facts: K,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<K> MemberPaths<K> {
        spec fn expected(&self, facts: bool) -> Set<K> {
            let base = set![self.archive, self.hash, self.trace];
            if facts { base.insert(self.facts) } else { base }
        }

        spec fn distinct(&self) -> bool {
            self.expected(false).len() == 3 && self.expected(true).len() == 4
        }
    }
}

impl<K: Ord> MemberPaths<K> {
    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires obeys_cmp::<K>(),
        ensures ok@ == self.expected(false),
    ))]
    fn triplet(self) -> BTreeSet<K> {
        let mut paths = BTreeSet::new();
        paths.insert(self.archive);
        paths.insert(self.hash);
        paths.insert(self.trace);
        paths
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires obeys_cmp::<K>(), self.distinct(), files@.finite(),
        ensures ok == (files@ == self.expected(files@.contains(self.facts))),
    ))]
    fn installable(&self, files: &BTreeSet<K>) -> bool {
        let facts = files.contains(&self.facts);
        let ok = files.len() == if facts { 4 } else { 3 }
            && files.contains(&self.archive)
            && files.contains(&self.hash)
            && files.contains(&self.trace);
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                let expected = self.expected(facts);
                assert(expected.subset_of(files@));
                vstd::set_lib::lemma_subset_equality(expected, files@);
            }
        }
        ok
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires obeys_cmp::<K>(), self.distinct(),
        ensures
            result.is_some() == (listed@.len() == self.expected(facts).len()
                && listed@.to_set() == self.expected(facts)),
            result.is_some() ==> result.unwrap()@ == self.expected(facts),
    ))]
    fn checked(&self, listed: Vec<K>, facts: bool) -> Option<BTreeSet<K>> {
        if listed.len() != if facts { 4 } else { 3 } {
            return None;
        }
        let mut pending = listed;
        let mut files = BTreeSet::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                obeys_cmp::<K>(), self.distinct(), files@.finite(),
                listed@.len() == self.expected(facts).len(),
                pending@.to_set().union(files@) == listed@.to_set(),
            decreases pending.len(),
        ))]
        while !pending.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(pending@ =~= pending@.drop_last().push(pending@.last()));
                assert(pending@.to_set() =~= pending@.drop_last().to_set().insert(pending@.last()));
            }
            files.insert(pending.pop().unwrap());
            #[cfg(verus_keep_ghost)]
            proof! { assert(pending@.to_set().union(files@) =~= listed@.to_set()); }
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(files@ =~= listed@.to_set()); }
        if self.installable(&files) && files.contains(&self.facts) == facts {
            Some(files)
        } else {
            None
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{LocalFile, Names};
    use crate::{inputs, policy};
    use flate2::read::GzDecoder;
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;
    use std::error::Error;
    use std::fs::{self, File, OpenOptions, Permissions};
    use std::io::{self, Read, Seek, Write};
    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
    use std::path::{Path, PathBuf};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Request = (PathBuf, u64, String, String, Names, Names, PathBuf);

    // Decode exactly the bytes that were hashed, even if the download is replaced.
    pub(crate) fn snapshot(
        path: &Path,
        length: u64,
        digest: &str,
        fingerprint: &str,
    ) -> Result<File> {
        let source = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(path)?;
        let stat = source.metadata()?;
        if !stat.is_file() || stat.len() != length {
            return Err("invalid report address".into());
        }
        let mut data = tempfile::tempfile()?;
        check_archive(source, &mut data, length, digest, Some(fingerprint))?;
        data.rewind()?;
        Ok(data)
    }

    pub(crate) fn check_archive(
        mut source: impl Read,
        mut data: impl Write,
        length: u64,
        digest: &str,
        // Combined archives predate the Report-only FNAME contract.
        fingerprint: Option<&str>,
    ) -> Result<()> {
        if length < 75 || !policy::report_digest(digest.as_bytes()) {
            return Err("invalid report address".into());
        }
        let mut header = [0; 75];
        source.read_exact(&mut header)?;
        if fingerprint.is_some_and(|fp| !policy::report_header(&header, fp.as_bytes())) {
            return Err("wrong report fingerprint".into());
        }
        let mut hash = Sha256::new();
        hash.update(header);
        data.write_all(&header)?;
        let mut buf = [0; 65536];
        let mut remaining = length - 75;
        while remaining > 0 {
            let chunk = remaining.min(buf.len() as u64) as usize;
            source.read_exact(&mut buf[..chunk])?;
            hash.update(&buf[..chunk]);
            data.write_all(&buf[..chunk])?;
            remaining -= chunk as u64;
        }
        if source.read(&mut buf)? != 0 || format!("{:x}", hash.finalize()) != digest {
            return Err("wrong report length or digest".into());
        }
        Ok(())
    }

    pub(crate) fn report_outputs(name: &str) -> Names {
        member_paths(name).triplet()
    }

    fn member_paths(name: &str) -> super::MemberPaths<String> {
        let archive = format!("lean-inspector/modules/{name}.zip");
        super::MemberPaths {
            hash: format!("{archive}.hash"),
            trace: format!("{archive}.trace"),
            archive,
            facts: format!("lean-inspector/report-facts/{name}.json.gz"),
        }
    }

    fn paths(name: &str, row: &Value) -> Result<Names> {
        if !inputs::report_name(name)
            || row.get("report") != Some(&json!(true))
            || !row["build"].is_string()
            || row.get("plugin_input").is_some_and(|v| v != false)
            || row.get("extra_builds").is_some_and(|v| v != &json!([]))
        {
            return Err("invalid report member".into());
        }
        let facts = match row.get("report_facts") {
            None => false,
            Some(Value::Bool(true)) => true,
            Some(_) => return Err("invalid report facts".into()),
        };
        let listed: Vec<String> = serde_json::from_value(row["paths"].clone())?;
        member_paths(name)
            .checked(listed, facts)
            .ok_or_else(|| "report paths differ from manifest".into())
    }

    // The final worker validates members in wire order. Preserve that order
    // during the authenticated read, independently of the sorted index.
    struct Manifest {
        rows: BTreeMap<String, Value>,
        order: Vec<String>,
    }

    impl<'de> serde::Deserialize<'de> for Manifest {
        fn deserialize<D: serde::Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
            struct Rows;
            impl<'de> serde::de::Visitor<'de> for Rows {
                type Value = Manifest;
                fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                    f.write_str("a Report member map")
                }
                fn visit_map<M: serde::de::MapAccess<'de>>(
                    self,
                    mut map: M,
                ) -> std::result::Result<Manifest, M::Error> {
                    let mut rows = BTreeMap::new();
                    let mut order = Vec::new();
                    while let Some((name, row)) = map.next_entry::<String, Value>()? {
                        // Match JSON object replacement without moving the first key.
                        if rows.insert(name.clone(), row).is_none() {
                            order.push(name);
                        }
                    }
                    Ok(Manifest { rows, order })
                }
            }
            d.deserialize_map(Rows)
        }
    }

    fn manifest<R: Read>(entries: &mut tar::Entries<'_, GzDecoder<R>>) -> Result<Manifest> {
        let header = entries.next().ok_or("missing report manifest")??;
        if header.path_bytes().as_ref() != b"shard-members.json"
            || !super::report_manifest(header.header().entry_type().is_file(), header.size())
        {
            return Err("invalid report manifest".into());
        }
        Ok(serde_json::from_reader(io::BufReader::new(header))?)
    }

    // A physical owner can split a group. This first read only discovers its
    // member set. The full snapshot must match that set and its input key.
    pub fn members(request: Value) -> Result<Value> {
        let path: PathBuf = serde_json::from_value(request)?;
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(path)?;
        if !file.metadata()?.is_file() {
            return Err("invalid report file".into());
        }
        let mut archive = tar::Archive::new(GzDecoder::new(file));
        let rows = manifest(&mut archive.entries()?)?.rows;
        if rows.is_empty() || !rows.keys().all(|n| inputs::report_name(n)) {
            return Err("invalid report members".into());
        }
        Ok(json!(rows.into_keys().collect::<Names>()))
    }

    fn same_bytes(left: &Path, right: &Path) -> Result<bool> {
        let mut a = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(left)?;
        let mut b = File::open(right)?;
        if !a.metadata()?.is_file() || a.metadata()?.len() != b.metadata()?.len() {
            return Ok(false);
        }
        let mut live = [0; 65536];
        let mut staged = [0; 65536];
        loop {
            let n = a.read(&mut live)?;
            if n == 0 {
                return Ok(b.read(&mut staged)? == 0);
            }
            b.read_exact(&mut staged[..n])?;
            if live[..n] != staged[..n] {
                return Ok(false);
            }
        }
    }

    // Both archive readers are single-threaded. Defer delivery on this thread
    // through mkdir/link, journal updates and any rollback. Never consume a signal.
    pub(crate) struct InstallMask(libc::sigset_t);

    impl InstallMask {
        pub(crate) fn block() -> io::Result<Self> {
            // SAFETY: initialized sets, valid POSIX signals, separate old mask.
            unsafe {
                let mut set = std::mem::zeroed();
                let mut old = std::mem::zeroed();
                if libc::sigemptyset(&mut set) != 0
                    || libc::sigaddset(&mut set, libc::SIGINT) != 0
                    || libc::sigaddset(&mut set, libc::SIGTERM) != 0
                {
                    return Err(io::Error::last_os_error());
                }
                let code = libc::pthread_sigmask(libc::SIG_BLOCK, &set, &mut old);
                if code != 0 {
                    return Err(io::Error::from_raw_os_error(code));
                }
                Ok(Self(old))
            }
        }

        pub(crate) fn restore_in_child(&self, command: &mut std::process::Command) {
            use std::os::unix::process::CommandExt;
            let previous = self.0;
            // SAFETY: the child restores its inherited signal mask with
            // an async-signal-safe call, without touching the parent.
            unsafe {
                command.pre_exec(move || {
                    if libc::sigprocmask(libc::SIG_SETMASK, &previous, std::ptr::null_mut()) != 0 {
                        return Err(io::Error::last_os_error());
                    }
                    Ok(())
                });
            }
        }

        pub(crate) fn check(&self) -> io::Result<()> {
            // SAFETY: query only. A blocked, ignored signal may still be pending.
            let allowed = unsafe {
                let mut pending = std::mem::zeroed();
                if libc::sigpending(&mut pending) != 0 {
                    return Err(io::Error::last_os_error());
                }
                let state = |signal| -> io::Result<super::InstallSignal> {
                    let blocked = libc::sigismember(&self.0, signal) != 0;
                    let pending = libc::sigismember(&pending, signal) != 0;
                    let mut action: libc::sigaction = std::mem::zeroed();
                    if pending && libc::sigaction(signal, std::ptr::null(), &mut action) != 0 {
                        return Err(io::Error::last_os_error());
                    }
                    Ok(super::InstallSignal {
                        blocked,
                        ignored: action.sa_sigaction == libc::SIG_IGN,
                        pending,
                    })
                };
                super::install_allowed(state(libc::SIGINT)?, state(libc::SIGTERM)?)
            };
            if allowed {
                Ok(())
            } else {
                Err(io::ErrorKind::Interrupted.into())
            }
        }
    }

    impl Drop for InstallMask {
        fn drop(&mut self) {
            // SAFETY: restore on the installing thread, after commit or rollback.
            // Do not let a long-lived reader acknowledge with a broken mask.
            let code =
                unsafe { libc::pthread_sigmask(libc::SIG_SETMASK, &self.0, std::ptr::null_mut()) };
            assert_eq!(code, 0, "could not restore report installer signal mask");
        }
    }

    type Inventory = BTreeMap<String, Names>;

    pub fn conflicts(request: Value, apply: bool) -> Result<Value> {
        let (root, stage, groups, invalid): (PathBuf, PathBuf, Inventory, Names) =
            serde_json::from_value(request)?;
        let mode = if apply {
            Install::Apply
        } else {
            Install::Inspect
        };
        install_groups(&root, &stage, groups, &invalid, mode)
    }

    pub(crate) enum Install<'a> {
        Inspect,
        Apply,
        Final(&'a InstallMask),
    }

    pub(crate) fn install_groups(
        root: &Path,
        stage: &Path,
        groups: impl IntoIterator<Item = (String, Names)>,
        invalid: &Names,
        mode: Install<'_>,
    ) -> Result<Value> {
        let apply = !matches!(mode, Install::Inspect);
        let groups = groups.into_iter();
        let mut rows = Vec::with_capacity(groups.size_hint().0);
        for (name, files) in groups {
            if !inputs::report_name(&name) {
                return Err("invalid report module".into());
            }
            if apply && !member_paths(&name).installable(&files) {
                return Err("unexpected installation path".into());
            }
            let mut observations = Vec::with_capacity(files.len());
            for file in files {
                let relative = Path::new(&file);
                if relative
                    .components()
                    .any(|c| !matches!(c, std::path::Component::Normal(_)))
                {
                    return Err("invalid report path".into());
                }
                let unsafe_path = |reason: &'static str| -> Box<dyn Error> {
                    if matches!(mode, Install::Final(_)) {
                        format!("unsafe local compiler artifact: {file}").into()
                    } else {
                        reason.into()
                    }
                };
                let mut parent = root.to_owned();
                if parent.is_symlink() {
                    return Err(unsafe_path("unsafe report directory"));
                }
                for component in relative.parent().into_iter().flat_map(Path::components) {
                    parent.push(component);
                    if parent.is_symlink() {
                        return Err(unsafe_path("unsafe report directory"));
                    }
                }
                let live = root.join(relative);
                observations.push(match fs::symlink_metadata(&live) {
                    Err(e) if e.kind() == io::ErrorKind::NotFound => LocalFile::Missing(file),
                    Err(e) => return Err(e.into()),
                    Ok(m) if m.is_symlink() => return Err(unsafe_path("unsafe local report")),
                    Ok(m) if !m.is_file() => LocalFile::Occupied,
                    Ok(_) if file.ends_with(".trace") => LocalFile::Trace,
                    Ok(_) => LocalFile::Compared(same_bytes(&live, &stage.join(relative))?),
                });
            }
            rows.push((name, observations));
        }
        let plan = super::installation_plan(rows, invalid);
        if !apply {
            return Ok(json!([plan.restored, plan.install]));
        }
        let restored = plan.commit(|install| {
            // The final lane already owns a mask covering extraction and
            // Lake verification. Nesting here would hide a pending signal.
            let owned;
            let mask = if let Install::Final(mask) = mode {
                mask
            } else {
                owned = InstallMask::block()?;
                &owned
            };
            mask.check()?;
            crate::scoped_install::install(root, stage, &install, || {
                #[cfg(test)]
                if let Some(inject) = AFTER_LINK.get() {
                    inject();
                }
                mask.check()
            })
        })?;
        Ok(json!(restored))
    }

    pub fn verify(request: Value, projections: bool) -> Result<Value> {
        let (request, candidates): (Value, Names) = if projections {
            serde_json::from_value(request)?
        } else {
            (request, Names::new())
        };
        let (path, length, digest, key, indexed, wanted, stage): Request =
            serde_json::from_value(request)?;
        let (members, proofs, _) =
            extract(indexed, wanted, &stage, candidates, false, None, || {
                snapshot(&path, length, &digest, &key)
            })?;
        Ok(json!({"members":members,"proofs":proofs}))
    }

    pub(crate) struct Combined<'a> {
        pub(crate) descriptor: &'a Value,
        pub(crate) provenance: fn(&Value, &Value) -> Result<()>,
        pub(crate) paths: fn(&str, &Value, bool) -> Result<Names>,
    }

    pub(crate) fn extract<R: Read>(
        indexed: Names,
        wanted: Names,
        stage: &Path,
        candidates: Names,
        wire_order: bool,
        combined: Option<Combined<'_>>,
        open: impl FnOnce() -> Result<R>,
    ) -> Result<(Inventory, BTreeMap<String, Value>, Vec<String>)> {
        if wanted.is_empty() || !wanted.is_subset(&indexed) || !candidates.is_subset(&wanted) {
            return Err("invalid requested reports".into());
        }
        let data = open()?;
        let mut archive = tar::Archive::new(GzDecoder::new(data));
        let mut entries = archive.entries()?;
        let Manifest { rows, mut order } = manifest(&mut entries)?;
        if !rows.keys().eq(indexed.iter()) {
            return Err("manifest differs from index".into());
        }
        if let Some(history) = &combined {
            let first = rows.first_key_value().ok_or("empty combined archive")?.1;
            (history.provenance)(history.descriptor, first)?;
        }
        let mut all = BTreeMap::new();
        let mut selected = BTreeMap::new();
        let mut proofs = BTreeMap::new();
        // Existing readers check rows in sorted order. The final worker
        // must report the first malformed row in the original manifest.
        if !wire_order {
            order.sort_unstable();
        }
        for name in &order {
            let row = &rows[name];
            let keep = wanted.contains(name);
            let files = if let Some(history) = &combined {
                (history.paths)(name, row, keep)?
            } else {
                paths(name, row)?
            };
            // Validate every compiler path and account for its archive entry,
            // but never extract it into a Report worker's staging directory.
            let report = (keep && combined.is_some()).then(|| report_outputs(name));
            for file in &files {
                let stage_file = keep && report.as_ref().is_none_or(|paths| paths.contains(file));
                if all.insert(file.clone(), stage_file).is_some() {
                    return Err("duplicate report file".into());
                }
            }
            if keep {
                if report
                    .as_ref()
                    .is_some_and(|paths| !paths.is_subset(&files))
                {
                    return Err("incomplete combined Report".into());
                }
                let files = report.unwrap_or(files);
                if let Some(classification) = row.get("classification") {
                    proofs.insert(name.clone(), classification.clone());
                }
                if policy::exact_report(keep, candidates.contains(name)) {
                    selected.insert(name.clone(), files);
                }
            }
        }
        // This fresh directory belongs to the caller's private staging area.
        // Member paths are matched against generated paths before any write.
        fs::create_dir(stage)?;
        for entry in entries {
            let mut entry = entry?;
            let relative = String::from_utf8(entry.path_bytes().into_owned())?;
            let keep = all.remove(&relative).ok_or("unlisted report member")?;
            if !entry.header().entry_type().is_file() {
                return Err("invalid report member type".into());
            }
            if keep {
                let target = stage.join(relative);
                fs::create_dir_all(target.parent().unwrap())?;
                let mut file = File::create_new(target)?;
                if io::copy(&mut entry, &mut file)? != entry.size() {
                    return Err("truncated report member".into());
                }
                file.set_permissions(Permissions::from_mode(entry.header().mode()? & 0o777))?;
            }
        }
        if !all.is_empty() {
            return Err("missing report files".into());
        }
        io::copy(&mut archive.into_inner(), &mut io::sink())?;
        order.retain(|name| selected.contains_key(name));
        Ok((selected, proofs, order))
    }

    pub fn project(request: Value) -> Result<Value> {
        use rustix::fs::{
            mkdirat, open, openat, renameat, statat, unlinkat, AtFlags, FileType, Mode, OFlags,
        };
        use rustix::io::Errno;
        let (stage, live, names, proofs): (PathBuf, PathBuf, Names, BTreeMap<String, Value>) =
            serde_json::from_value(request)?;
        if !stage.is_absolute()
            || !live.is_absolute()
            || !names
                .iter()
                .chain(proofs.keys())
                .all(|n| inputs::report_name(n))
        {
            return Err("invalid report candidate request".into());
        }
        let directory = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::DIRECTORY | OFlags::CLOEXEC;
        let child = |parent: &File, name: &str| -> Result<File> {
            match mkdirat(parent, name, Mode::from_raw_mode(0o777)) {
                Ok(()) | Err(Errno::EXIST) => {}
                Err(e) => return Err(e.into()),
            }
            Ok(openat(parent, name, directory, Mode::empty())?.into())
        };
        let staging = open(&stage, directory, Mode::empty())?;
        let src = openat(&staging, "lean-inspector", directory, Mode::empty())?;
        let modules = openat(&src, "modules", directory, Mode::empty())?;
        for name in &names {
            for suffix in [".zip", ".zip.hash", ".zip.trace"] {
                let stat = statat(
                    &modules,
                    format!("{name}{suffix}"),
                    AtFlags::SYMLINK_NOFOLLOW,
                )?;
                if FileType::from_raw_mode(stat.st_mode) != FileType::RegularFile {
                    return Err("unsafe candidate file".into());
                }
            }
        }
        let parent: File = open(
            live.parent().ok_or("missing destination parent")?,
            directory,
            Mode::empty(),
        )?
        .into();
        let root = child(
            &parent,
            live.file_name()
                .and_then(|p| p.to_str())
                .ok_or("invalid destination")?,
        )?;
        let inspector = child(&root, "lean-inspector")?;
        let area = child(&inspector, "report-candidates")?;
        let lock: File = openat(
            &inspector,
            "report-candidates.lock",
            OFlags::WRONLY | OFlags::CREATE | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::from_raw_mode(0o600),
        )?
        .into();
        if !lock.metadata()?.is_file() {
            return Err("unsafe candidate lock".into());
        }
        lock.lock()?;
        for name in &names {
            // Readers hold a shared lock. A missing ZIP signals an interrupted update.
            match unlinkat(&area, format!("{name}.zip"), AtFlags::empty()) {
                Ok(()) | Err(Errno::NOENT) => {}
                Err(e) => return Err(e.into()),
            }
            for suffix in [".zip.trace", ".zip.hash", ".zip"] {
                let file = format!("{name}{suffix}");
                renameat(&modules, file.as_str(), &area, file.as_str())?;
            }
        }
        for (name, proof) in proofs {
            let file = format!("{name}.classification.json");
            let mut temp: File = openat(
                &staging,
                file.as_str(),
                OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::CLOEXEC,
                Mode::from_raw_mode(0o666),
            )?
            .into();
            serde_json::to_writer(&mut temp, &proof)?;
            renameat(&staging, file.as_str(), &area, file.as_str())?;
        }
        Ok(json!(true))
    }

    #[test]
    fn restore_only_complete_members() {
        let tmp = tempfile::tempdir().unwrap();
        let live = tmp.path().join("live");
        let stage = tmp.path().join("stage");
        let mut groups = Inventory::new();
        for name in ["A", "B", "C", "D", "E", "F"] {
            let p = member_paths(name);
            let mut files = Names::from([p.archive, p.hash, p.trace]);
            if name == "F" {
                files.insert(p.facts);
            }
            for file in &files {
                fs::create_dir_all(stage.join(file).parent().unwrap()).unwrap();
                fs::write(stage.join(file), name).unwrap();
            }
            groups.insert(name.to_owned(), files);
        }
        let a = member_paths("A");
        let b = member_paths("B");
        let c = member_paths("C");
        let e = member_paths("E");
        let f = member_paths("F");
        fs::create_dir_all(live.join(&a.hash).parent().unwrap()).unwrap();
        // A's ZIP is missing, but its later conflicting hash vetoes the whole member.
        fs::write(live.join(&a.hash), "other").unwrap();
        fs::create_dir(live.join(&b.archive)).unwrap();
        fs::write(live.join(&c.trace), "C").unwrap();
        for file in &groups["D"] {
            fs::write(live.join(file), "D").unwrap();
        }
        fs::write(live.join(&e.archive), "E").unwrap();
        let request = json!([live, stage, groups, ["C", "E"]]);
        let accepted = json!(["D", "E", "F"]);
        let mut missing = groups["F"].clone();
        missing.extend([e.hash.clone(), e.trace.clone()]);
        // E's trace is absent. Only C has an existing invalid trace.
        assert_eq!(
            conflicts(request.clone(), false).unwrap(),
            json!([accepted, missing])
        );
        assert!(!live.join(&e.hash).exists());

        // A conflict must not hide a later I/O error.
        std::os::unix::fs::symlink("absent", live.join(&a.trace)).unwrap();
        assert_eq!(
            conflicts(request.clone(), true).unwrap_err().to_string(),
            "unsafe local report"
        );
        fs::remove_file(live.join(&a.trace)).unwrap();

        // The last staged file is absent. Earlier links must not survive.
        fs::remove_file(stage.join(&f.facts)).unwrap();
        let error = conflicts(request.clone(), true).unwrap_err();
        assert_eq!(
            error.downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::NotFound
        );
        assert!(missing.iter().all(|p| !live.join(p).exists()));
        fs::write(stage.join(&f.facts), "F").unwrap();
        assert_eq!(conflicts(request.clone(), true).unwrap(), accepted);
        for file in &missing {
            assert!(same_bytes(&live.join(file), &stage.join(file)).unwrap());
        }
        assert!(!live.join(&a.archive).exists() && !live.join(&a.trace).exists());
        assert!(!live.join(&b.hash).exists() && !live.join(&c.archive).exists());
        assert_eq!(fs::read(live.join(&a.hash)).unwrap(), b"other");
        assert_eq!(
            conflicts(json!([live, stage, groups, ["C"]]), false).unwrap(),
            json!([accepted, []])
        );
        assert!(super::installation_plan(Vec::new(), &Names::new())
            .commit::<(), _>(|_| panic!("empty installation attempted a write"))
            .unwrap()
            .is_empty());
    }

    // Only the selected child process installs this hook. Exercise the real
    // report-install path without racing an observer against filesystem writes.
    #[cfg(test)]
    pub(crate) static AFTER_LINK: std::sync::OnceLock<Box<dyn Fn() + Send + Sync>> =
        std::sync::OnceLock::new();

    #[test]
    fn interrupted_install() {
        use std::os::unix::process::ExitStatusExt;
        use std::process::Command;

        const CASE: &str = "REPORT_INSTALL_SIGNAL_CASE";
        let paths = member_paths("A");
        let files = [paths.archive, paths.hash, paths.trace];
        let request = |live: &Path, stage: &Path| json!([live, stage, {"A": files}, []]);

        if let Ok(case) = std::env::var(CASE) {
            // Target this thread, not the test harness, and only set process
            // dispositions in the isolated child.
            let signal = if case == "first" {
                libc::SIGINT
            } else {
                libc::SIGTERM
            };
            let collision = case == "collision";
            let blocked = case == "blocked" || collision;
            let ignored = case == "ignored";
            unsafe {
                let disposition = if ignored {
                    libc::SIG_IGN
                } else {
                    libc::SIG_DFL
                };
                assert_ne!(libc::signal(signal, disposition), libc::SIG_ERR);
                let mut set = std::mem::zeroed();
                assert_eq!(libc::sigemptyset(&mut set), 0);
                assert_eq!(libc::sigaddset(&mut set, signal), 0);
                let mode = if blocked {
                    libc::SIG_BLOCK
                } else {
                    libc::SIG_UNBLOCK
                };
                assert_eq!(libc::pthread_sigmask(mode, &set, std::ptr::null_mut()), 0);
            }
            let [archive, hash, trace] = files.each_ref().map(|p| Path::new("live").join(p));
            let trigger = match case.as_str() {
                "first" => archive.clone(),
                "collision" => hash,
                _ => trace.clone(),
            };
            assert!(AFTER_LINK
                .set(Box::new(move || {
                    if trigger.exists() {
                        if case == "replace" {
                            fs::remove_file(&archive).unwrap();
                            fs::write(&archive, b"replacement").unwrap();
                        }
                        if collision {
                            fs::write(&trace, b"concurrent writer").unwrap();
                        }
                        fs::write("injected", []).unwrap();
                        assert_eq!(unsafe { libc::raise(signal) }, 0);
                    }
                }))
                .is_ok());
            let result = conflicts(request(Path::new("live"), Path::new("stage")), true);
            assert!(blocked || ignored, "lost signal");
            if collision {
                assert_eq!(
                    result
                        .unwrap_err()
                        .downcast_ref::<io::Error>()
                        .unwrap()
                        .kind(),
                    io::ErrorKind::AlreadyExists
                );
            } else {
                assert_eq!(result.unwrap(), json!(["A"]));
            }
            unsafe {
                let mut current = std::mem::zeroed();
                assert_eq!(
                    libc::pthread_sigmask(libc::SIG_BLOCK, std::ptr::null(), &mut current),
                    0
                );
                assert_eq!(libc::sigismember(&current, signal) != 0, blocked);
                if blocked {
                    assert_eq!(libc::sigpending(&mut current), 0);
                    assert_ne!(libc::sigismember(&current, signal), 0);
                }
            }
            return;
        }

        for case in [
            "first",
            "last",
            "replace",
            "collision",
            "blocked",
            "ignored",
        ] {
            let dir = tempfile::tempdir().unwrap();
            let live = dir.path().join("live");
            let stage = dir.path().join("stage");
            fs::create_dir(&live).unwrap();
            fs::write(live.join("old"), b"prior shard").unwrap();
            fs::create_dir_all(stage.join("lean-inspector/modules")).unwrap();
            for file in &files {
                fs::write(stage.join(file), file).unwrap();
            }
            let status = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "report_shard::native::interrupted_install"])
                .env(CASE, case)
                .current_dir(dir.path())
                .status()
                .unwrap();
            assert!(dir.path().join("injected").exists(), "{case}");
            if matches!(case, "first" | "last" | "replace") {
                let expected = if case == "first" {
                    libc::SIGINT
                } else {
                    libc::SIGTERM
                };
                assert_eq!(status.signal(), Some(expected), "{case}");
            } else {
                assert!(status.success(), "{case}");
            }
            let [archive, hash, trace] = files.each_ref().map(|p| live.join(p));
            match case {
                "first" | "last" => assert!(!live.join("lean-inspector").exists()),
                "replace" => {
                    assert_eq!(fs::read(&archive).unwrap(), b"replacement");
                    assert!(!hash.exists() && !trace.exists());
                    fs::remove_file(&archive).unwrap();
                }
                "collision" => {
                    assert_eq!(fs::read(&trace).unwrap(), b"concurrent writer");
                    assert!(!archive.exists() && !hash.exists());
                    fs::remove_file(&trace).unwrap();
                }
                _ => assert!(files.iter().all(|p| live.join(p).is_file())),
            }
            assert_eq!(
                conflicts(request(&live, &stage), true).unwrap(),
                json!(["A"])
            );
            assert_eq!(fs::read(live.join("old")).unwrap(), b"prior shard");
            for file in &files {
                assert_eq!(fs::read(live.join(file)).unwrap(), file.as_bytes());
            }
        }
    }
}
