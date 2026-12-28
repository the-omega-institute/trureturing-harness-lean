use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (regular && size > 0 && size <= 134217728),
))]
pub fn report_manifest(regular: bool, size: u64) -> bool {
    regular && size > 0 && size <= 134217728
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (!occupied && !invalid_trace && !different),
))]
pub fn restore_member(occupied: bool, invalid_trace: bool, different: bool) -> bool {
    !occupied && !invalid_trace && !different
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
    use crate::{inputs, policy};
    use flate2::read::GzDecoder;
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::error::Error;
    use std::fs::{self, File, OpenOptions, Permissions};
    use std::io::{self, Read, Seek, Write};
    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
    use std::path::{Path, PathBuf};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Names = BTreeSet<String>;
    type Request = (PathBuf, u64, String, String, Names, Names, PathBuf);

    // Decode exactly the bytes that were hashed, even if the download is replaced.
    fn snapshot(path: &PathBuf, length: u64, digest: &str, fingerprint: &str) -> Result<File> {
        let mut source = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(path)?;
        let stat = source.metadata()?;
        if !stat.is_file()
            || length < 75
            || stat.len() != length
            || !policy::report_digest(digest.as_bytes())
        {
            return Err("invalid report address".into());
        }
        let mut data = tempfile::tempfile()?;
        let mut header = [0; 75];
        source.read_exact(&mut header)?;
        if !policy::report_header(&header, fingerprint.as_bytes()) {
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
        data.rewind()?;
        Ok(data)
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

    fn manifest(
        entries: &mut tar::Entries<'_, GzDecoder<File>>,
    ) -> Result<BTreeMap<String, Value>> {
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
        let rows = manifest(&mut archive.entries()?)?;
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

    type Inventory = BTreeMap<String, Names>;

    pub fn conflicts(request: Value, apply: bool) -> Result<Value> {
        let (root, stage, groups, invalid): (PathBuf, PathBuf, Inventory, Names) =
            serde_json::from_value(request)?;
        let mut restored = Names::new();
        let mut install = Names::new();
        for (name, files) in groups {
            if !inputs::report_name(&name) {
                return Err("invalid report module".into());
            }
            if apply && !member_paths(&name).installable(&files) {
                return Err("unexpected installation path".into());
            }
            let mut missing = Names::new();
            let mut occupied = false;
            let mut different = false;
            let mut invalid_trace = false;
            for file in files {
                let relative = Path::new(&file);
                if relative
                    .components()
                    .any(|c| !matches!(c, std::path::Component::Normal(_)))
                {
                    return Err("invalid report path".into());
                }
                for parent in relative.ancestors().skip(1) {
                    if root.join(parent).is_symlink() {
                        return Err("unsafe report directory".into());
                    }
                }
                let live = root.join(relative);
                match fs::symlink_metadata(&live) {
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {
                        missing.insert(file);
                    }
                    Err(e) => return Err(e.into()),
                    Ok(m) if m.is_symlink() => return Err("unsafe local report".into()),
                    Ok(m) if !m.is_file() => occupied = true,
                    Ok(_) if file.ends_with(".trace") => invalid_trace |= invalid.contains(&name),
                    Ok(_) => different |= !same_bytes(&live, &stage.join(relative))?,
                }
            }
            if super::restore_member(occupied, invalid_trace, different) {
                restored.insert(name);
                install.extend(missing);
            }
        }
        if apply {
            crate::scoped_install::install(&root, &stage, &install)?;
            Ok(json!(restored))
        } else {
            Ok(json!([restored, install]))
        }
    }

    pub fn verify(request: Value, projections: bool) -> Result<Value> {
        let (request, candidates): (Value, Names) = if projections {
            serde_json::from_value(request)?
        } else {
            (request, Names::new())
        };
        let (path, length, digest, key, indexed, wanted, stage): Request =
            serde_json::from_value(request)?;
        if wanted.is_empty() || !wanted.is_subset(&indexed) || !candidates.is_subset(&wanted) {
            return Err("invalid requested reports".into());
        }
        let data = snapshot(&path, length, &digest, &key)?;
        let mut archive = tar::Archive::new(GzDecoder::new(data));
        let mut entries = archive.entries()?;
        let manifest = manifest(&mut entries)?;
        if !manifest.keys().eq(indexed.iter()) {
            return Err("manifest differs from index".into());
        }
        let mut all = BTreeMap::new();
        let mut selected = BTreeMap::new();
        let mut proofs = BTreeMap::new();
        for (name, row) in manifest {
            let keep = wanted.contains(&name);
            let files = paths(&name, &row)?;
            for file in &files {
                if all.insert(file.clone(), keep).is_some() {
                    return Err("duplicate report file".into());
                }
            }
            if keep {
                if let Some(classification) = row.get("classification") {
                    proofs.insert(name.clone(), classification.clone());
                }
                if policy::exact_report(keep, candidates.contains(&name)) {
                    selected.insert(name, files);
                }
            }
        }
        // This fresh directory belongs to the caller's private staging area.
        // Member paths are matched against generated paths before any write.
        fs::create_dir(&stage)?;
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
        Ok(json!({"members":selected,"proofs":proofs}))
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
}
