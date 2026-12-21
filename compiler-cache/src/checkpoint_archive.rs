//! Cold Release checkpoints. The caller holds the installation and Lake locks.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && registered && !duplicate),
))]
fn member(regular: bool, registered: bool, duplicate: bool) -> bool {
    regular && registered && !duplicate
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!recognized || (same_os && (universal || same_cpu))),
))]
fn compatible(recognized: bool, same_os: bool, universal: bool, same_cpu: bool) -> bool {
    !recognized || (same_os && (universal || same_cpu))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (requested > 0 && requested == verified && verified == extracted && native_checked),
))]
fn ready(requested: usize, verified: usize, extracted: usize, native_checked: bool) -> bool {
    requested > 0 && requested == verified && verified == extracted && native_checked
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{compatible, member, ready};
    use crate::module_promotion::runtime::Scratch;
    use crate::report_selection::runtime::directory;
    use crate::source_graph::runtime::{clean_path, digest};
    use crate::sparse_manifest::runtime::decode;
    use flate2::{Compression, GzBuilder, bufread::GzDecoder};
    use rustix::fs::{
        AtFlags, CWD, FileType, Mode, OFlags, linkat, mkdirat, openat, renameat, statat, unlinkat,
    };
    use rustix::io::Errno;
    use serde::Deserialize;
    use std::{
        collections::{BTreeMap, BTreeSet},
        fs::{self, File},
        io::{self, BufRead, BufReader, Read, Seek, Write},
        os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt},
        path::{Path, PathBuf},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const BUILD: &str = ".lake/build";
    const MANIFEST: &str = "Meta/ci-cache-paths.json";
    const READ: OFlags = OFlags::RDONLY
        .union(OFlags::NOFOLLOW)
        .union(OFlags::NONBLOCK)
        .union(OFlags::CLOEXEC);

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Manifest {
        schema_version: u64,
        layers: Layers,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Layers {
        project: Vec<String>,
        #[serde(rename = "dependency")]
        _dependency: Option<serde_json::Value>,
    }

    fn relative_name(path: &Path) -> Result<&str> {
        clean_path(path)?;
        let name = path.to_str().ok_or("non-UTF-8 checkpoint path")?;
        if name.contains(['\\', '\0']) || name.split('/').any(|s| matches!(s, "" | "." | "..")) {
            return Err("unsafe checkpoint path".into());
        }
        Ok(name)
    }

    // fnmatchcase's '*' spans separators. Registered patterns have no other
    // wildcard characters, so only the most recent star needs a retry point.
    fn wildcard(pattern: &str, text: &str) -> bool {
        let (p, t) = (pattern.as_bytes(), text.as_bytes());
        let (mut i, mut j) = (0, 0);
        let mut retry = None;
        while j < t.len() {
            if p.get(i) == Some(&b'*') {
                i += 1;
                retry = Some((i, j));
            } else if p.get(i) == Some(&t[j]) {
                i += 1;
                j += 1;
            } else if let Some((start, end)) = retry {
                i = start;
                j = end + 1;
                retry = Some((start, j));
            } else {
                return false;
            }
        }
        p[i..].iter().all(|&b| b == b'*')
    }

    pub(crate) struct Registration(Vec<(String, bool)>);

    impl Registration {
        pub(crate) fn load(root: &Path) -> Result<Self> {
            let map: toml::Value =
                toml::from_str(&fs::read_to_string(root.join("Meta/FILEMAP.toml"))?)?;
            let rows = map
                .get("files")
                .and_then(toml::Value::as_array)
                .ok_or("missing FILEMAP files")?;
            if rows
                .iter()
                .filter(|row| row.get("pattern").and_then(toml::Value::as_str) == Some(MANIFEST))
                .count()
                != 1
            {
                return Err("checkpoint manifest needs one literal FILEMAP entry".into());
            }
            let manifest: Manifest =
                serde_json::from_value(decode(&fs::read(root.join(MANIFEST))?)?)?;
            let paths = manifest.layers.project;
            if manifest.schema_version != 1 || paths.is_empty() {
                return Err("invalid checkpoint path registration".into());
            }
            let mut unique = BTreeSet::new();
            let mut patterns = Vec::new();
            for path in paths {
                if !path
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"_./*-".contains(&b))
                    || path.split('/').any(|p| matches!(p, "" | "." | ".."))
                    || !(path == BUILD || path.starts_with(".lake/build/"))
                    || !unique.insert(path.clone())
                {
                    return Err("invalid or duplicate project archive path".into());
                }
                let glob = path.contains('*');
                if path.contains("/**/") {
                    patterns.push((path.replace("/**/", "/"), true));
                }
                patterns.push((path, glob));
            }
            Ok(Self(patterns))
        }

        pub(crate) fn tracked(&self, relative: &Path) -> Result<bool> {
            let path = format!("{BUILD}/{}", relative_name(relative)?);
            Ok(self.0.iter().any(|(pattern, glob)| {
                if *glob {
                    wildcard(pattern, &path)
                } else {
                    path == *pattern
                        || path
                            .strip_prefix(pattern.as_str())
                            .is_some_and(|tail| tail.starts_with('/'))
                }
            }))
        }
    }

    #[cfg(test)]
    fn tracked(root: &Path, relative: &Path) -> Result<bool> {
        Registration::load(root)?.tracked(relative)
    }

    fn retired(name: &str) -> bool {
        match name.rsplit_once('/') {
            Some(("stratalint", leaf)) => leaf.starts_with("raw-lean-report.json"),
            Some(("lean-inspector", leaf)) => {
                leaf.starts_with("report.zip") || leaf == "inputs.json"
            }
            _ => false,
        }
    }

    fn open_dir(path: &Path) -> Result<File> {
        Ok(File::from(rustix::fs::open(
            path,
            READ | OFlags::DIRECTORY,
            Mode::empty(),
        )?))
    }

    fn split(name: &str) -> (&str, &str) {
        name.rsplit_once('/').unwrap_or(("", name))
    }

    fn regular(dir: &File, name: &str) -> Result<File> {
        let file = File::from(openat(dir, name, READ, Mode::empty())?);
        if !file.metadata()?.is_file() {
            return Err("Actions shard files must be regular".into());
        }
        Ok(file)
    }

    // Match tarfile's PAX wire, including the ASCII fallback name, six
    // checksum digits and final padding to a 20-block record.
    fn header(name: &str, mode: u32, size: u64, kind: u8) -> tar::Header {
        let mut h = tar::Header::new_ustar();
        h.set_mode(mode);
        h.set_uid(0);
        h.set_gid(0);
        h.set_mtime(0);
        h.set_size(size);
        let raw = h.as_mut_bytes();
        for (byte, ch) in raw[..100].iter_mut().zip(name.chars()) {
            *byte = if ch.is_ascii() { ch as u8 } else { b'?' };
        }
        raw[156] = kind;
        raw[148..156].fill(b' ');
        let sum: u32 = raw.iter().map(|&x| u32::from(x)).sum();
        raw[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
        h
    }

    fn pax_record(key: &str, value: &str) -> String {
        let body = format!(" {key}={value}\n");
        let mut len = body.len() + 1;
        loop {
            let line = format!("{len}{body}");
            if line.len() == len {
                return line;
            }
            len = line.len();
        }
    }

    pub(crate) fn pad(out: &mut impl Write, size: u64) -> Result<u64> {
        let n = (512 - size % 512) % 512;
        out.write_all(&[0; 512][..n as usize])?;
        Ok(n)
    }

    pub(crate) fn write_header(
        out: &mut impl Write,
        name: &str,
        mode: u32,
        size: u64,
    ) -> Result<u64> {
        let mut extension = String::new();
        if name.len() > 100 || !name.is_ascii() {
            extension.push_str(&pax_record("path", name));
        }
        let mut stored = size;
        if size >= 1 << 33 {
            extension.push_str(&pax_record("size", &size.to_string()));
            stored = 0;
        }
        let mut bytes = 0;
        if !extension.is_empty() {
            let len = extension.len() as u64;
            out.write_all(header("././@PaxHeader", 0, len, b'x').as_bytes())?;
            out.write_all(extension.as_bytes())?;
            bytes += 512 + len + pad(out, len)?;
        }
        out.write_all(header(name, mode, stored, b'0').as_bytes())?;
        Ok(bytes + 512)
    }

    fn write_entry(
        out: &mut impl Write,
        name: &str,
        mut input: File,
        meta: &fs::Metadata,
    ) -> Result<u64> {
        let size = meta.len();
        let bytes = write_header(out, name, meta.mode() & 0o777, size)?;
        let copied = io::copy(&mut (&mut input).take(size), out)?;
        let after = input.metadata()?;
        if copied != size || after.len() != size || after.modified()? != meta.modified()? {
            return Err(format!("compiler output changed while packing: {name}").into());
        }
        Ok(bytes + size + pad(out, size)?)
    }

    pub(crate) fn pack(
        root: &Path,
        payload_dir: &Path,
        files: &[String],
        rules: &Registration,
    ) -> Result<String> {
        let lake = open_dir(&root.join(".lake"))?;
        let build =
            directory(&lake, "build")?.ok_or("private Lake build directory is unavailable")?;
        let sorted: BTreeSet<_> = files.iter().map(String::as_str).collect();
        if sorted.is_empty() || sorted.len() != files.len() {
            return Err("empty or duplicate checkpoint file list".into());
        }
        fs::create_dir_all(payload_dir)?;
        let dest = open_dir(payload_dir)?;
        let tmp = Scratch::named(payload_dir, &format!(".pack-{}", uuid::Uuid::new_v4()))?;
        let path = tmp.0.join("shard");
        let file = File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&path)?;
        let output = io::BufWriter::with_capacity(256 * 1024, file);
        let mut gzip = GzBuilder::new().mtime(0).write(output, Compression::fast());
        let mut bytes = 0u64;
        let mut inodes = BTreeSet::new();
        for name in sorted {
            if !rules.tracked(Path::new(name))? || retired(name) {
                return Err(format!("unregistered checkpoint path: {name}").into());
            }
            let (prefix, leaf) = split(name);
            let dir = directory(&build, prefix)?.ok_or("missing checkpoint parent")?;
            let input = regular(&dir, leaf)?;
            let meta = input.metadata()?;
            if !inodes.insert((meta.dev(), meta.ino())) {
                return Err("Actions shard files must be regular".into());
            }
            bytes += write_entry(&mut gzip, name, input, &meta)?;
        }
        let padding = 1024 + (10240 - (bytes + 1024) % 10240) % 10240;
        gzip.write_all(&[0; 11264][..padding as usize])?;
        let mut file = gzip.finish()?.into_inner()?;
        file.rewind()?;
        let sha = digest(file)?;
        let name = format!("{sha}.tar.gz");
        match linkat(CWD, &path, &dest, name.as_str(), AtFlags::empty()) {
            Ok(()) => {}
            Err(Errno::EXIST) if digest(regular(&dest, &name)?)? == sha => {}
            Err(e) => return Err(e.into()),
        }
        Ok(sha)
    }

    fn needs_native_check(name: &str) -> bool {
        let (dir, leaf) = split(name);
        if [".hash", ".trace", ".rsp"]
            .iter()
            .any(|&s| leaf.ends_with(s))
        {
            return false;
        }
        if split(dir).1 == "bin" {
            return true;
        }
        let mut base = leaf;
        while let Some((stem, version)) = base.rsplit_once('.') {
            if version.is_empty() || !version.bytes().all(|b| b.is_ascii_digit()) {
                break;
            }
            base = stem;
        }
        base.ends_with(".so")
            || [
                ".o",
                ".o.export",
                ".o.noexport",
                ".obj",
                ".bc",
                ".a",
                ".lib",
                ".dylib",
                ".dll",
                ".exe",
            ]
            .iter()
            .any(|&s| leaf.ends_with(s))
    }

    fn native_matches(header: &[u8]) -> bool {
        let linux = cfg!(target_os = "linux");
        let darwin = cfg!(target_os = "macos");
        if !linux && !darwin {
            return true;
        }
        let arm = cfg!(target_arch = "aarch64");
        let x64 = cfg!(target_arch = "x86_64");
        let expected_cpu = |cpu: u32| (arm && cpu == 0x0100000c) || (x64 && cpu == 0x01000007);
        let (known, same_os, universal, cpu) = match header.get(..4) {
            Some(b"\x7fELF") if header.len() >= 20 && matches!(header[5], 1 | 2) => {
                let pair = [header[18], header[19]];
                let machine = if header[5] == 1 {
                    u16::from_le_bytes(pair)
                } else {
                    u16::from_be_bytes(pair)
                };
                (
                    true,
                    linux,
                    false,
                    (arm && machine == 183) || (x64 && machine == 62),
                )
            }
            Some(
                b"\xce\xfa\xed\xfe" | b"\xcf\xfa\xed\xfe" | b"\xfe\xed\xfa\xce"
                | b"\xfe\xed\xfa\xcf",
            ) => {
                let Ok(raw) = <[u8; 4]>::try_from(header.get(4..8).unwrap_or_default()) else {
                    return false;
                };
                let machine = if header[0] == 0xfe {
                    u32::from_be_bytes(raw)
                } else {
                    u32::from_le_bytes(raw)
                };
                (true, darwin, false, expected_cpu(machine))
            }
            Some(
                b"\xca\xfe\xba\xbe" | b"\xbe\xba\xfe\xca" | b"\xca\xfe\xba\xbf"
                | b"\xbf\xba\xfe\xca",
            ) => (true, darwin, true, false),
            _ => (false, false, false, false),
        };
        compatible(known, same_os, universal, cpu)
    }

    fn extract(
        file: &mut CheckedInput,
        dest: &Path,
        rules: &Registration,
        paths: &mut BTreeSet<String>,
    ) -> Result<()> {
        let mut tar = tar::Archive::new(GzDecoder::new(BufReader::with_capacity(65536, file)));
        let mut seen = false;
        for entry in tar.entries()? {
            let mut entry = entry?;
            let name = String::from_utf8(entry.path_bytes().into_owned())?;
            if !member(
                entry.header().entry_type().is_file(),
                rules.tracked(Path::new(&name))?,
                !paths.insert(name.clone()),
            ) {
                return Err(format!("invalid archived Actions shard path: {name}").into());
            }
            seen = true;
            if retired(&name) {
                continue;
            }
            let target = dest.join(&name);
            fs::create_dir_all(target.parent().ok_or("missing checkpoint parent")?)?;
            let mut output = io::BufWriter::with_capacity(256 * 1024, File::create_new(target)?);
            let size = entry.size();
            if io::copy(&mut entry, &mut output)? != size {
                return Err(format!("truncated Actions shard artifact: {name}").into());
            }
            output.flush()?;
            output
                .get_ref()
                .set_permissions(fs::Permissions::from_mode(entry.header().mode()? & 0o777))?;
        }
        if !seen {
            return Err("empty checkpoint payload".into());
        }
        // tar stops at the first empty block. Check the second block, all
        // padding and the gzip CRC, and reject any further compressed streams.
        let mut gzip = tar.into_inner();
        let mut tail = [0; 512];
        gzip.read_exact(&mut tail)?;
        loop {
            if tail != [0; 512] {
                return Err("invalid checkpoint tar padding".into());
            }
            if gzip.read(&mut tail[..1])? == 0 {
                break;
            }
            gzip.read_exact(&mut tail[1..])?;
        }
        if !gzip.into_inner().fill_buf()?.is_empty() {
            return Err("unexpected data after checkpoint gzip stream".into());
        }
        Ok(())
    }

    fn check_native_products(dest: &Path, paths: &BTreeSet<String>) -> Result<bool> {
        for name in paths.iter().filter(|name| needs_native_check(name)) {
            let mut header = Vec::with_capacity(32);
            File::open(dest.join(name))?
                .take(32)
                .read_to_end(&mut header)?;
            if !native_matches(&header) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    struct CheckedInput {
        file: File,
        hash: sha2::Sha256,
    }

    impl Read for CheckedInput {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            use sha2::Digest;
            let n = self.file.read(buf)?;
            self.hash.update(&buf[..n]);
            Ok(n)
        }
    }

    fn unpack_one(
        payload: &File,
        sha: &str,
        dest: &Path,
        rules: &Registration,
        paths: &mut BTreeSet<String>,
    ) -> Result<()> {
        use sha2::Digest;
        if sha.len() != 64
            || !sha
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        {
            return Err("invalid checkpoint digest".into());
        }
        let mut file = regular(payload, &format!("{sha}.tar.gz"))?;
        if digest(&mut file)? != sha {
            return Err(
                "cold Release checkpoint artifact is missing verified shard material".into(),
            );
        }
        // Hash the actual decoder input again to reject in-place changes
        // between validation and extraction without copying whole archives.
        file.rewind()?;
        let mut input = CheckedInput {
            file,
            hash: sha2::Sha256::new(),
        };
        extract(&mut input, dest, rules, paths)?;
        if format!("{:x}", input.hash.finalize()) != sha {
            return Err("checkpoint changed during extraction".into());
        }
        Ok(())
    }

    fn unpack(
        selected: &BTreeMap<String, String>,
        payload: &File,
        dest: &Path,
        rules: &Registration,
    ) -> Result<(BTreeSet<String>, usize)> {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let jobs: Vec<_> = selected.values().map(String::as_str).collect();
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            let mut workers = Vec::new();
            for _ in 0..jobs.len().min(4) {
                workers.push(scope.spawn(|| {
                    let mut paths = BTreeSet::new();
                    let mut count = 0;
                    while let Some(sha) = jobs.get(next.fetch_add(1, Ordering::Relaxed)) {
                        if let Err(e) = unpack_one(payload, sha, dest, rules, &mut paths) {
                            next.store(jobs.len(), Ordering::Relaxed);
                            return Err(e.to_string());
                        }
                        count += 1;
                    }
                    Ok((paths, count))
                }));
            }
            let mut paths = BTreeSet::new();
            let mut complete = 0;
            for worker in workers {
                let (names, count) = worker.join().map_err(|_| "checkpoint worker failed")??;
                for name in names {
                    if !paths.insert(name) {
                        return Err("duplicate Actions shard path".into());
                    }
                }
                complete += count;
            }
            Ok((paths, complete))
        })
    }

    pub(crate) fn restore(
        root: &Path,
        artifact: &Path,
        selected: &BTreeMap<String, String>,
    ) -> Result<()> {
        if selected.is_empty() {
            return Ok(());
        }
        let rules = Registration::load(root)?;
        let payload = directory(&open_dir(artifact)?, "payload")?
            .ok_or("missing checkpoint payload directory")?;
        let lake = root.join(".lake");
        fs::create_dir_all(&lake)?;
        let _lake = open_dir(&lake)?;
        let stage = Scratch::named(&lake, &format!(".checkpoint-{}", uuid::Uuid::new_v4()))?;
        let dest = stage.0.join("new");
        let started = std::time::Instant::now();
        let (mut paths, extracted) = unpack(selected, &payload, &dest, &rules)?;
        let verified = selected.values().collect::<BTreeSet<_>>().len();
        paths.retain(|name| !retired(name));
        let checked = check_native_products(&dest, &paths)?;
        if !ready(selected.len(), verified, extracted, checked) {
            return Err(if checked {
                "incomplete cold Release checkpoint"
            } else {
                "foreign native Lake product"
            }
            .into());
        }
        let extract = started.elapsed().as_secs_f64();
        let install_start = std::time::Instant::now();
        if !paths.is_empty() {
            install(&lake.join("build"), stage, &paths)?;
        }
        let elapsed = install_start.elapsed().as_secs_f64();
        let unique = verified;
        println!(
            r#"LEAN_ACTIONS_CACHE {{"complete": false, "extract_seconds": {extract:.3}, "install_seconds": {elapsed:.3}, "layer": "shards", "missing": 0, "requested": {}, "restored": {unique}, "status": "restore"}}"#,
            selected.len()
        );
        Ok(())
    }

    // Retain unrelated products in the private tree before publishing it.
    fn backup(root: &File, next: &File, prefix: PathBuf) -> Result<()> {
        use rustix::fs::Dir;
        use std::os::unix::ffi::OsStrExt;

        // Merge only into the private candidate. Keep untouched file inodes and
        // empty directories, and never descend through a link in either tree.
        for entry in Dir::read_from(root)? {
            let entry = entry?;
            let name = entry.file_name();
            if matches!(name.to_bytes(), b"." | b"..") {
                continue;
            }
            let path = || prefix.join(std::ffi::OsStr::from_bytes(name.to_bytes()));
            let flags = AtFlags::SYMLINK_NOFOLLOW;
            let old = statat(root, name, flags)?;
            let existing = match statat(next, name, flags) {
                Ok(stat) => Some(FileType::from_raw_mode(stat.st_mode)),
                Err(Errno::NOENT) => None,
                Err(e) => return Err(e.into()),
            };
            match (FileType::from_raw_mode(old.st_mode), existing) {
                (FileType::RegularFile, Some(FileType::RegularFile)) => {}
                (FileType::RegularFile, None) => {
                    linkat(root, name, next, name, AtFlags::empty())?;
                    let linked = statat(next, name, flags)?;
                    if (linked.st_dev, linked.st_ino) != (old.st_dev, old.st_ino) {
                        unlinkat(next, name, AtFlags::empty())?;
                        return Err("local compiler output changed during installation".into());
                    }
                }
                (FileType::Directory, None | Some(FileType::Directory)) => {
                    if existing.is_none() {
                        mkdirat(next, name, Mode::from_raw_mode(0o700))?;
                    }
                    let open = |dir: &File| {
                        openat(dir, name, READ | OFlags::DIRECTORY, Mode::empty()).map(File::from)
                    };
                    backup(&open(root)?, &open(next)?, path())?;
                }
                _ => {
                    return Err(
                        format!("unsafe local compiler output: {}", path().display()).into(),
                    );
                }
            }
        }
        next.set_permissions(root.metadata()?.permissions())?;
        Ok(())
    }

    fn publish(build: &Path, stage: &Scratch, paths: &BTreeSet<String>) -> Result<()> {
        use rustix::fs::{RenameFlags, renameat_with};

        let lake = open_dir(build.parent().ok_or("missing Lake directory")?)?;
        let target = build.file_name().ok_or("missing build name")?;
        let staging = open_dir(&stage.0)?;
        let next = directory(&staging, "new")?.ok_or("missing staged build")?;
        // Check before merging so a missing replacement cannot be supplied by
        // a hard link to the old version.
        let mut previous = None;
        let mut parent = None;
        for name in paths {
            let (prefix, leaf) = split(relative_name(Path::new(name))?);
            if previous != Some(prefix) {
                parent = directory(&next, prefix)?;
                previous = Some(prefix);
            }
            let dir = parent.as_ref().ok_or("missing staged directory")?;
            let st = statat(dir, leaf, AtFlags::SYMLINK_NOFOLLOW)?;
            if FileType::from_raw_mode(st.st_mode) != FileType::RegularFile {
                return Err(format!("invalid staged compiler output: {name}").into());
            }
        }

        // The exclusive Lake guard covers preparation and this single commit.
        // On interruption either complete tree is usable without replaying a
        // journal. Scratch owns the old tree only after a successful exchange.
        match openat(&lake, target, READ | OFlags::DIRECTORY, Mode::empty()) {
            Ok(fd) => {
                let root = File::from(fd);
                backup(&root, &next, PathBuf::new())?;
                let original = rustix::fs::fstat(&root)?;
                let current = statat(&lake, target, AtFlags::SYMLINK_NOFOLLOW)?;
                if (current.st_dev, current.st_ino) != (original.st_dev, original.st_ino) {
                    return Err("private Lake build changed during installation".into());
                }
                renameat_with(&staging, "new", &lake, target, RenameFlags::EXCHANGE)?;
            }
            Err(Errno::NOENT) => renameat(&staging, "new", &lake, target)?,
            Err(e) => return Err(e.into()),
        }
        Ok(())
    }

    fn install(build: &Path, stage: Scratch, paths: &BTreeSet<String>) -> Result<()> {
        publish(build, &stage, paths)
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn pack(root: &Path, payload: &Path, files: &[String]) -> Result<String> {
            super::pack(root, payload, files, &Registration::load(root)?)
        }

        fn fixture() -> Result<Scratch> {
            let tmp = Scratch::named(
                &std::env::temp_dir(),
                &format!("checkpoint-{}", uuid::Uuid::new_v4()),
            )?;
            fs::create_dir(tmp.0.join("Meta"))?;
            fs::write(
                tmp.0.join("Meta/FILEMAP.toml"),
                "[[files]]\npattern = 'Meta/ci-cache-paths.json'\n",
            )?;
            fs::write(
                tmp.0.join(MANIFEST),
                r#"{"schema_version":1,"layers":{"project":[".lake/build/bin",".lake/build/lib/**/*.olean",".lake/build/ir/*.o",".lake/build/lean-inspector"]}}"#,
            )?;
            fs::create_dir_all(tmp.0.join(BUILD).join("bin"))?;
            Ok(tmp)
        }

        #[test]
        fn round_trip_sorted_pax_payloads_and_modes() -> Result<()> {
            let tmp = fixture()?;
            let root = &tmp.0;
            let build = root.join(BUILD);
            let payload = root.join("payload");
            let long = format!("lib/{}.olean", "m".repeat(110));
            fs::create_dir_all(build.join("lib"))?;
            fs::write(build.join(&long), b"module")?;
            fs::write(build.join("bin/a"), b"tool")?;
            fs::write(build.join("bin/b"), b"other")?;
            fs::set_permissions(build.join("bin/a"), fs::Permissions::from_mode(0o751))?;
            let mut files = [long.clone(), "bin/a".into()];
            let first = pack(root, &payload, &files)?;
            files.reverse();
            assert_eq!(pack(root, &payload, &files)?, first);
            let compressed = fs::read(payload.join(format!("{first}.tar.gz")))?;
            assert_eq!(digest(&compressed[..])?, first);
            let mut tar = Vec::new();
            GzDecoder::new(&compressed[..]).read_to_end(&mut tar)?;
            assert_eq!(tar.len() % 10240, 0);
            assert_eq!(&tar[..5], b"bin/a");
            assert_eq!(tar[1024 + 156], b'x');
            let second = pack(root, &payload, &["bin/b".into()])?;
            fs::remove_dir_all(&build)?;
            restore(
                root,
                root,
                &BTreeMap::from([("one".into(), first), ("two".into(), second)]),
            )?;
            assert_eq!(fs::read(build.join("bin/a"))?, b"tool");
            assert_eq!(fs::read(build.join("bin/b"))?, b"other");
            assert_eq!(fs::read(build.join(long))?, b"module");
            assert_eq!(build.join("bin/a").metadata()?.mode() & 0o7777, 0o751);
            Ok(())
        }

        #[test]
        fn no_partial_install_for_late_damage_duplicates_or_foreign_products() -> Result<()> {
            let tmp = fixture()?;
            let root = &tmp.0;
            let build = root.join(BUILD);
            let payload = root.join("payload");
            fs::write(build.join("bin/a"), "new")?;
            let first = pack(root, &payload, &["bin/a".into()])?;
            fs::write(
                build.join("bin/foreign"),
                b"\xcf\xfa\xed\xfe\xff\xff\xff\xff",
            )?;
            let foreign = pack(root, &payload, &["bin/foreign".into()])?;
            fs::write(build.join("bin/a"), "old")?;
            fs::remove_file(build.join("bin/foreign"))?;
            for bad in [
                first.clone(),
                foreign.clone(),
                "0".repeat(64),
                "../escape".into(),
            ] {
                let selected = BTreeMap::from([("a".into(), first.clone()), ("b".into(), bad)]);
                assert!(restore(root, root, &selected).is_err());
                assert_eq!(fs::read(build.join("bin/a"))?, b"old");
                assert!(!build.join("bin/foreign").exists());
            }
            fs::write(payload.join(format!("{foreign}.tar.gz")), "damaged")?;
            assert!(
                restore(
                    root,
                    root,
                    &BTreeMap::from([("a".into(), first), ("b".into(), foreign)])
                )
                .is_err()
            );
            assert_eq!(fs::read(build.join("bin/a"))?, b"old");
            Ok(())
        }

        #[test]
        fn refused_symlinks_and_unregistered_members() -> Result<()> {
            use std::os::unix::fs::symlink;
            let tmp = fixture()?;
            let root = &tmp.0;
            let build = root.join(BUILD);
            let payload = root.join("payload");
            fs::write(build.join("bin/a"), "new")?;
            symlink("a", build.join("bin/b"))?;
            assert!(pack(root, &payload, &["bin/b".into()]).is_err());
            assert!(pack(root, &payload, &["bin/a".into(), "bin/a".into()]).is_err());
            let sha = pack(root, &payload, &["bin/a".into()])?;
            let selected = BTreeMap::from([("group".into(), sha)]);
            fs::rename(build.join("bin"), build.join("old"))?;
            fs::write(build.join("old/a"), "keep")?;
            symlink("old", build.join("bin"))?;
            assert!(restore(root, root, &selected).is_err());
            fs::remove_file(build.join("bin"))?;
            fs::write(
                root.join(MANIFEST),
                r#"{"schema_version":1,"layers":{"project":[".lake/build/ir"]}}"#,
            )?;
            assert!(restore(root, root, &selected).is_err());
            assert_eq!(fs::read(build.join("old/a"))?, b"keep");
            assert!(!build.join("bin").exists());
            Ok(())
        }

        #[test]
        fn missing_staged_file_keeps_the_whole_build() -> Result<()> {
            let tmp = fixture()?;
            let build = tmp.0.join(BUILD);
            fs::write(build.join("bin/a"), "original")?;
            let stage = Scratch::named(&tmp.0, "stage")?;
            fs::create_dir_all(stage.0.join("new/bin"))?;
            fs::create_dir_all(stage.0.join("new/ir"))?;
            fs::write(stage.0.join("new/bin/a"), "replacement")?;
            fs::write(stage.0.join("new/ir/b"), "added")?;
            let paths = BTreeSet::from(["bin/a".into(), "ir/b".into(), "ir/c".into()]);
            assert!(install(&build, stage, &paths).is_err());
            assert_eq!(fs::read(build.join("bin/a"))?, b"original");
            assert!(!build.join("ir").exists());
            Ok(())
        }

        fn replacement(tmp: &Scratch, name: &str) -> Result<Scratch> {
            let stage = Scratch::named(&tmp.0.join(".lake"), name)?;
            fs::create_dir_all(stage.0.join("new/bin"))?;
            fs::create_dir_all(stage.0.join("new/ir"))?;
            fs::write(stage.0.join("new/bin/a"), "new")?;
            fs::write(stage.0.join("new/ir/b.o"), "added")?;
            Ok(stage)
        }

        #[test]
        fn retry_on_both_sides_of_the_directory_exchange() -> Result<()> {
            let tmp = fixture()?;
            let build = tmp.0.join(BUILD);
            let paths = BTreeSet::from(["bin/a".into(), "ir/b.o".into()]);
            fs::write(build.join("bin/a"), "old")?;
            fs::write(build.join("bin/keep"), "unrelated")?;
            fs::create_dir(build.join("empty"))?;
            fs::set_permissions(build.join("bin"), fs::Permissions::from_mode(0o750))?;
            let original = build.metadata()?.ino();
            let keep = build.join("bin/keep").metadata()?.ino();

            // Leave each scratch tree in place as if its process never ran Drop.
            let before = replacement(&tmp, "before")?;
            backup(
                &open_dir(&build)?,
                &open_dir(&before.0.join("new"))?,
                PathBuf::new(),
            )?;
            assert_eq!(build.metadata()?.ino(), original);
            assert_eq!(fs::read(build.join("bin/a"))?, b"old");
            assert!(!build.join("ir").exists());
            let after = replacement(&tmp, "after")?;
            let candidate = after.0.join("new").metadata()?.ino();
            publish(&build, &after, &paths)?;
            assert_eq!(build.metadata()?.ino(), candidate);
            assert_eq!(after.0.join("new").metadata()?.ino(), original);
            assert_eq!(fs::read(after.0.join("new/bin/a"))?, b"old");
            assert_eq!(fs::read(build.join("bin/a"))?, b"new");
            assert_eq!(fs::read(build.join("ir/b.o"))?, b"added");
            install(&build, replacement(&tmp, "retry")?, &paths)?;
            assert_eq!(fs::read(build.join("bin/a"))?, b"new");
            assert_eq!(fs::read(build.join("ir/b.o"))?, b"added");
            assert_eq!(build.join("bin/keep").metadata()?.ino(), keep);
            assert_eq!(build.join("bin").metadata()?.mode() & 0o777, 0o750);
            assert!(build.join("empty").is_dir());
            Ok(())
        }

        #[test]
        fn conflicts_never_replace_the_live_directory() -> Result<()> {
            use std::os::unix::fs::symlink;
            let tmp = fixture()?;
            let build = tmp.0.join(BUILD);
            let paths = BTreeSet::from(["bin/a".into(), "ir/b.o".into()]);
            let original = build.metadata()?.ino();
            let outside = tmp.0.join("outside");
            fs::write(&outside, "keep")?;
            let staged = replacement(&tmp, "staged-link")?;
            fs::remove_file(staged.0.join("new/bin/a"))?;
            symlink(&outside, staged.0.join("new/bin/a"))?;
            assert!(install(&build, staged, &paths).is_err());
            assert!(!build.join("bin/a").exists());
            symlink(&outside, build.join("bin/a"))?;
            assert!(install(&build, replacement(&tmp, "link")?, &paths).is_err());
            assert!(build.join("bin/a").is_symlink());
            assert_eq!(fs::read(outside)?, b"keep");
            fs::remove_file(build.join("bin/a"))?;
            fs::create_dir(build.join("bin/a"))?;
            assert!(install(&build, replacement(&tmp, "conflict")?, &paths).is_err());
            assert_eq!(build.metadata()?.ino(), original);
            assert!(build.join("bin/a").is_dir());
            assert!(!build.join("ir").exists());
            Ok(())
        }

        #[test]
        fn registered_paths_and_recursive_wildcards() -> Result<()> {
            let tmp = fixture()?;
            let rules = Registration::load(&tmp.0)?;
            for name in ["bin/run", "lib/A.olean", "lib/lean/A.olean", "ir/Foo/B.o"] {
                assert!(rules.tracked(Path::new(name))?, "{name}");
            }
            assert!(!tracked(&tmp.0, Path::new("binary/run"))?);
            for name in ["../a", "/bin/a", "bin//a", "bin/./a", "bin/../a"] {
                assert!(rules.tracked(Path::new(name)).is_err());
            }
            fs::write(
                tmp.0.join(MANIFEST),
                r#"{"schema_version":1,"layers":{"project":[],"project":[".lake/build"]}}"#,
            )?;
            assert!(Registration::load(&tmp.0).is_err());
            Ok(())
        }
    }
}
