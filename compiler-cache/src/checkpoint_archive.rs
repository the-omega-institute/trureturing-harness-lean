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

    fn pad(out: &mut impl Write, size: u64) -> Result<u64> {
        let n = (512 - size % 512) % 512;
        out.write_all(&[0; 512][..n as usize])?;
        Ok(n)
    }

    fn write_entry(
        out: &mut impl Write,
        name: &str,
        mut input: File,
        meta: &fs::Metadata,
    ) -> Result<u64> {
        let mut extension = String::new();
        if name.len() > 100 || !name.is_ascii() {
            extension.push_str(&pax_record("path", name));
        }
        let size = meta.len();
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
        out.write_all(header(name, meta.mode() & 0o777, stored, b'0').as_bytes())?;
        let copied = io::copy(&mut (&mut input).take(size), out)?;
        let after = input.metadata()?;
        if copied != size || after.len() != size || after.modified()? != meta.modified()? {
            return Err(format!("compiler output changed while packing: {name}").into());
        }
        Ok(bytes + 512 + size + pad(out, size)?)
    }

    pub(crate) fn pack(root: &Path, payload_dir: &Path, files: &[String]) -> Result<String> {
        let rules = Registration::load(root)?;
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
        let mut gzip = GzBuilder::new().mtime(0).write(file, Compression::fast());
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
        let mut file = gzip.finish()?;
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
        file: File,
        dest: &Path,
        rules: &Registration,
        paths: &mut BTreeSet<String>,
    ) -> Result<()> {
        let mut tar = tar::Archive::new(GzDecoder::new(BufReader::new(file)));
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
            let mut output = File::create_new(target)?;
            let size = entry.size();
            if io::copy(&mut entry, &mut output)? != size {
                return Err(format!("truncated Actions shard artifact: {name}").into());
            }
            output.set_permissions(fs::Permissions::from_mode(entry.header().mode()? & 0o777))?;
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

    fn snapshot(payload: &File, sha: &str, tmp: &Path) -> Result<File> {
        use sha2::{Digest, Sha256};
        if sha.len() != 64
            || !sha
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        {
            return Err("invalid checkpoint digest".into());
        }
        let mut input = regular(payload, &format!("{sha}.tar.gz"))?;
        let mut copy = File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .open(tmp)?;
        fs::remove_file(tmp)?;
        let mut hash = Sha256::new();
        let mut buf = [0; 65536];
        loop {
            let n = input.read(&mut buf)?;
            if n == 0 {
                break;
            }
            hash.update(&buf[..n]);
            copy.write_all(&buf[..n])?;
        }
        if format!("{:x}", hash.finalize()) != sha {
            return Err(
                "cold Release checkpoint artifact is missing verified shard material".into(),
            );
        }
        copy.rewind()?;
        Ok(copy)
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
        let mut paths = BTreeSet::new();
        let started = std::time::Instant::now();
        let mut verified = 0;
        let mut extracted = 0;
        for sha in selected.values() {
            let file = snapshot(&payload, sha, &stage.0.join("payload"))?;
            verified += 1;
            extract(file, &dest, &rules, &mut paths)?;
            extracted += 1;
        }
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
        let unique = selected.values().collect::<BTreeSet<_>>().len();
        println!(
            r#"LEAN_ACTIONS_CACHE {{"complete": false, "extract_seconds": {extract:.3}, "install_seconds": {elapsed:.3}, "layer": "shards", "missing": 0, "requested": {}, "restored": {unique}, "status": "restore"}}"#,
            selected.len()
        );
        Ok(())
    }

    // Back up only regular files. Keep the original names for recovery if the
    // filesystem also refuses a rollback. No build contents change in this pass.
    fn backup(root: &File, old: &Path, name: &str) -> Result<Option<PathBuf>> {
        let (prefix, leaf) = split(name);
        let Some(parent) = directory(root, prefix)? else {
            return Ok(None);
        };
        match statat(&parent, leaf, AtFlags::SYMLINK_NOFOLLOW) {
            Err(Errno::NOENT) => return Ok(None),
            Err(e) => return Err(e.into()),
            Ok(st) if FileType::from_raw_mode(st.st_mode) != FileType::RegularFile => {
                return Err(format!("unsafe local compiler output: {name}").into());
            }
            Ok(_) => {}
        }
        let saved = old.join(name);
        fs::create_dir_all(old.join(prefix))?;
        linkat(&parent, leaf, CWD, &saved, AtFlags::empty())?;
        Ok(Some(saved))
    }

    fn ensure_parent(root: &File, prefix: &str, created: &mut Vec<String>) -> Result<File> {
        let mut dir = root.try_clone()?;
        let mut path = String::new();
        for part in prefix.split('/').filter(|part| !part.is_empty()) {
            if !path.is_empty() {
                path.push('/');
            }
            path.push_str(part);
            let flags = READ | OFlags::DIRECTORY;
            dir = match openat(&dir, part, flags, Mode::empty()) {
                Ok(fd) => File::from(fd),
                Err(Errno::NOENT) => {
                    mkdirat(&dir, part, Mode::from_raw_mode(0o777))?;
                    created.push(path.clone());
                    File::from(openat(&dir, part, flags, Mode::empty())?)
                }
                Err(e) => return Err(e.into()),
            };
        }
        Ok(dir)
    }

    fn undo(root: &File, name: &str, saved: Option<&Path>, flags: AtFlags) -> Result<()> {
        let (prefix, leaf) = split(name);
        let parent = directory(root, prefix)?.ok_or("missing rollback directory")?;
        if let Some(saved) = saved {
            renameat(CWD, saved, &parent, leaf)?;
        } else {
            unlinkat(&parent, leaf, flags)?;
        }
        Ok(())
    }

    fn install(build: &Path, stage: Scratch, paths: &BTreeSet<String>) -> Result<()> {
        let new = stage.0.join("new");
        if fs::symlink_metadata(build).is_err_and(|e| e.kind() == io::ErrorKind::NotFound) {
            fs::rename(new, build)?;
            return Ok(());
        }
        let root = open_dir(build)?;
        let old = stage.0.join("old");
        let mut plan = Vec::with_capacity(paths.len());
        for name in paths {
            plan.push((name.as_str(), backup(&root, &old, name)?));
        }

        let mut created = Vec::new();
        let mut installed = 0;
        let result = (|| -> Result<()> {
            for (name, saved) in &plan {
                let (prefix, leaf) = split(name);
                let parent = ensure_parent(&root, prefix, &mut created)?;
                let src = new.join(name);
                if saved.is_some() {
                    renameat(CWD, &src, &parent, leaf)?;
                } else {
                    linkat(CWD, &src, &parent, leaf, AtFlags::empty())?;
                }
                installed += 1;
            }
            Ok(())
        })();
        if let Err(error) = result {
            let mut failure = None;
            for (name, saved) in plan[..installed].iter().rev() {
                if let Err(e) = undo(&root, name, saved.as_deref(), AtFlags::empty()) {
                    failure.get_or_insert(e);
                }
            }
            for name in created.iter().rev() {
                if let Err(e) = undo(&root, name, None, AtFlags::REMOVEDIR) {
                    failure.get_or_insert(e);
                }
            }
            if let Some(e) = failure {
                // Scratch normally removes the entire stage on drop.
                std::mem::forget(stage);
                return Err(format!(
                    "{error}; rollback failed: {e}; backups retained at {}",
                    old.display()
                )
                .into());
            }
            return Err(error);
        }
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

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
        fn rollback_reverts_overwrites_and_new_paths() -> Result<()> {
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
