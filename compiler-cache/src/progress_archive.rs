//! Lake compiler progress payloads. The caller holds the build lock and owns publication.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (digest && actual > 0 && actual == expected)
))]
pub fn admit(digest: bool, actual: u64, expected: u64) -> bool {
    digest && actual > 0 && actual == expected
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && registered && !duplicate)
))]
fn member(regular: bool, registered: bool, duplicate: bool) -> bool {
    regular && registered && !duplicate
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{admit, member};
    use crate::module_promotion::runtime::Scratch;
    use crate::report_selection::runtime::directory;
    use crate::source_graph::runtime::{clean_path, digest};
    use flate2::{Compression, GzBuilder, bufread::GzDecoder};
    use rustix::fs::{
        AtFlags, CWD, FileType, Mode, OFlags, linkat, mkdirat, openat, renameat, statat, unlinkat,
    };
    use rustix::io::Errno;
    use std::{
        collections::BTreeSet,
        fs::{self, File},
        io::{self, BufRead, BufReader, Read, Seek},
        os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt},
        path::{Path, PathBuf},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    const INCOMPLETE: &str = "incomplete or damaged report preparation checkpoint";
    const READ: OFlags = OFlags::RDONLY
        .union(OFlags::NOFOLLOW)
        .union(OFlags::NONBLOCK)
        .union(OFlags::CLOEXEC);

    fn validate(name: &str, regular: bool, duplicate: bool) -> Result<()> {
        clean_path(Path::new(name))?;
        // Path::components normalizes interior dots and repeated separators.
        let canonical =
            !name.contains(['\\', '\0']) && name.split('/').all(|s| !matches!(s, "" | "." | ".."));
        let relative = name
            .strip_prefix("reg/")
            .or_else(|| name.strip_prefix("lean-inspector/interface/"))
            .or_else(|| name.strip_prefix("lean-inspector/producer/"))
            .or_else(|| name.strip_prefix("lean-inspector/reg/"))
            .unwrap_or(name);
        let registered = ["bin", "ir", "lib/lean"].iter().any(|tree| {
            relative == *tree
                || relative
                    .strip_prefix(*tree)
                    .is_some_and(|tail| tail.starts_with('/'))
        });
        if !canonical || !member(regular, registered, duplicate) {
            return Err(format!("invalid archived Actions shard path: {name}").into());
        }
        Ok(())
    }

    fn root_dir(path: &Path) -> Result<File> {
        Ok(File::from(rustix::fs::open(
            path,
            READ | OFlags::DIRECTORY,
            Mode::empty(),
        )?))
    }

    fn checked_parent(path: &Path) -> Result<&Path> {
        let parent = path.parent().ok_or("missing compiler progress parent")?;
        if parent.is_symlink() || path.is_symlink() {
            return Err("unexpected symbolic link in compiler progress path".into());
        }
        Ok(parent)
    }

    fn split(name: &str) -> (&str, &str) {
        name.rsplit_once('/').unwrap_or(("", name))
    }

    fn write_archive(build: &Path, paths: &[String], file: &mut File) -> Result<()> {
        let root = root_dir(build)?;
        let mut sorted = BTreeSet::new();
        for name in paths {
            validate(name, true, !sorted.insert(name.as_str()))?;
        }
        if sorted.is_empty() {
            return Err(INCOMPLETE.into());
        }
        let gzip = GzBuilder::new().mtime(0).write(file, Compression::fast());
        let mut tar = tar::Builder::new(gzip);
        let mut inodes = BTreeSet::new();
        for name in sorted {
            let (prefix, leaf) = split(name);
            let parent = directory(&root, prefix)?.ok_or("missing compiler output directory")?;
            let mut input = File::from(openat(&parent, leaf, READ, Mode::empty())?);
            let meta = input.metadata()?;
            // Python's TarFile would emit a hard-link record for the second name.
            if !meta.is_file() || !inodes.insert((meta.dev(), meta.ino())) {
                return Err("Actions shard files must be regular".into());
            }
            let mut header = tar::Header::new_gnu();
            header.set_entry_type(tar::EntryType::Regular);
            header.set_uid(0);
            header.set_gid(0);
            header.set_mtime(0);
            header.set_mode(meta.mode() & 0o777);
            header.set_size(meta.len());
            let mut data = (&mut input).take(meta.len());
            tar.append_data(&mut header, name, &mut data)?;
            let remaining = data.limit();
            let after = input.metadata()?;
            if remaining != 0
                || after.len() != meta.len()
                || after.modified()? != meta.modified()?
            {
                return Err(format!("compiler output changed while packing: {name}").into());
            }
        }
        tar.into_inner()?.finish()?;
        Ok(())
    }

    /// Write only a fresh, caller-owned temporary archive.
    pub(crate) fn pack(build: &Path, paths: &[String], archive: &Path) -> Result<String> {
        checked_parent(build)?;
        checked_parent(archive)?;
        let mut file = File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(archive)?;
        let result = (|| {
            write_archive(build, paths, &mut file)?;
            file.rewind()?;
            digest(&mut file)
        })();
        if result.is_err() {
            fs::remove_file(archive)?;
        }
        result
    }

    // Decode exactly the bytes hashed here, even if the published path changes.
    fn snapshot(archive: &Path, dest: &Path) -> Result<(File, String)> {
        use sha2::{Digest, Sha256};
        use std::io::Write;
        let mut input = File::from(rustix::fs::open(archive, READ, Mode::empty())?);
        if !input.metadata()?.is_file() {
            return Err("expected a regular compiler progress archive".into());
        }
        let mut copy = File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .open(dest)?;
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
        copy.rewind()?;
        Ok((copy, format!("{:x}", hash.finalize())))
    }

    fn extract(file: File, dest: &Path, expected: u64) -> Result<BTreeSet<String>> {
        let mut paths = BTreeSet::new();
        let mut tar = tar::Archive::new(GzDecoder::new(BufReader::new(file)));
        for entry in tar.entries()? {
            let mut entry = entry?;
            let name = String::from_utf8(entry.path_bytes().into_owned())?;
            validate(
                &name,
                entry.header().entry_type().is_file(),
                paths.contains(&name),
            )?;
            if paths.len() as u64 >= expected {
                return Err(INCOMPLETE.into());
            }
            let target = dest.join(&name);
            fs::create_dir_all(target.parent().ok_or("missing artifact parent")?)?;
            let mut output = File::create_new(&target)?;
            let size = entry.size();
            if io::copy(&mut entry, &mut output)? != size {
                return Err(format!("truncated Actions shard artifact: {name}").into());
            }
            output.set_permissions(fs::Permissions::from_mode(entry.header().mode()? & 0o777))?;
            paths.insert(name);
        }
        // tar stops after one zero block. Require the second, consume all record
        // padding and force the gzip decoder to verify its CRC and length.
        let mut gzip = tar.into_inner();
        let mut tail = [0; 512];
        gzip.read_exact(&mut tail)?;
        loop {
            if tail != [0; 512] {
                return Err("unexpected data after progress tar entries".into());
            }
            if gzip.read(&mut tail[..1])? == 0 {
                break;
            }
            gzip.read_exact(&mut tail[1..])?;
        }
        if !gzip.into_inner().fill_buf()?.is_empty() {
            return Err("unexpected data after progress gzip stream".into());
        }
        Ok(paths)
    }

    pub(crate) fn restore(
        build: &Path,
        archive: &Path,
        expected_digest: &str,
        expected_files: u64,
    ) -> Result<u64> {
        let lake = checked_parent(build)?;
        checked_parent(archive)?;
        let stage = Scratch::named(lake, ".progress-restore")?;
        let (file, sha) = snapshot(archive, &stage.0.join("payload"))?;
        let matches = sha == expected_digest;
        if !matches {
            return Err("report preparation checkpoint digest mismatch".into());
        }
        let paths = extract(file, &stage.0.join("new"), expected_files)?;
        let actual = paths.len() as u64;
        if !admit(matches, actual, expected_files) {
            return Err(INCOMPLETE.into());
        }
        install(build, stage, &paths)?;
        Ok(actual)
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
        let root = root_dir(build)?;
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
        use std::os::unix::fs::symlink;

        fn scratch() -> Result<Scratch> {
            Scratch::named(
                &std::env::temp_dir(),
                &format!("progress-{}", uuid::Uuid::new_v4()),
            )
        }

        #[test]
        fn admission_requires_nonempty_exact_count_and_digest() {
            assert!(admit(true, 1, 1));
            assert!(!admit(true, 0, 0));
            assert!(!admit(true, 1, 2));
            assert!(!admit(false, 1, 1));
        }

        #[test]
        fn sorted_round_trip_preserves_modes_and_unrelated_outputs() -> Result<()> {
            let tmp = scratch()?;
            let build = tmp.0.join("build");
            let archive = tmp.0.join("out.gz");
            let mut paths = vec![
                "reg/ir/A.c".to_owned(),
                "bin/tool".to_owned(),
                format!(
                    "lean-inspector/interface/lib/lean/{}.olean",
                    "a".repeat(110)
                ),
                "lean-inspector/reg/ir/B.bc".to_owned(),
                "lean-inspector/producer/bin/main.trace".to_owned(),
            ];
            for name in &paths {
                let path = build.join(name);
                fs::create_dir_all(path.parent().unwrap())?;
                fs::write(&path, name)?;
                fs::set_permissions(path, fs::Permissions::from_mode(0o751))?;
            }
            let sha = pack(&build, &paths, &archive)?;
            assert_eq!(sha, digest(File::open(&archive)?)?);
            paths.reverse();
            assert_eq!(pack(&build, &paths, &tmp.0.join("other.gz"))?, sha);
            fs::remove_dir_all(&build)?;
            fs::create_dir_all(build.join("bin"))?;
            fs::write(build.join("bin/tool"), "old")?;
            fs::write(build.join("bin/keep"), "keep")?;
            assert!(restore(&build, &archive, &"0".repeat(64), 5).is_err());
            assert!(restore(&build, &archive, &sha, 6).is_err());
            assert_eq!(fs::read(build.join("bin/tool"))?, b"old");
            assert_eq!(restore(&build, &archive, &sha, 5)?, 5);
            for name in &paths {
                let path = build.join(name);
                assert_eq!(fs::read(&path)?, name.as_bytes());
                assert_eq!(path.metadata()?.mode() & 0o777, 0o751);
            }
            assert_eq!(fs::read(build.join("bin/keep"))?, b"keep");
            Ok(())
        }

        #[test]
        fn no_path_aliases_or_links() -> Result<()> {
            for path in [
                "",
                "/bin/x",
                "bin/../x",
                "bin/./x",
                "bin//x",
                "ir/a/",
                "lib/leaner/x",
                "reg/x",
                "lean-inspector/bin/a",
                "bin/a\\b",
            ] {
                assert!(validate(path, true, false).is_err(), "{path}");
            }
            let tmp = scratch()?;
            let build = tmp.0.join("build");
            let archive = tmp.0.join("out.gz");
            fs::create_dir_all(build.join("bin"))?;
            fs::write(build.join("bin/app"), "app")?;
            symlink("bin", build.join("ir"))?;
            symlink("app", build.join("bin/link"))?;
            for path in ["bin/link", "ir/app"] {
                assert!(pack(&build, &[path.into()], &archive).is_err());
                assert!(!archive.exists());
            }
            let sha = pack(&build, &["bin/app".into()], &archive)?;
            fs::rename(build.join("bin"), build.join("original"))?;
            symlink("original", build.join("bin"))?;
            assert!(restore(&build, &archive, &sha, 1).is_err());
            Ok(())
        }

        #[test]
        fn pax_paths_and_python_record_padding() -> Result<()> {
            use std::io::Write;
            let tmp = scratch()?;
            let build = tmp.0.join("build");
            let archive = tmp.0.join("archive.gz");
            let name = format!("lib/lean/{}.olean", "x".repeat(105));
            let mut tar = tar::Builder::new(Vec::new());
            tar.append_pax_extensions([("path", name.as_bytes())])?;
            let mut header = tar::Header::new_ustar();
            header.set_entry_type(tar::EntryType::Regular);
            header.set_size(4);
            header.set_mode(0o6751);
            tar.append_data(&mut header, "lib/lean/short", &b"data"[..])?;
            let mut bytes = tar.into_inner()?;
            bytes.resize(10240, 0);
            let mut gzip = GzBuilder::new()
                .mtime(0)
                .write(File::create_new(&archive)?, Compression::fast());
            gzip.write_all(&bytes)?;
            gzip.finish()?;
            let sha = digest(File::open(&archive)?)?;
            assert_eq!(restore(&build, &archive, &sha, 1)?, 1);
            assert_eq!(fs::read(build.join(&name))?, b"data");
            assert_eq!(build.join(&name).metadata()?.mode() & 0o7777, 0o751);
            assert!(!build.join("lib/lean/short").exists());
            Ok(())
        }

        #[test]
        fn rejected_members_leave_the_build_untouched() -> Result<()> {
            use tar::EntryType;
            let tmp = scratch()?;
            let build = tmp.0.join("build");
            let archive = tmp.0.join("archive.gz");
            fs::create_dir_all(build.join("bin"))?;
            fs::write(build.join("bin/a"), "keep")?;
            for (path, kind) in [
                ("bin/a", EntryType::Regular),
                ("bin/../escape", EntryType::Regular),
                ("outside/b", EntryType::Regular),
                ("bin/b", EntryType::Symlink),
                ("bin/b", EntryType::Link),
                ("bin/b", EntryType::Directory),
            ] {
                let gzip = GzBuilder::new().write(File::create(&archive)?, Compression::fast());
                let mut tar = tar::Builder::new(gzip);
                let mut header = tar::Header::new_ustar();
                header.set_entry_type(EntryType::Regular);
                header.set_size(0);
                header.set_mode(0o644);
                tar.append_data(&mut header, "bin/a", io::empty())?;
                tar.append_pax_extensions([("path", path.as_bytes())])?;
                header.set_entry_type(kind);
                tar.append_data(&mut header, "bin/b", io::empty())?;
                tar.into_inner()?.finish()?;
                let sha = digest(File::open(&archive)?)?;
                assert!(
                    restore(&build, &archive, &sha, 2).is_err(),
                    "{path} {kind:?}"
                );
                assert_eq!(fs::read(build.join("bin/a"))?, b"keep");
                assert!(!build.join("bin/b").exists());
            }
            Ok(())
        }

        #[test]
        fn checks_gzip_trailer_even_with_matching_sha() -> Result<()> {
            let tmp = scratch()?;
            let build = tmp.0.join("build");
            let archive = tmp.0.join("archive.gz");
            fs::create_dir_all(build.join("bin"))?;
            fs::write(build.join("bin/tool"), "tool")?;
            pack(&build, &["bin/tool".into()], &archive)?;
            let mut bytes = fs::read(&archive)?;
            let crc = bytes.len() - 8;
            bytes[crc] ^= 1;
            fs::write(&archive, &bytes)?;
            let dest = tmp.0.join("dest");
            assert!(restore(&dest, &archive, &digest(&bytes[..])?, 1).is_err());
            assert!(!dest.exists());
            Ok(())
        }

        #[test]
        fn failed_install_undoes_replacements_and_additions() -> Result<()> {
            let tmp = scratch()?;
            let build = tmp.0.join("build");
            fs::create_dir_all(build.join("bin"))?;
            fs::write(build.join("bin/a"), "original")?;
            let stage = Scratch::named(&tmp.0, "stage")?;
            fs::create_dir_all(stage.0.join("new/bin"))?;
            fs::create_dir_all(stage.0.join("new/ir"))?;
            fs::write(stage.0.join("new/bin/a"), "replaced")?;
            fs::write(stage.0.join("new/ir/b"), "added")?;
            // The last staged member disappears after the inventory was checked.
            let paths = BTreeSet::from(["bin/a".to_owned(), "ir/b".to_owned(), "ir/c".to_owned()]);
            assert!(install(&build, stage, &paths).is_err());
            assert_eq!(fs::read(build.join("bin/a"))?, b"original");
            assert!(!build.join("ir").exists());
            Ok(())
        }
    }
}
