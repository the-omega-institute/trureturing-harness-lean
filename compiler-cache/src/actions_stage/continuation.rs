//! Continuation publication under the writer lock, after product validation.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Destination {
    UnsafeParent,
    Vacant,
    Save,
    Conflict,
}

// Only the first pass may move an existing regular file aside.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is UnsafeParent) == (!scoped && unsafe_path),
    (result is Vacant) == (!present && !unsafe_path),
    (result is Save) == (!scoped && !unsafe_path && present && regular),
    (result is Conflict) == (if scoped { present || unsafe_path }
                             else { !unsafe_path && present && !regular }),
))]
fn destination(scoped: bool, unsafe_path: bool, present: bool, regular: bool) -> Destination {
    if unsafe_path && !scoped {
        Destination::UnsafeParent
    } else if unsafe_path {
        Destination::Conflict
    } else if !present {
        Destination::Vacant
    } else if scoped || !regular {
        Destination::Conflict
    } else {
        Destination::Save
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(remove => ensures
    remove == (entry.0 == source.0 && entry.1 == source.1),
))]
fn same_file(entry: (u64, u64), source: (u64, u64)) -> bool {
    entry.0 == source.0 && entry.1 == source.1
}

#[cfg(test)]
pub(crate) mod runtime {
    use super::{Destination, destination, same_file};
    use crate::actions_identity::runtime::{file_error, quoted};
    use crate::actions_stage::guard::Resolve;
    use std::collections::{BTreeSet, HashSet};
    use std::fs;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::MetadataExt;
    use std::path::{Path, PathBuf};

    // Preserve the original error and any later cleanup failures in order.
    #[derive(Debug)]
    pub(crate) struct Failure(pub(crate) Vec<String>);
    type Result = std::result::Result<(), Failure>;

    impl From<String> for Failure {
        fn from(message: String) -> Self {
            Self(vec![message])
        }
    }

    impl Failure {
        fn recover(mut self, recovery: Result) -> Self {
            if let Err(error) = recovery {
                self.0.extend(error.0);
            }
            self
        }
    }

    #[derive(Clone, Copy, Debug)]
    pub(crate) enum Change<'a> {
        Mkdir(&'a Path),
        Rename(&'a Path, &'a Path),
        Link(&'a Path, &'a Path),
        Unlink(&'a Path),
        Rmdir(&'a Path),
    }

    // Path.mkdir(parents=True, exist_ok=True) retries a missing component
    // only after creating its parent. Keep both paths if that attempt fails.
    fn mkdir(path: &Path, parents: bool, semantics: Resolve) -> Result {
        match fs::create_dir(path) {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                let Some(parent) = path.parent().filter(|_| parents) else {
                    return Err(file_error(path.as_os_str(), e).into());
                };
                mkdir(parent, true, semantics)
                    .and_then(|()| mkdir(path, false, semantics))
                    .map_err(|error| {
                        Failure::from(file_error(path.as_os_str(), e)).recover(Err(error))
                    })
            }
            Err(e) => match semantics.is_dir(path) {
                Ok(true) => Ok(()),
                Ok(false) => Err(file_error(path.as_os_str(), e).into()),
                Err(error) => {
                    Err(Failure::from(file_error(path.as_os_str(), e)).recover(Err(error.into())))
                }
            },
        }
    }

    impl Change<'_> {
        pub(crate) fn apply(self) -> Result {
            self.apply_with(Resolve::Python312)
        }

        pub(crate) fn apply_with(self, semantics: Resolve) -> Result {
            use Change::*;
            let (path, result) = match self {
                Mkdir(p) => return mkdir(p, true, semantics),
                Rename(p, q) => (p, fs::rename(p, q)),
                Link(p, q) => (p, fs::hard_link(p, q)),
                Unlink(p) => (p, fs::remove_file(p)),
                Rmdir(p) => (p, fs::remove_dir(p)),
            };
            result.map_err(|e| {
                let mut message = file_error(path.as_os_str(), e);
                if let Rename(_, q) | Link(_, q) = self {
                    message.push_str(" -> ");
                    message.push_str(&quoted(q.as_os_str()));
                }
                message.into()
            })
        }
    }

    // PurePosixPath compares components, including surrogate-escaped Unix bytes.
    fn units(path: &Path) -> impl Iterator<Item = u32> + '_ {
        path.as_os_str().as_bytes().utf8_chunks().flat_map(|s| {
            s.valid()
                .chars()
                .map(u32::from)
                .chain(s.invalid().iter().map(|&b| 0xdc00 + u32::from(b)))
        })
    }

    fn reject(reason: &str, path: &Path) -> Failure {
        use std::fmt::Write;
        let mut message = format!("ValueError: {reason}: ");
        for unit in units(path) {
            if let Some(c) = char::from_u32(unit) {
                message.push(c);
            } else {
                write!(message, "\\u{unit:04x}").unwrap();
            }
        }
        message.into()
    }

    fn parents(root: &Path, path: &Path) -> Vec<PathBuf> {
        let mut parent = root.to_owned();
        let mut dirs = vec![parent.clone()];
        for part in path.parent().unwrap() {
            parent.push(part);
            dirs.push(parent.clone());
        }
        dirs
    }

    fn unsafe_parent(dirs: &[PathBuf], semantics: Resolve) -> std::result::Result<bool, Failure> {
        for p in dirs {
            if semantics.is_link(p)?
                || (semantics.probe(p, true)?.is_some() && !semantics.is_dir(p)?)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn lexists(path: &Path) -> bool {
        fs::symlink_metadata(path).is_ok()
    }

    fn lstat(path: &Path) -> std::result::Result<fs::Metadata, String> {
        fs::symlink_metadata(path).map_err(|e| file_error(path.as_os_str(), e))
    }

    fn install_scoped(
        target: &Path,
        unpacked: &Path,
        paths: &[&Path],
        semantics: Resolve,
        change: &mut impl FnMut(Change<'_>) -> Result,
    ) -> Result {
        use Change::{Link, Mkdir};
        // The isolated installer collects parents in a set. A second
        // interruption can expose either order among siblings.
        let mut missing = HashSet::new();
        for &path in paths {
            let dirs = parents(target, path);
            let present = lexists(&target.join(path));
            let unsafe_path = !present && unsafe_parent(&dirs, semantics)?;
            if !matches!(
                destination(true, unsafe_path, present, false),
                Destination::Vacant
            ) {
                return Err(reject(
                    "scoped restore conflicts with a local artifact path",
                    path,
                ));
            }
            for dir in dirs {
                if semantics.probe(&dir, true)?.is_none() {
                    missing.insert(dir);
                }
            }
        }

        let links = paths.iter().try_for_each(|path| {
            let dst = target.join(path);
            change(Mkdir(dst.parent().unwrap()))?;
            change(Link(&unpacked.join(path), &dst))
        });
        links.map_err(|error| {
            error.recover(rollback_links(
                target, unpacked, paths, missing, semantics, change,
            ))
        })
    }

    // A link may already exist when its operation reports failure.
    fn rollback_links(
        target: &Path,
        unpacked: &Path,
        paths: &[&Path],
        missing: impl IntoIterator<Item = PathBuf>,
        semantics: Resolve,
        change: &mut impl FnMut(Change<'_>) -> Result,
    ) -> Result {
        use Change::*;
        for &path in paths {
            let dst = target.join(path);
            if lexists(&dst) {
                let entry = lstat(&dst)?;
                let src = unpacked.join(path);
                let source = fs::metadata(&src).map_err(|e| file_error(src.as_os_str(), e))?;
                if same_file((entry.dev(), entry.ino()), (source.dev(), source.ino())) {
                    change(Unlink(&dst))?;
                }
            }
        }
        // Only depth is specified for peer directories in the original set.
        let mut dirs: Vec<_> = missing.into_iter().collect();
        dirs.sort_by_key(|p| std::cmp::Reverse(p.components().count()));
        for dir in dirs {
            if semantics.is_dir(&dir)? && !semantics.is_link(&dir)? {
                let first = fs::read_dir(&dir)
                    .and_then(|mut entries| entries.next().transpose())
                    .map_err(|e| file_error(dir.as_os_str(), e))?;
                if first.is_none() {
                    change(Rmdir(&dir))?;
                }
            }
        }
        Ok(())
    }

    // The caller owns the private unpacked and backup trees. Only validated
    // relative paths returned by the continuation reader reach this point.
    pub(crate) fn install_continuation(
        target: &Path,
        unpacked: &Path,
        paths: &BTreeSet<PathBuf>,
        backup: &Path,
        semantics: Resolve,
        change: &mut impl FnMut(Change<'_>) -> Result,
    ) -> Result {
        use Change::*;
        let mut paths: Vec<_> = paths.iter().map(PathBuf::as_path).collect();
        paths.sort_by_cached_key(|p| {
            p.iter()
                .map(|c| units(Path::new(c)).collect::<Vec<_>>())
                .collect::<Vec<_>>()
        });
        let mut replacements = Vec::new();
        for &path in &paths {
            let unsafe_path = unsafe_parent(&parents(target, path), semantics)?;
            let dst = target.join(path);
            let present = !unsafe_path && lexists(&dst);
            let regular = present && lstat(&dst)?.is_file();
            match destination(false, unsafe_path, present, regular) {
                Destination::UnsafeParent => {
                    return Err(reject("Actions continuation has an unsafe parent", path));
                }
                Destination::Vacant => (),
                Destination::Save => replacements.push(path),
                Destination::Conflict => {
                    return Err(reject(
                        "Actions continuation conflicts with a local artifact path",
                        path,
                    ));
                }
            }
        }
        replacements
            .iter()
            .try_for_each(|path| {
                let saved = backup.join(path);
                change(Mkdir(saved.parent().unwrap()))?;
                change(Rename(&target.join(path), &saved))
            })
            .and_then(|()| install_scoped(target, unpacked, &paths, semantics, change))
            .map_err(|error| {
                error.recover(replacements.iter().try_for_each(|path| {
                    let saved = backup.join(path);
                    if semantics.is_file(&saved)? {
                        change(Rename(&saved, &target.join(path)))?;
                    }
                    Ok(())
                }))
            })
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::os::unix::fs::{DirBuilderExt, PermissionsExt, symlink};

        const A: &str = "lib/lean/D5/A.olean";
        const B: &str = "lib/lean/D5/B.olean";
        const C: &str = "lib/lean/extra/C.olean";

        struct Fixture {
            root: PathBuf,
            live: PathBuf,
            staged: PathBuf,
            base: PathBuf,
            paths: BTreeSet<PathBuf>,
            old: [u64; 2],
        }

        impl Fixture {
            fn new() -> Self {
                let root = std::env::temp_dir().join(uuid::Uuid::new_v4().to_string());
                fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
                let (live, staged, base) =
                    (root.join("build"), root.join("unpacked"), root.join("base"));
                let write = |p: PathBuf, bytes: &[u8], mode| {
                    fs::create_dir_all(p.parent().unwrap()).unwrap();
                    fs::write(&p, bytes).unwrap();
                    fs::set_permissions(&p, fs::Permissions::from_mode(mode)).unwrap();
                };
                write(live.join(A), b"old a", 0o640);
                write(live.join(B), b"old b", 0o711);
                let old = [A, B].map(|p| live.join(p).metadata().unwrap().ino());
                for (p, mode) in [(A, 0o750), (B, 0o640), (C, 0o600)] {
                    write(staged.join(p), format!("new {p}").as_bytes(), mode);
                }
                Self {
                    root,
                    live,
                    staged,
                    base,
                    paths: [A, B, C].map(PathBuf::from).into(),
                    old,
                }
            }

            fn run(&self, mut change: impl FnMut(Change<'_>) -> Result) -> Result {
                install_continuation(
                    &self.live,
                    &self.staged,
                    &self.paths,
                    &self.base,
                    Resolve::Python312,
                    &mut change,
                )
            }

            fn originals(&self, restored: usize) {
                for (i, (path, contents, mode)) in [(A, b"old a", 0o640), (B, b"old b", 0o711)]
                    .into_iter()
                    .enumerate()
                {
                    let (here, absent) = if i < restored {
                        (&self.live, &self.base)
                    } else {
                        (&self.base, &self.live)
                    };
                    let p = here.join(path);
                    let m = p.metadata().unwrap();
                    assert_eq!((m.ino(), m.mode() & 0o777), (self.old[i], mode));
                    assert_eq!(fs::read(p).unwrap(), contents);
                    assert!(!lexists(&absent.join(path)));
                }
            }

            fn injected(&self, faults: &[(usize, bool)]) {
                let mut i = 0;
                let error = self
                    .run(|op| {
                        let index = i;
                        i += 1;
                        for after in [false, true] {
                            if faults.contains(&(index, after)) {
                                return Err(format!("fault {index} {after}").into());
                            }
                            if !after {
                                op.apply()?;
                            }
                        }
                        Ok(())
                    })
                    .unwrap_err();
                assert_eq!(
                    error.0,
                    faults
                        .iter()
                        .map(|(i, b)| format!("fault {i} {b}"))
                        .collect::<Vec<_>>()
                );
            }
        }

        impl Drop for Fixture {
            fn drop(&mut self) {
                fs::remove_dir_all(&self.root).unwrap();
            }
        }

        #[test]
        fn publication_saves_originals_and_links_only_the_selected_files() {
            let mut f = Fixture::new();
            let paths = std::mem::take(&mut f.paths);
            f.run(|_| panic!("empty selection")).unwrap();
            f.paths = paths;
            fs::write(f.live.join("unrelated"), b"stays").unwrap();
            let mut links = Vec::new();
            f.run(|op| {
                if let Change::Link(_, dst) = op {
                    assert!(f.base.join(A).is_file() && f.base.join(B).is_file());
                    links.push(dst.strip_prefix(&f.live).unwrap().to_owned());
                }
                op.apply()
            })
            .unwrap();
            assert_eq!(links, [A, B, C].map(PathBuf::from));
            for path in links {
                let src = f.staged.join(&path).metadata().unwrap();
                let dst = f.live.join(path).metadata().unwrap();
                assert_eq!(
                    (dst.dev(), dst.ino(), dst.nlink()),
                    (src.dev(), src.ino(), 2)
                );
            }
            assert_eq!(
                [A, B].map(|p| f.base.join(p).metadata().unwrap().ino()),
                f.old
            );
            fs::remove_dir_all(&f.staged).unwrap();
            fs::remove_dir_all(&f.base).unwrap();
            assert_eq!(
                fs::read(f.live.join(C)).unwrap(),
                format!("new {C}").as_bytes()
            );
            assert_eq!(fs::read(f.live.join("unrelated")).unwrap(), b"stays");
        }

        #[test]
        fn interrupts_before_and_after_every_mutation_preserve_the_reached_state() {
            // mkdir + rename for A,B then mkdir + link for A,B,C.
            for after in [false, true] {
                for i in 0..10 {
                    let f = Fixture::new();
                    f.injected(&[(i, after)]);
                    f.originals(2);
                    assert!(!f.live.join(C).parent().unwrap().exists());
                    for p in &f.paths {
                        assert_eq!(f.staged.join(p).metadata().unwrap().nlink(), 1);
                    }
                    f.run(|op| op.apply()).unwrap();
                }
                // Interrupted after link C. Unlink A,B,C, remove extra, restore A,B.
                for i in 10..16 {
                    let f = Fixture::new();
                    f.injected(&[(9, true), (i, after)]);
                    let completed = i + usize::from(after);
                    f.originals(if i < 14 { 2 } else { completed - 14 });
                    assert_eq!(f.live.join(C).exists(), completed < 13);
                    assert_eq!(f.live.join(C).parent().unwrap().exists(), completed < 14);
                }
            }
            let f = Fixture::new();
            f.injected(&[(9, true), (10, false), (11, false)]);
            for p in &f.paths {
                assert_eq!(f.live.join(p).metadata().unwrap().nlink(), 2);
            }
            assert!(f.base.join(A).exists() && f.base.join(B).exists());
        }

        #[test]
        fn both_preflights_reject_before_linking_and_restore_only_saved_files() {
            let f = Fixture::new();
            let dir = f.live.join(C).parent().unwrap().to_owned();
            symlink("D5", &dir).unwrap();
            let e = f.run(|_| panic!("unsafe parent")).unwrap_err();
            assert_eq!(
                e.0,
                [format!(
                    "ValueError: Actions continuation has an unsafe parent: {C}"
                )]
            );
            fs::remove_file(&dir).unwrap();
            fs::create_dir(&dir).unwrap();
            symlink("missing", f.live.join(C)).unwrap();
            let e = f.run(|_| panic!("dangling artifact")).unwrap_err();
            assert_eq!(
                e.0,
                [format!(
                    "ValueError: Actions continuation conflicts with a local artifact path: {C}"
                )]
            );
            fs::remove_file(f.live.join(C)).unwrap();
            fs::remove_dir(&dir).unwrap();
            for conflict in [A, C] {
                let e = f
                    .run(|op| {
                        assert!(!matches!(op, Change::Link(..)));
                        op.apply()?;
                        if matches!(op, Change::Rename(_, to) if to == f.base.join(B)) {
                            if conflict == A {
                                fs::write(f.live.join(A), b"other").unwrap();
                            } else {
                                symlink("D5", &dir).unwrap();
                            }
                        }
                        Ok(())
                    })
                    .unwrap_err();
                assert_eq!(
                    e.0,
                    [format!(
                        "ValueError: scoped restore conflicts with a local artifact path: {conflict}"
                    )]
                );
                f.originals(2);
            }
            assert!(dir.is_symlink());
            fs::remove_file(dir).unwrap();
            f.run(|op| op.apply()).unwrap();
        }

        #[test]
        fn nested_mkdir_reports_the_failing_ancestor_and_keeps_the_originals() {
            use rustix::io::Errno;
            let mut f = Fixture::new();
            let denied = f.live.join("lib/lean");
            let relative = Path::new("lib/lean/extra/nested/C.olean");
            let staged = f.staged.join(relative);
            fs::create_dir_all(staged.parent().unwrap()).unwrap();
            fs::rename(f.staged.join(C), &staged).unwrap();
            f.paths.remove(Path::new(C));
            f.paths.insert(relative.to_owned());
            let original = denied.metadata().unwrap().permissions();
            fs::set_permissions(&denied, fs::Permissions::from_mode(0o555)).unwrap();
            let result = f.run(|op| op.apply());
            fs::set_permissions(&denied, original).unwrap();
            if rustix::process::geteuid().is_root() && result.is_ok() {
                assert_eq!(staged.metadata().unwrap().nlink(), 2);
                return;
            }
            let extra = denied.join("extra");
            assert_eq!(
                result.unwrap_err().0,
                [
                    file_error(extra.join("nested").as_os_str(), Errno::NOENT.into()),
                    file_error(extra.as_os_str(), Errno::ACCESS.into()),
                ]
            );
            f.originals(2);
            assert!(!extra.exists());
            f.run(|op| op.apply()).unwrap();
            assert_eq!(staged.metadata().unwrap().nlink(), 2);
        }

        #[test]
        fn denied_parent_stops_the_first_pass_before_any_backup() {
            let mut f = Fixture::new();
            let dir = f.live.join("lib/lean/extra");
            fs::create_dir(&dir).unwrap();
            let relative = Path::new("lib/lean/extra/child/C.olean");
            let staged = f.staged.join(relative);
            fs::create_dir_all(staged.parent().unwrap()).unwrap();
            fs::rename(f.staged.join(C), &staged).unwrap();
            f.paths.remove(Path::new(C));
            f.paths.insert(relative.to_owned());
            let original = dir.metadata().unwrap().permissions();
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o000)).unwrap();
            let mut changes = 0;
            let result = f.run(|op| {
                changes += 1;
                op.apply()
            });
            fs::set_permissions(&dir, original).unwrap();
            if rustix::process::geteuid().is_root() && result.is_ok() {
                assert_eq!(staged.metadata().unwrap().nlink(), 2);
                return;
            }
            let child = dir.join("child");
            assert_eq!(
                result.unwrap_err().0,
                [file_error(
                    child.as_os_str(),
                    rustix::io::Errno::ACCESS.into()
                )]
            );
            assert_eq!(changes, 0);
            assert!(!f.base.exists());
            f.originals(2);
            f.run(|op| op.apply()).unwrap();
        }

        #[test]
        fn newer_predicates_allow_backup_then_recover_after_mkdir_denial() {
            let mut f = Fixture::new();
            let dir = f.live.join("lib/lean/locked");
            let path = Path::new("lib/lean/locked/child/C.olean");
            let staged = f.staged.join(path);
            fs::create_dir(&dir).unwrap();
            fs::create_dir_all(staged.parent().unwrap()).unwrap();
            fs::rename(f.staged.join(C), &staged).unwrap();
            f.paths.remove(Path::new(C));
            f.paths.insert(path.to_owned());
            let original = dir.metadata().unwrap().permissions();
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o000)).unwrap();
            let mut saved = 0;
            let semantics = Resolve::Python314;
            let result = install_continuation(
                &f.live,
                &f.staged,
                &f.paths,
                &f.base,
                semantics,
                &mut |op| {
                    op.apply_with(semantics)?;
                    if matches!(op, Change::Rename(_,dest) if dest.starts_with(&f.base)) {
                        saved += 1;
                    }
                    Ok(())
                },
            );
            fs::set_permissions(&dir, original).unwrap();
            assert_eq!(saved, 2);
            if rustix::process::geteuid().is_root() && result.is_ok() {
                assert_eq!(staged.metadata().unwrap().nlink(), 2);
                return;
            }
            assert_eq!(
                result.unwrap_err().0,
                [file_error(
                    dir.join("child").as_os_str(),
                    rustix::io::Errno::ACCESS.into()
                )]
            );
            f.originals(2);
            f.run(|op| op.apply()).unwrap();
        }

        #[test]
        fn missing_staged_file_reports_both_paths_and_restores_earlier_links() {
            let f = Fixture::new();
            let src = f.staged.join(B);
            let dst = f.live.join(B);
            fs::remove_file(&src).unwrap();
            let error = f.run(|op| op.apply()).unwrap_err();
            let missing = file_error(src.as_os_str(), rustix::io::Errno::NOENT.into());
            assert_eq!(
                error.0,
                [format!("{missing} -> {}", quoted(dst.as_os_str()))]
            );
            f.originals(2);
            assert_eq!(f.staged.join(A).metadata().unwrap().nlink(), 1);
            assert!(!f.live.join(C).parent().unwrap().exists());
        }

        #[test]
        fn interrupted_cleanup_preserves_the_cause_and_attempts_outer_recovery() {
            let f = Fixture::new();
            let src = f.staged.join(C);
            let dst = f.live.join(C);
            let error = f
                .run(|op| {
                    op.apply()?;
                    if matches!(op, Change::Link(_, to) if to == dst) {
                        fs::remove_file(&src).unwrap();
                        return Err("interrupted".to_owned().into());
                    }
                    Ok(())
                })
                .unwrap_err();
            assert_eq!(
                error.0,
                [
                    "interrupted".to_owned(),
                    file_error(src.as_os_str(), rustix::io::Errno::NOENT.into())
                ]
            );
            f.originals(2);
            assert_eq!(fs::read(dst).unwrap(), format!("new {C}").as_bytes());
        }

        #[test]
        fn first_conflict_uses_posix_components_and_surrogate_escaped_names() {
            use std::ffi::OsStr;
            let mut f = Fixture::new();
            let raw = PathBuf::from(OsStr::from_bytes(b"a/\xff"));
            f.paths = [PathBuf::from("a-b"), PathBuf::from("a/\u{e000}"), raw].into();
            fs::write(f.live.join("a"), b"blocked").unwrap();
            fs::create_dir(f.live.join("a-b")).unwrap();
            let error = f.run(|_| panic!("preflight")).unwrap_err();
            assert_eq!(
                error.0,
                [r"ValueError: Actions continuation has an unsafe parent: a/\udcff"]
            );
        }

        #[test]
        fn interrupted_cleanup_keeps_the_unvisited_peer_and_retries_in_place() {
            // Replay both set traversal orders observed with the isolated installer.
            for reverse in [false, true] {
                let f = Fixture::new();
                fs::remove_dir_all(&f.live).unwrap();
                let common = f.live.join("lib/lean");
                let mut peers = [common.join("D5"), common.join("extra")];
                if reverse {
                    peers.reverse();
                }
                let paths = [A, B, C].map(Path::new);
                for p in paths {
                    fs::create_dir_all(f.live.join(p).parent().unwrap()).unwrap();
                    fs::hard_link(f.staged.join(p), f.live.join(p)).unwrap();
                }
                // Put ancestors first in the input. Both deeper peers must
                // precede them, even when the first removal is interrupted.
                let missing = [
                    f.live.clone(),
                    common.clone(),
                    peers[0].clone(),
                    f.live.join("lib"),
                    peers[1].clone(),
                ];
                let err = rollback_links(
                    &f.live,
                    &f.staged,
                    &paths,
                    missing,
                    Resolve::Python312,
                    &mut |op| {
                        op.apply()?;
                        if let Change::Rmdir(p) = op {
                            assert_eq!(p, peers[0]);
                            return Err("second interrupt".to_owned().into());
                        }
                        Ok(())
                    },
                )
                .unwrap_err();
                assert_eq!(err.0, ["second interrupt"]);
                assert!(!peers[0].exists());
                assert!(peers[1].is_dir());
                for p in paths {
                    assert!(!lexists(&f.live.join(p)));
                    assert_eq!(f.staged.join(p).metadata().unwrap().nlink(), 1);
                }
                f.run(|op| op.apply()).unwrap();
                for p in paths {
                    assert_eq!(f.staged.join(p).metadata().unwrap().nlink(), 2);
                }
            }
        }

        #[test]
        fn rollback_keeps_foreign_entries_and_only_removes_new_empty_directories() {
            for case in ["foreign", "symlink", "nonempty", "existing", "absent"] {
                let f = Fixture::new();
                let dst = f.live.join(C);
                let dir = dst.parent().unwrap();
                if case == "existing" {
                    fs::create_dir(dir).unwrap();
                }
                if case == "absent" {
                    fs::remove_dir_all(&f.live).unwrap();
                }
                let e = f
                    .run(|op| {
                        op.apply()?;
                        if matches!(op, Change::Link(_, to) if to == dst) {
                            match case {
                                "foreign" => {
                                    fs::remove_file(&dst).unwrap();
                                    fs::copy(f.staged.join(C), &dst).unwrap();
                                }
                                "symlink" => {
                                    fs::remove_file(&dst).unwrap();
                                    symlink(f.staged.join(C), &dst).unwrap();
                                }
                                "nonempty" => fs::write(dir.join("keep"), b"stay").unwrap(),
                                _ => (),
                            }
                            return Err("interrupted".to_owned().into());
                        }
                        Ok(())
                    })
                    .unwrap_err();
                assert_eq!(e.0, ["interrupted"]);
                if case == "absent" {
                    assert!(!f.live.exists());
                    continue;
                }
                f.originals(2);
                assert!(dir.is_dir());
                assert_eq!(lexists(&dst), matches!(case, "foreign" | "symlink"));
                assert_eq!(dst.is_symlink(), case == "symlink");
                assert_eq!(dir.join("keep").exists(), case == "nonempty");
            }
        }
    }
}
