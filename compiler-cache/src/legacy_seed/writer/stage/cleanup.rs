//! Remove one owned staging tree while the writer still holds the install guard.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Recovery {
    Gone,
    Fail,
    Repair,
}

// The first failure below the rmtree root starts a fresh rmtree at that
// entry. Failure at a root gets one repeated invocation, never a third.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r is Gone) == missing,
    (r is Repair) == (!missing && denied && !repeated),
    (r is Fail) == (!missing && (!denied || repeated)),
))]
fn recovery(missing: bool, denied: bool, repeated: bool) -> Recovery {
    if missing {
        Recovery::Gone
    } else if denied && !repeated {
        Recovery::Repair
    } else {
        Recovery::Fail
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(retry => ensures
    retry == (directory && (denied || is_dir)),
))]
fn retry_tree(directory: bool, denied: bool, is_dir: bool) -> bool {
    directory && (denied || is_dir)
}

// In 3.12 the callback retries a descendant by basename relative to its
// parent's descriptor. The 3.14 callback retains the full diagnostic path.
#[cfg_attr(verus_keep_ghost, verus_spec(short => ensures short == (child && python312)))]
fn by_name(child: bool, python312: bool) -> bool {
    child && python312
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (directory || (regular && links == 1)),
))]
fn may_reset(directory: bool, regular: bool, links: u64) -> bool {
    directory || (regular && links == 1)
}

#[cfg(test)]
pub(super) use runtime::create;

#[cfg(test)]
mod runtime {
    use super::super::super::{CONTEXT, Result};
    use super::{Recovery, by_name, may_reset, recovery, retry_tree};
    use crate::actions_identity::runtime::file_error;
    use crate::actions_stage::guard::Resolve;
    use rustix::fs::{
        AtFlags, CWD, Dir, FileType, Mode, OFlags, Stat, fchmod, fstat, openat, statat, unlinkat,
    };
    use std::ffi::OsStr;
    use std::fs::File;
    use std::io::{self, ErrorKind};
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};
    use std::rc::Rc;

    const OPEN: OFlags = OFlags::CLOEXEC
        .union(OFlags::NOFOLLOW)
        .union(OFlags::NONBLOCK);
    const DIRECTORY: OFlags = OPEN.union(OFlags::DIRECTORY);
    const OWNER: Mode = Mode::from_raw_mode(0o700);

    #[derive(Clone, Copy, Debug, PartialEq)]
    enum Op {
        Open,
        Unlink,
        Rmdir,
    }

    // Every filesystem operation below the anchor uses one component.
    // The path string is only for diagnostics and locating that component.
    struct Parent {
        dir: File,
        origin: Option<Entry>,
    }

    #[derive(Clone)]
    struct Entry {
        parent: Rc<Parent>,
        path: PathBuf,
        id: (u64, u64),
        kind: FileType,
    }

    fn identity(stat: &Stat) -> (u64, u64) {
        (stat.st_dev as u64, stat.st_ino as u64)
    }

    fn changed() -> io::Error {
        io::Error::other("private cleanup entry changed")
    }

    fn diagnostic(path: &Path, e: io::Error) -> String {
        if e.raw_os_error().is_none() {
            format!("{e}: {}", path.display())
        } else {
            file_error(path.as_os_str(), e)
        }
    }

    fn search() -> OFlags {
        // Searching a parent need not grant permission to list it.
        #[cfg(target_os = "macos")]
        let flags = DIRECTORY | OFlags::from_bits_retain(libc::O_SEARCH as _);
        #[cfg(target_os = "linux")]
        let flags = DIRECTORY | OFlags::PATH;
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        let flags = DIRECTORY | OFlags::RDONLY;
        flags
    }

    fn anchor(lake: &Path) -> io::Result<Rc<Parent>> {
        // The preparation path may have a symlink in an ancestor. Only the
        // Lake directory itself must not be a link. Keep its descriptor from
        // creation until removal, even if the caller's path later changes.
        let dir = File::from(openat(CWD, lake, search(), Mode::empty())?);
        Ok(Rc::new(Parent { dir, origin: None }))
    }

    pub(crate) fn create(
        lake: &Path,
        semantics: Resolve,
    ) -> Result<(PathBuf, impl FnOnce() -> Result<()> + use<>)> {
        create_with(lake, semantics, |entry| entry.open(search()))
    }

    fn create_with<F: FnOnce(&Entry) -> io::Result<File>>(
        lake: &Path,
        semantics: Resolve,
        hold: F,
    ) -> Result<(PathBuf, impl FnOnce() -> Result<()> + use<F>)> {
        let parent = anchor(lake).map_err(|e| diagnostic(lake, e))?;
        for _ in 0..libc::TMP_MAX {
            let name = format!(".shards-{}", super::super::super::marker::suffix());
            let path = lake.join(&name);
            match rustix::fs::mkdirat(&parent.dir, name.as_str(), OWNER) {
                Ok(()) => {
                    let entry =
                        Entry::new(parent, path.clone()).map_err(|e| diagnostic(&path, e))?;
                    if entry.kind != FileType::Directory {
                        return Err(changed().into());
                    }
                    // Retain the opened directory so its inode cannot be
                    // reused if it is removed before the cleanup callback.
                    let held = match hold(&entry) {
                        Ok(file) => file,
                        Err(e) => {
                            // No contents have been staged yet. Never recurse
                            // or remove an unrecognized replacement here.
                            let first = diagnostic(&path, e);
                            return match entry.unlink(true) {
                                Err(last) if last.kind() != ErrorKind::NotFound => {
                                    Err(format!("{first}{CONTEXT}{}", diagnostic(&path, last))
                                        .into())
                                }
                                _ => Err(first.into()),
                            };
                        }
                    };
                    return Ok((path, move || {
                        let _held = held;
                        remove(entry, semantics, |_, _| Ok(()))
                    }));
                }
                Err(rustix::io::Errno::EXIST) => continue,
                Err(e) => return Err(diagnostic(&path, e.into()).into()),
            }
        }
        Err("FileExistsError: [Errno 17] No usable temporary directory name found".into())
    }

    impl Entry {
        fn new(parent: Rc<Parent>, path: PathBuf) -> io::Result<Self> {
            let name = path.file_name().ok_or_else(changed)?;
            let stat = statat(&parent.dir, name, AtFlags::SYMLINK_NOFOLLOW)?;
            let kind = FileType::from_raw_mode(stat.st_mode);
            if kind == FileType::Directory && stat.st_dev != fstat(&parent.dir)?.st_dev {
                return Err(changed());
            }
            Ok(Self {
                parent,
                path,
                id: identity(&stat),
                kind,
            })
        }

        fn name(&self) -> &OsStr {
            self.path.file_name().expect("validated component")
        }

        fn verify(&self) -> io::Result<()> {
            let mut entry = Some(self);
            while let Some(item) = entry {
                let stat = statat(&item.parent.dir, item.name(), AtFlags::SYMLINK_NOFOLLOW)?;
                if item.id != identity(&stat) || item.kind != FileType::from_raw_mode(stat.st_mode)
                {
                    return Err(changed());
                }
                entry = item.parent.origin.as_ref();
            }
            Ok(())
        }

        fn open(&self, flags: OFlags) -> io::Result<File> {
            let file = File::from(openat(&self.parent.dir, self.name(), flags, Mode::empty())?);
            if self.id != identity(&fstat(&file)?) {
                return Err(changed());
            }
            Ok(file)
        }

        fn unlink(&self, directory: bool) -> io::Result<()> {
            // A leaf from scandir can be unlinked without metadata access.
            // Check its owned parent chain. unlinkat never follows that leaf,
            // and a replacement directory cannot be removed as a file.
            if self.kind == FileType::Directory {
                self.verify()?;
            } else {
                self.parent.origin.as_ref().ok_or_else(changed)?.verify()?;
            }
            let flags = if directory {
                AtFlags::REMOVEDIR
            } else {
                AtFlags::empty()
            };
            Ok(unlinkat(&self.parent.dir, self.name(), flags)?)
        }

        fn repair(&mut self, child: bool) -> io::Result<()> {
            // The outer .lake is not owned. Never chmod a link or a product
            // which may have been hard-linked into the published build.
            if child {
                self.parent.origin.as_ref().ok_or_else(changed)?.verify()?;
                reset(&self.parent.dir)?;
            }
            if self.kind == FileType::Unknown {
                // An unsearchable parent may have hidden the type during
                // enumeration. Match the original dirent before any reset.
                let found = Self::new(self.parent.clone(), self.path.clone())?;
                if found.id != self.id {
                    return Err(changed());
                }
                self.kind = found.kind;
            }
            self.verify()?;
            let directory = self.kind == FileType::Directory;
            let regular = self.kind == FileType::RegularFile;
            let stat = statat(&self.parent.dir, self.name(), AtFlags::SYMLINK_NOFOLLOW)?;
            if !may_reset(directory, regular, stat.st_nlink as u64) {
                return Ok(());
            }
            let flags = if directory { DIRECTORY } else { OPEN };
            let file = match self.open(flags | OFlags::RDONLY) {
                Ok(file) => file,
                Err(e) if regular && e.kind() == ErrorKind::PermissionDenied => {
                    // The owned parent is now writable. Unlink needs no
                    // read access to the leaf, even for a mode-zero file.
                    return self.verify();
                }
                Err(e) if e.kind() == ErrorKind::PermissionDenied && directory => {
                    // Never turn a failed open into a path-based chmod.
                    let dir = self.open(search())?;
                    self.verify()?;
                    #[cfg(target_os = "linux")]
                    return Ok(rustix::fs::chmodat(&dir, "", OWNER, AtFlags::EMPTY_PATH)?);
                    #[cfg(not(target_os = "linux"))]
                    return reset(&dir);
                }
                Err(e) => return Err(e),
            };
            self.verify()?;
            if may_reset(directory, regular, fstat(&file)?.st_nlink as u64) {
                reset(&file)?;
            }
            Ok(())
        }
    }

    fn reset(file: &File) -> io::Result<()> {
        #[cfg(target_os = "macos")]
        {
            use std::os::fd::AsRawFd;
            // SAFETY: file owns the descriptor throughout the syscall.
            if fstat(file)?.st_flags != 0 && unsafe { libc::fchflags(file.as_raw_fd(), 0) } != 0 {
                return Err(io::Error::last_os_error());
            }
        }
        Ok(fchmod(file, OWNER)?)
    }

    struct Task {
        entry: Entry,
        op: Op,
        child: bool,
        repeated: bool,
        depth: usize,
    }

    impl Task {
        fn run(&self, stack: &mut Vec<Task>) -> io::Result<()> {
            let entry = &self.entry;
            match self.op {
                Op::Rmdir => return entry.unlink(true),
                Op::Unlink => return entry.unlink(false),
                Op::Open => (),
            }
            entry.verify()?;
            let dir = entry.open(DIRECTORY | OFlags::RDONLY)?;
            let parent = Rc::new(Parent {
                dir,
                origin: Some(entry.clone()),
            });
            let mut files = Vec::new();
            let mut dirs = Vec::new();
            // Reopening "." requires search permission. This fresh fd
            // belongs to the walk, so its listing can share the offset.
            for item in Dir::new(parent.dir.try_clone()?)? {
                let item = item?;
                let name = item.file_name().to_bytes();
                if matches!(name, b"." | b"..") {
                    continue;
                }
                let path = entry.path.join(OsStr::from_bytes(name));
                // Defer directory metadata to its own Open task. A denial
                // there belongs to that child, after the sibling unlinks.
                // For an unknown d_type, match the observer's is_dir
                // fallback to unlink. A failed lookup never grants permission
                // to follow the entry or reset it by path.
                let mut child = Entry {
                    parent: parent.clone(),
                    path,
                    id: (entry.id.0, item.ino() as u64),
                    kind: item.file_type(),
                };
                if child.kind == FileType::Unknown {
                    match Entry::new(parent.clone(), child.path.clone()) {
                        Ok(found) if found.id == child.id => child = found,
                        Err(e) if e.kind() == ErrorKind::NotFound => continue,
                        _ => {}
                    }
                }
                if child.kind == FileType::Directory {
                    dirs.push(child);
                } else {
                    files.push(child);
                }
            }
            // shutil unlinks leaves in scandir order before popping child
            // directories from its stack. Close the directory before rmdir.
            stack.push(Task {
                entry: entry.clone(),
                op: Op::Rmdir,
                ..*self
            });
            for entry in dirs.into_iter().chain(files.into_iter().rev()) {
                let op = if entry.kind == FileType::Directory {
                    Op::Open
                } else {
                    Op::Unlink
                };
                stack.push(Task {
                    entry,
                    op,
                    child: true,
                    repeated: false,
                    depth: self.depth,
                });
            }
            Ok(())
        }
    }

    fn clean(
        private: &Path,
        semantics: Resolve,
        before: impl FnMut(Op, &Path) -> io::Result<()>,
    ) -> Result<()> {
        let base = private.parent().ok_or("missing private cleanup parent")?;
        let open = || Entry::new(anchor(base)?, private.to_owned());
        let entry = match open() {
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(diagnostic(private, e).into()),
            Ok(e) if e.kind != FileType::Directory => {
                return Err("private cleanup requires a directory".into());
            }
            Ok(e) => e,
        };
        remove(entry, semantics, before)
    }

    fn remove(
        entry: Entry,
        semantics: Resolve,
        mut before: impl FnMut(Op, &Path) -> io::Result<()>,
    ) -> Result<()> {
        let mut stack = vec![Task {
            entry,
            op: Op::Open,
            child: false,
            repeated: false,
            depth: 0,
        }];
        let mut errors = Vec::new();
        while let Some(task) = stack.pop() {
            // Discard only causes belonging to already recovered siblings.
            errors.truncate(task.depth);
            let path = &task.entry.path;
            let Err(e) = before(task.op, path).and_then(|()| task.run(&mut stack)) else {
                continue;
            };
            match recovery(
                e.kind() == ErrorKind::NotFound,
                e.kind() == ErrorKind::PermissionDenied,
                task.repeated,
            ) {
                Recovery::Gone => continue,
                Recovery::Fail => {
                    errors.push(diagnostic(path, e));
                    return Err(errors.join(CONTEXT).into());
                }
                Recovery::Repair => errors.push(diagnostic(path, e)),
            }
            let mut entry = task.entry;
            if by_name(task.child, matches!(semantics, Resolve::Python312)) {
                entry.path = PathBuf::from(entry.name());
            }
            if let Err(e) = entry.repair(task.child) {
                if e.kind() == ErrorKind::NotFound {
                    continue;
                }
                errors.push(diagnostic(&entry.path, e));
                return Err(errors.join(CONTEXT).into());
            }
            let Err(e) = before(Op::Unlink, &entry.path).and_then(|()| entry.unlink(false)) else {
                continue;
            };
            if e.kind() == ErrorKind::NotFound {
                continue;
            }
            let again = retry_tree(
                entry.kind == FileType::Directory,
                e.kind() == ErrorKind::PermissionDenied,
                e.kind() == ErrorKind::IsADirectory,
            );
            errors.push(diagnostic(&entry.path, e));
            if !again {
                return Err(errors.join(CONTEXT).into());
            }
            stack.push(Task {
                entry,
                op: Op::Open,
                child: false,
                repeated: !task.child,
                depth: errors.len(),
            });
        }
        Ok(())
    }

    fn remove_private(private: &Path, semantics: Resolve) -> Result<()> {
        clean(private, semantics, |_, _| Ok(()))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::actions_stage::guard::Resolve::{Python312, Python314};
        use std::fs::{self, Permissions};
        use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};

        struct Tree(PathBuf);

        impl Tree {
            fn new() -> Self {
                let root = std::env::temp_dir()
                    .canonicalize()
                    .unwrap()
                    .join(uuid::Uuid::new_v4().to_string());
                fs::create_dir(&root).unwrap();
                Self(root)
            }
            fn stage(&self) -> PathBuf {
                let private = self.0.join(".shards-test");
                fs::create_dir(&private).unwrap();
                set(&private, 0o700);
                private
            }
        }

        impl Drop for Tree {
            fn drop(&mut self) {
                fs::remove_dir_all(&self.0).unwrap();
            }
        }

        fn set(path: &Path, bits: u32) {
            fs::set_permissions(path, Permissions::from_mode(bits)).unwrap();
        }

        fn mode(path: &Path) -> u32 {
            fs::metadata(path).unwrap().mode() & 0o777
        }

        fn denied() -> io::Error {
            io::Error::from_raw_os_error(libc::EPERM)
        }

        #[test]
        fn failed_hold_removes_only_the_identified_empty_directory() -> Result<()> {
            for swap in [false, true] {
                let f = Tree::new();
                let moved = f.0.join("moved");
                let mut name = PathBuf::new();
                let exhausted = || io::Error::from_raw_os_error(libc::EMFILE);
                let result = create_with(&f.0, Python312, |entry| {
                    name = entry.path.clone();
                    if swap {
                        fs::rename(&name, &moved)?;
                        fs::create_dir(&name)?;
                    }
                    Err(exhausted())
                });
                let error = result
                    .err()
                    .expect("failed descriptor acquisition")
                    .to_string();
                assert_eq!(
                    error.split(CONTEXT).next().unwrap(),
                    diagnostic(&name, exhausted())
                );
                assert_eq!(name.exists(), swap);
                assert_eq!(moved.exists(), swap);
            }
            Ok(())
        }

        #[test]
        fn listing_does_not_require_child_metadata_before_unlinking_siblings() -> Result<()> {
            let f = Tree::new();
            let private = f.stage();
            let child = private.join("locked");
            fs::create_dir(&child)?;
            fs::write(private.join("file"), "staged")?;
            let task = Task {
                entry: Entry::new(anchor(&f.0)?, private.clone())?,
                op: Op::Open,
                child: false,
                repeated: false,
                depth: 0,
            };
            let mut stack = Vec::new();
            set(&private, 0o400);
            let listed = task.run(&mut stack);
            set(&private, 0o700);
            listed?;
            assert_eq!(stack.pop().unwrap().op, Op::Unlink);
            let next = stack.pop().unwrap();
            assert_eq!(next.entry.path, child);
            assert_eq!(next.op, Op::Open);
            Ok(())
        }

        #[test]
        fn child_metadata_failure_belongs_to_the_child_after_sibling_unlink() -> Result<()> {
            let f = Tree::new();
            let private = f.stage();
            let lib = private.join("lib");
            let child = lib.join("locked");
            let leaf = lib.join("file");
            fs::create_dir_all(&child)?;
            fs::write(&leaf, "staged")?;
            let failure = || io::Error::from_raw_os_error(libc::EIO);
            let result = clean(&private, Python314, |op, path| {
                if op == Op::Open && path == child {
                    return Err(failure());
                }
                Ok(())
            });
            assert_eq!(
                result.unwrap_err().to_string(),
                diagnostic(&child, failure())
            );
            assert!(!leaf.exists());
            assert!(child.is_dir());
            remove_private(&private, Python314)
        }

        #[test]
        fn unknown_type_after_parent_repair_still_requires_the_same_inode() -> Result<()> {
            for swap in [false, true] {
                let f = Tree::new();
                let private = f.stage();
                let origin = Entry::new(anchor(&f.0)?, private.clone())?;
                let parent = Rc::new(Parent {
                    dir: origin.open(DIRECTORY | OFlags::RDONLY)?,
                    origin: Some(origin),
                });
                let path = private.join("unknown");
                fs::write(&path, "old")?;
                let mut child = Entry::new(parent, path.clone())?;
                child.kind = FileType::Unknown;
                if swap {
                    fs::rename(&path, private.join("old"))?;
                    fs::write(&path, "new")?;
                    set(&path, 0o400);
                }
                set(&private, 0o400);
                let repaired = child.repair(true);
                if swap {
                    assert_eq!(repaired.unwrap_err().to_string(), changed().to_string());
                    assert_eq!(mode(&path), 0o400);
                } else {
                    repaired?;
                    child.unlink(false)?;
                    assert!(!path.exists());
                }
            }
            Ok(())
        }

        #[test]
        fn cleanup_does_not_adopt_a_replacement_root() -> Result<()> {
            let f = Tree::new();
            let (private, cleanup) = create(&f.0, Python312)?;
            let moved = f.0.join("original");
            fs::rename(&private, &moved)?;
            fs::create_dir(&private)?;
            fs::write(private.join("replacement"), "keep")?;
            assert!(
                cleanup()
                    .unwrap_err()
                    .to_string()
                    .contains("private cleanup entry changed")
            );
            assert!(moved.is_dir());
            assert_eq!(fs::read(private.join("replacement"))?, b"keep");
            Ok(())
        }

        #[test]
        fn changed_ancestor_still_cleans_the_owned_tree_only() -> Result<()> {
            let f = Tree::new();
            let lake = f.0.join(".lake");
            fs::create_dir(&lake)?;
            let (private, cleanup) = create(&lake, Python314)?;
            let moved = f.0.join("moved");
            fs::rename(&lake, &moved)?;
            fs::create_dir_all(&private)?;
            fs::write(private.join("different"), "keep")?;
            cleanup()?;
            assert_eq!(fs::read_dir(moved)?.count(), 0);
            assert_eq!(fs::read(private.join("different"))?, b"keep");
            Ok(())
        }

        #[test]
        fn root_denial_retries_once_and_preserves_the_build() -> Result<()> {
            for committed in [false, true] {
                let f = Tree::new();
                let private = f.stage();
                let build = f.0.join("build");
                let unpacked = private.join("unpacked");
                fs::create_dir(&build)?;
                fs::create_dir(&unpacked)?;
                fs::write(unpacked.join("product"), "content")?;
                if committed {
                    fs::rename(&unpacked, &build)?;
                }
                let before = (mode(&f.0), fs::metadata(&build)?.ino());
                let mut calls = Vec::new();
                let result = clean(&private, Python312, |op, p| {
                    if p == private {
                        calls.push(op);
                        if op != Op::Open {
                            return Err(denied());
                        }
                    }
                    Ok(())
                });
                let error = file_error(private.as_os_str(), denied());
                assert_eq!(
                    result.unwrap_err().to_string(),
                    vec![error; 3].join(CONTEXT)
                );
                assert_eq!(
                    calls,
                    [Op::Open, Op::Rmdir, Op::Unlink, Op::Open, Op::Rmdir]
                );
                assert_eq!(fs::read_dir(&private)?.count(), 0);
                assert_eq!(mode(&private), 0o700);
                assert_eq!(before, (mode(&f.0), fs::metadata(&build)?.ino()));
                remove_private(&private, Python312)?;
                assert!(!private.exists());
                remove_private(&private, Python312)?;
                assert_eq!(fs::read_dir(&build)?.count(), usize::from(committed));
                if committed {
                    assert_eq!(fs::read(build.join("product"))?, b"content");
                }
            }
            Ok(())
        }

        #[test]
        fn nested_denial_retains_each_error_and_only_repairs_its_own_parent() -> Result<()> {
            for semantics in [Python312, Python314] {
                let f = Tree::new();
                let private = f.stage();
                let unpacked = private.join("unpacked");
                let lib = unpacked.join("lib");
                let locked = lib.join("locked");
                fs::create_dir_all(&locked)?;
                fs::write(locked.join("x.txt"), "bytes")?;
                for dir in [&unpacked, &lib, &locked] {
                    set(dir, 0o755);
                }
                let mut calls = Vec::new();
                let result = clean(&private, semantics, |op, p| {
                    if p.ends_with("locked") {
                        calls.push(op);
                        return Err(denied());
                    }
                    Ok(())
                });
                let short = match semantics {
                    Python312 => Path::new("locked"),
                    Python314 => &locked,
                };
                let mut expected = vec![file_error(locked.as_os_str(), denied())];
                expected.extend(vec![file_error(short.as_os_str(), denied()); 4]);
                assert_eq!(result.unwrap_err().to_string(), expected.join(CONTEXT));
                assert_eq!(
                    calls,
                    [Op::Open, Op::Unlink, Op::Open, Op::Unlink, Op::Open]
                );
                assert_eq!(
                    (mode(&unpacked), mode(&lib), mode(&locked)),
                    (0o755, 0o700, 0o700)
                );
                assert_eq!(fs::read(locked.join("x.txt"))?, b"bytes");
                remove_private(&private, semantics)?;
                assert!(!private.exists());
            }
            Ok(())
        }

        #[test]
        fn retrying_a_leaf_does_not_chmod_a_linked_product_or_follow_links() -> Result<()> {
            let f = Tree::new();
            let private = f.stage();
            let build = f.0.join("build");
            fs::create_dir(&build)?;
            let product = build.join("x");
            fs::write(&product, "outside")?;
            set(&product, 0o440);
            let staged = private.join("x");
            fs::hard_link(&product, &staged)?;
            symlink(&build, private.join("alias"))?;
            symlink("missing", private.join("broken"))?;
            symlink(&product, private.join("file"))?;
            let original = (mode(&build), fs::metadata(&product)?.ino());
            let mut attempts = 0;
            clean(&private, Python314, |op, p| {
                if op == Op::Unlink && p.ends_with("x") {
                    attempts += 1;
                    if attempts == 1 {
                        return Err(denied());
                    }
                }
                Ok(())
            })?;
            assert_eq!(attempts, 2);
            assert!(!private.exists());
            assert_eq!((mode(&build), fs::metadata(&product)?.ino()), original);
            assert_eq!(mode(&product), 0o440);
            assert_eq!(fs::read(product)?, b"outside");
            Ok(())
        }

        #[test]
        fn a_recovered_child_is_not_the_cause_of_an_unrelated_failure() -> Result<()> {
            let f = Tree::new();
            let private = f.stage();
            let child = private.join("base");
            fs::create_dir(&child)?;
            fs::write(child.join("old"), "saved")?;
            let mut first = true;
            let result = clean(&private, Python314, |op, p| {
                if p == child && op == Op::Open && first {
                    first = false;
                    return Err(denied());
                }
                if p == private && op == Op::Rmdir {
                    return Err(io::Error::from_raw_os_error(libc::EIO));
                }
                Ok(())
            });
            assert!(!first && !child.exists());
            assert_eq!(
                result.unwrap_err().to_string(),
                file_error(private.as_os_str(), io::Error::from_raw_os_error(libc::EIO))
            );
            remove_private(&private, Python314)
        }

        #[test]
        fn replacing_an_open_directory_with_a_link_stops_before_unlink() -> Result<()> {
            let f = Tree::new();
            let private = f.stage();
            let dir = private.join("unpacked");
            let moved = f.0.join("moved");
            let outside = f.0.join("outside");
            for d in [&dir, &outside] {
                fs::create_dir(d)?;
                fs::write(d.join("x"), "kept")?;
            }
            let mut swapped = false;
            let result = clean(&private, Python312, |op, p| {
                if op == Op::Unlink && p.ends_with("x") {
                    fs::rename(&dir, &moved)?;
                    symlink(&outside, &dir)?;
                    swapped = true;
                }
                Ok(())
            });
            assert!(swapped);
            assert!(
                result
                    .unwrap_err()
                    .to_string()
                    .starts_with("private cleanup entry changed: ")
            );
            assert!(remove_private(&dir, Python314).is_err());
            assert!(remove_private(&dir.join("x"), Python314).is_err());
            assert!(dir.is_symlink());
            remove_private(&private, Python312)?;
            for d in [&moved, &outside] {
                assert_eq!(fs::read(d.join("x"))?, b"kept");
            }
            Ok(())
        }

        #[test]
        fn read_only_directory_and_an_unreadable_leaf_are_cleaned_in_place() -> Result<()> {
            for semantics in [Python312, Python314] {
                for linked in [false, true] {
                    check_unreadable_leaf(semantics, linked)?;
                }
            }
            Ok(())
        }

        fn check_unreadable_leaf(semantics: Resolve, linked: bool) -> Result<()> {
            let f = Tree::new();
            let private = f.stage();
            let dir = private.join("lib");
            fs::create_dir(&dir)?;
            let path = dir.join("x");
            fs::write(&path, "content")?;
            set(&path, 0o000);
            let published = f.0.join("published");
            let id = fs::metadata(&path)?.ino();
            if linked {
                fs::hard_link(&path, &published)?;
            }
            set(&dir, 0o500);
            remove_private(&private, semantics)?;
            assert!(!private.exists());
            if linked {
                assert_eq!(fs::metadata(&published)?.ino(), id);
                assert_eq!(mode(&published), 0);
            }
            Ok(())
        }
    }
}
