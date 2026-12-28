//! Optional Lake files observed from an open directory during a concurrent build.
#![cfg(not(verus_keep_ghost))]
use rustix::fs::{self, AtFlags, FileType, Mode, OFlags};
use rustix::io::Errno;
use std::fs::File;
use std::io::Read;
use std::path::Path;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// A concurrent build can remove a component or replace it with a link.
fn optional<T>(result: std::result::Result<T, Errno>) -> Result<Option<T>> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(Errno::NOENT | Errno::NOTDIR | Errno::LOOP) => Ok(None),
        Err(error) => Err(error.into()),
    }
}

pub(crate) fn directory(root: &File, path: &Path) -> Result<Option<File>> {
    let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
    let mut dir = root.try_clone()?;
    for part in path {
        let Some(fd) = optional(fs::openat(&dir, part, flags, Mode::empty()))? else {
            return Ok(None);
        };
        dir = File::from(fd);
    }
    Ok(Some(dir))
}

pub(crate) fn stat(dir: &File, name: &str) -> Result<Option<fs::Stat>> {
    optional(fs::statat(dir, name, AtFlags::SYMLINK_NOFOLLOW))
}

pub(crate) fn regular(dir: &File, name: &str) -> Result<Option<fs::Stat>> {
    Ok(stat(dir, name)?.filter(|s| FileType::from_raw_mode(s.st_mode) == FileType::RegularFile))
}

pub(crate) fn contents(dir: &File, name: &str) -> Result<Option<Vec<u8>>> {
    let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
    let Some(fd) = optional(fs::openat(dir, name, flags, Mode::empty()))? else {
        return Ok(None);
    };
    let mut file = File::from(fd);
    if !file.metadata()?.is_file() {
        return Ok(None);
    }
    let mut data = Vec::new();
    file.read_to_end(&mut data)?;
    Ok(Some(data))
}

// Optional publication inputs can be absent during a concurrent Lake build.
// Walk from a pinned directory, never follow a link, and check the actual
// open descriptor too, in case a regular file was replaced after stat.
pub(crate) fn optional_file(root: &Path, parent: &Path, name: &str) -> Option<Vec<u8>> {
    let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
    let root = File::from(fs::open(root, flags, Mode::empty()).ok()?);
    let dir = directory(&root, parent).ok()??;
    regular(&dir, name).ok()??;
    contents(&dir, name).ok()?
}
