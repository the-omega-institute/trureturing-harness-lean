//! Project the Golden inputs while preserving the full working path inventory.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(read => ensures
    read == (policy || fixed || (lean && (all || interface)))
))]
fn requested(policy: bool, fixed: bool, lean: bool, all: bool, interface: bool) -> bool {
    policy || fixed || (lean && (all || interface))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && same_device && same_inode)
))]
fn stable(regular: bool, same_device: bool, same_inode: bool) -> bool {
    regular && same_device && same_inode
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::{capture, header_sources, snapshot, validate_policy};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::*;
    use base64::{engine::general_purpose::STANDARD, Engine};
    use rustix::fs::{self, AtFlags, FileType, Mode, OFlags};
    use rustix::io::Errno;
    use serde::Serialize;
    use std::fs::File;
    use std::io::{Read, Write};
    use std::os::unix::fs::MetadataExt;
    use std::process::{Command, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const READ: OFlags = OFlags::RDONLY
        .union(OFlags::NOFOLLOW)
        .union(OFlags::NONBLOCK)
        .union(OFlags::CLOEXEC);

    #[derive(Serialize)]
    pub(crate) struct Entry {
        pub path: String,
        index: Option<String>,
        pub mode: Option<&'static str>,
        pub body: Option<String>,
    }

    fn policy(path: &str) -> bool {
        if path == "Meta/FILEMAP.toml" {
            return true;
        }
        path.strip_prefix("Meta/FILEMAP.")
            .and_then(|name| name.strip_suffix(".toml"))
            .is_some_and(|name| {
                name.split('.').all(|part| {
                    let mut bytes = part.bytes();
                    matches!(bytes.next(), Some(b'a'..=b'z'))
                        && bytes.all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
                })
            })
    }

    fn selected(path: &str, all: bool) -> bool {
        requested(
            policy(path),
            matches!(
                path,
                "D5/X_Assumptions/REGISTRY.md"
                    | "lean-toolchain"
                    | "lakefile.toml"
                    | "lake-manifest.json"
                    | "lean-report-inputs.json"
            ) || path.starts_with("Golden/Frozen/state/"),
            path.ends_with(".lean"),
            all,
            path.starts_with("tools/lean-inspector-interface/"),
        )
    }

    fn directory(root: &File, prefix: &str) -> Result<Option<File>> {
        let mut dir = root.try_clone()?;
        for part in prefix.split('/').filter(|s| !s.is_empty()) {
            match fs::openat(&dir, part, READ | OFlags::DIRECTORY, Mode::empty()) {
                Ok(fd) => dir = File::from(fd),
                Err(Errno::NOENT) => return Ok(None),
                Err(error) => return Err(error.into()),
            }
        }
        Ok(Some(dir))
    }

    fn inspect(
        dir: &File,
        name: &str,
        path: &str,
        all: bool,
        header: bool,
    ) -> Result<(Option<&'static str>, Option<String>)> {
        let stat = match fs::statat(dir, name, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(value) => value,
            Err(Errno::NOENT) => return Ok((None, None)),
            Err(error) => return Err(error.into()),
        };
        match FileType::from_raw_mode(stat.st_mode) {
            FileType::Symlink => {
                let target = fs::readlinkat(dir, name, Vec::new())?;
                let bytes = target.to_str()?.as_bytes();
                Ok((Some("120000"), Some(STANDARD.encode(bytes))))
            }
            FileType::RegularFile => {
                let mode = if stat.st_mode & 0o111 != 0 {
                    "100755"
                } else {
                    "100644"
                };
                if !header && !selected(path, all) {
                    return Ok((Some(mode), None));
                }
                let mut file = File::from(fs::openat(dir, name, READ, Mode::empty())?);
                let loaded = file.metadata()?;
                if !stable(
                    loaded.is_file(),
                    loaded.dev() == stat.st_dev as u64,
                    loaded.ino() == stat.st_ino as u64,
                ) {
                    return Err("repository input changed during read".into());
                }
                let mut bytes = Vec::new();
                file.read_to_end(&mut bytes)?;
                Ok((Some(mode), Some(STANDARD.encode(bytes))))
            }
            _ => Err("non-regular repository entry".into()),
        }
    }

    fn check_links(entries: &[Entry]) -> Result<()> {
        if !entries.iter().any(|row| row.mode == Some("120000")) {
            return Ok(());
        }
        let mut regular = Vec::new();
        let mut links = Vec::new();
        let mut documents = Vec::new();
        for row in entries.iter().filter(|row| row.mode.is_some()) {
            let pair = || -> Result<_> {
                let body = row.body.as_ref().ok_or("missing link or FILEMAP bytes")?;
                Ok((&row.path, String::from_utf8(STANDARD.decode(body)?)?))
            };
            if row.mode == Some("120000") {
                links.push(pair()?);
            } else {
                regular.push(&row.path);
                if policy(&row.path) {
                    documents.push(pair()?);
                }
            }
        }
        run_checker(
            "filemap-snapshot-links",
            &serde_json::json!({
                "regular": regular, "links": links, "documents": documents
            }),
        )
    }

    pub fn validate_policy(sources: &std::collections::BTreeMap<String, String>) -> Result<()> {
        let documents: Vec<_> = sources
            .iter()
            .filter(|(path, _)| policy(path) || *path == "Meta/domains.yaml")
            .collect();
        run_checker(
            "filemap-snapshot-policy",
            &serde_json::json!({"documents": documents}),
        )
    }

    fn run_checker(verb: &str, payload: &serde_json::Value) -> Result<()> {
        let checker = std::env::current_exe()?.with_file_name("trureturing-ci-check");
        let mut child = Command::new(checker)
            .arg(verb)
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .stderr(if verb == "filemap-snapshot-links" {
                Stdio::inherit()
            } else {
                Stdio::piped()
            })
            .spawn()?;
        let sent = {
            let mut input = std::io::BufWriter::new(child.stdin.take().unwrap());
            serde_json::to_writer(&mut input, payload)
                .map_err(std::io::Error::from)
                .and_then(|_| input.flush())
        };
        let output = child.wait_with_output()?;
        sent?;
        if !output.status.success() {
            if verb == "filemap-snapshot-links" {
                return Err(format!("FILEMAP link validation failed: {}", output.status).into());
            }
            let reason = String::from_utf8_lossy(&output.stderr);
            let message = reason
                .trim()
                .strip_prefix("FILEMAP_SNAPSHOT_INVALID ")
                .unwrap_or(reason.trim());
            return Err(if message.is_empty() {
                format!("{verb} failed: {}", output.status)
            } else {
                message.to_owned()
            }
            .into());
        }
        Ok(())
    }

    pub fn header_sources() -> Result<Vec<Entry>> {
        capture_paths(
            true,
            &[
                ":(glob)D5/**/*.lean",
                ":(glob)Reg/**/*.lean",
                "Trureturing.lean",
                "Meta/FILEMAP.toml",
                ":(glob)Meta/FILEMAP.*.toml",
                "Meta/domains.yaml",
            ],
        )
    }

    pub fn capture(all: bool) -> Result<Vec<Entry>> {
        capture_paths(all, &[])
    }

    fn capture_paths(all: bool, patterns: &[&str]) -> Result<Vec<Entry>> {
        let root = File::open(".")?;
        let mut entries = Vec::new();
        let mut last: Option<(String, Option<File>)> = None;
        for (path, index) in crate::git_inventory::inventory(patterns, true)? {
            let (prefix, name) = path.rsplit_once('/').unwrap_or(("", &path));
            if last.as_ref().is_none_or(|(p, _)| p != prefix) {
                let dir = directory(&root, prefix)
                    .map_err(|error| format!("invalid ancestor of {path}: {error}"))?;
                last = Some((prefix.to_owned(), dir));
            }
            let (mode, body) = match &last {
                Some((_, Some(dir))) => inspect(dir, name, &path, all, !patterns.is_empty())
                    .map_err(|error| format!("{path}: {error}"))?,
                _ => (None, None),
            };
            entries.push(Entry {
                path,
                index,
                mode,
                body,
            });
        }
        check_links(&entries)?;
        Ok(entries)
    }

    pub fn snapshot(all: bool, output: impl Write) -> Result<()> {
        serde_json::to_writer(output, &capture(all)?)?;
        Ok(())
    }
}
