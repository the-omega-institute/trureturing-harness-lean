//! Project the Golden inputs while preserving the full working path inventory.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(read => ensures
    read == (header || policy || fixed || (lean && interface))
))]
fn requested(header: bool, policy: bool, fixed: bool, lean: bool, interface: bool) -> bool {
    header || policy || fixed || (lean && interface)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && same_device && same_inode)
))]
fn stable(regular: bool, same_device: bool, same_inode: bool) -> bool {
    regular && same_device && same_inode
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::{capture, header_sources, validate_policy};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::*;
    use rustix::fs::{self, AtFlags, FileType, Mode, OFlags};
    use rustix::io::Errno;
    use std::fs::File;
    use std::io::{Read, Write};
    use std::os::unix::fs::MetadataExt;
    use std::process::{Command, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const READ: OFlags = OFlags::RDONLY
        .union(OFlags::NOFOLLOW)
        .union(OFlags::NONBLOCK)
        .union(OFlags::CLOEXEC);

    pub(crate) struct Entry {
        pub path: String,
        pub kind: Option<FileType>,
        pub body: Option<Vec<u8>>,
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

    fn selected(path: &str, header: bool) -> bool {
        requested(
            header,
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
        header: bool,
    ) -> Result<(Option<FileType>, Option<Vec<u8>>)> {
        let stat = match fs::statat(dir, name, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(value) => value,
            Err(Errno::NOENT) => return Ok((None, None)),
            Err(error) => return Err(error.into()),
        };
        match FileType::from_raw_mode(stat.st_mode) {
            FileType::Symlink => {
                let target = fs::readlinkat(dir, name, Vec::new())?;
                let bytes = target.to_str()?.as_bytes();
                Ok((Some(FileType::Symlink), Some(bytes.to_vec())))
            }
            FileType::RegularFile => {
                if !selected(path, header) {
                    return Ok((Some(FileType::RegularFile), None));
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
                Ok((Some(FileType::RegularFile), Some(bytes)))
            }
            _ => Err("non-regular repository entry".into()),
        }
    }

    fn check_links(
        entries: &[Entry],
        check: impl FnOnce(&str, &serde_json::Value) -> Result<()>,
    ) -> Result<()> {
        if !entries
            .iter()
            .any(|row| row.kind == Some(FileType::Symlink))
        {
            return Ok(());
        }
        let mut regular = Vec::new();
        let mut links = Vec::new();
        let mut documents = Vec::new();
        for row in entries.iter().filter(|row| row.kind.is_some()) {
            let pair = || -> Result<_> {
                let body = row.body.as_ref().ok_or("missing link or FILEMAP bytes")?;
                Ok((&row.path, std::str::from_utf8(body)?))
            };
            if row.kind == Some(FileType::Symlink) {
                links.push(pair()?);
            } else {
                regular.push(&row.path);
                if policy(&row.path) {
                    documents.push(pair()?);
                }
            }
        }
        check(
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
        let checker = crate::deposit::companion(crate::deposit::CHECKER)?;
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
        capture_paths(&[
            ":(glob)D5/**/*.lean",
            ":(glob)Reg/**/*.lean",
            "Trureturing.lean",
            "Meta/FILEMAP.toml",
            ":(glob)Meta/FILEMAP.*.toml",
            "Meta/domains.yaml",
        ])
    }

    pub fn capture() -> Result<Vec<Entry>> {
        capture_paths(&[])
    }

    fn capture_paths(patterns: &[&str]) -> Result<Vec<Entry>> {
        let root = File::open(".")?;
        let mut entries = Vec::new();
        let mut last: Option<(String, Option<File>)> = None;
        for path in crate::git_inventory::inventory(patterns, true)?.into_keys() {
            let (prefix, name) = path.rsplit_once('/').unwrap_or(("", &path));
            if last.as_ref().is_none_or(|(p, _)| p != prefix) {
                let dir = directory(&root, prefix)
                    .map_err(|error| format!("invalid ancestor of {path}: {error}"))?;
                last = Some((prefix.to_owned(), dir));
            }
            let (kind, body) = match &last {
                Some((_, Some(dir))) => inspect(dir, name, &path, !patterns.is_empty())
                    .map_err(|error| format!("{path}: {error}"))?,
                _ => (None, None),
            };
            entries.push(Entry { path, kind, body });
        }
        check_links(&entries, run_checker)?;
        Ok(entries)
    }

    #[test]
    fn inventory_opens_only_requested_bodies_and_never_follows_a_directory_link() {
        use std::os::unix::fs::symlink;
        let tmp = tempfile::tempdir().unwrap();
        let root = File::open(tmp.path()).unwrap();
        let path = tmp.path().join("target");
        std::fs::write(&path, [255]).unwrap();
        for key in [
            "tools/lean-inspector-interface/M.lean",
            "Meta/FILEMAP.toml",
            "Meta/FILEMAP.part.a2.toml",
            "Golden/Frozen/state/A.json",
            "lean-report-inputs.json",
            "D5/X_Assumptions/REGISTRY.md",
        ] {
            assert_eq!(
                inspect(&root, "target", key, false).unwrap().1,
                Some(vec![255]),
                "{key}"
            );
        }
        for key in [
            "Meta/FILEMAP.A.toml",
            "Meta/FILEMAP..toml",
            "D5/A.lean",
            "other.txt",
        ] {
            assert!(
                inspect(&root, "target", key, false).unwrap().1.is_none(),
                "{key}"
            );
        }
        assert_eq!(
            inspect(&root, "target", "D5/A.lean", true).unwrap().1,
            Some(vec![255])
        );
        assert_eq!(
            inspect(&root, "absent", "absent", false).unwrap(),
            (None, None)
        );
        symlink(".", tmp.path().join("alias")).unwrap();
        assert!(directory(&root, "alias").is_err());
        let (kind, body) = inspect(&root, "alias", "alias", false).unwrap();
        assert_eq!(kind, Some(FileType::Symlink));
        let mut entries = vec![
            Entry {
                path: "target".into(),
                kind: Some(FileType::RegularFile),
                body: None,
            },
            Entry {
                path: "absent".into(),
                kind: None,
                body: None,
            },
            Entry {
                path: "new file".into(),
                kind: Some(FileType::RegularFile),
                body: None,
            },
            Entry {
                path: "Meta/FILEMAP.toml".into(),
                kind: Some(FileType::RegularFile),
                body: Some(b"rules".to_vec()),
            },
        ];
        check_links(&entries, |_, _| panic!("unexpected FILEMAP call")).unwrap();
        entries.push(Entry {
            path: "alias".into(),
            kind,
            body,
        });
        check_links(&entries, |verb, payload| {
            assert_eq!(verb, "filemap-snapshot-links");
            assert_eq!(
                payload,
                &serde_json::json!({
                    "regular":["target","new file","Meta/FILEMAP.toml"],
                    "links":[["alias","."]], "documents":[["Meta/FILEMAP.toml","rules"]]
                })
            );
            Ok(())
        })
        .unwrap();
        assert!(check_links(&entries, |_, _| Err("FILEMAP rejected link".into())).is_err());
        entries.last_mut().unwrap().body = Some(vec![255]);
        assert!(check_links(&entries, |_, _| panic!("invalid bytes reached checker")).is_err());
    }
}
