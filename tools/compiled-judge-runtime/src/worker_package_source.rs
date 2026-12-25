//! Extract the selected files from the package's pinned Git trees.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
pub(crate) mod pins {
    pub(crate) const REVISION: &str = "46ede580147cee8cf0cf0f717e274ee7b7e017a7";
    pub(crate) const READER: &str = "e47d7b50eb43b4f01b37c3882c1a86aee9cdecf4";
    pub(crate) const FACET_FILE: &str = "tools/scripts/worktree/lean_generation_facets.py";
    pub(crate) const REPORT_FILES: [&str; 2] =
        [FACET_FILE, "tools/scripts/worktree/lean_module_remote.py"];
    pub(crate) const FACET_INPUT: &str =
        "84440bd8901854da54e61ae73979b7d6431e3265c360e83484340d360ed00004";
    pub(crate) const FACET_OUTPUT: &str =
        "e4b2409e6c1051ebb15579efbe0379a35e02b1499b53fe4c60f348cd4d1fac56";
    pub(crate) const SHARD_FILE: &str = "tools/scripts/worktree/lean_module_shards.py";
    pub(crate) const SHARD_INPUT: &str =
        "9355bf26a58cd40a7c4aa275e34adb0512f1de0c0df5bf07ef7120c10cfd19db";
    pub(crate) const SHARD_OUTPUT: &str =
        "eaf636449fcf82fb22001bcc497235745413653e90f52f78e8acd78e9561f18f";
    // Both programs use the same pins. NuGet's lock hash and the raw archive
    // digest describe different byte sequences.
    pub(crate) const YAML_DOTNET_OLD: &str = "16.3.0";
    pub(crate) const YAML_DOTNET_NEW: &str = "18.1.2";
    pub(crate) const YAML_DOTNET_LOCK_HASH: &str =
        "tICOyA2dfHxfaz1zYUQuos988sMUk/EMjmZ+BR97Y0I6vdjwSdAsIiZM5ev8abxYc+8Sbej1mYCYT2J3sjJ98w==";
    pub(crate) const YAML_DOTNET_ARCHIVE_SHA512: &str =
        "lR1zX7HbKlNMyjGXZ83oNhqdIBh7GsGw7TZi0O6SSmUty/AESi+xWmUeTKryX03ZWA+mlwm0+aPs/nc46/JURQ==";
    pub(crate) const YAML_DOTNET_DLL_SHA256: &str =
        "e8540564580cf8cf319dcfe6273a871e27a1a829067180a2495b9688d5863c18";
    pub(crate) const YAML_DOTNET_SCOPE: [&str; 3] = [
        "Directory.Packages.props",
        "tools/StrataLint.Engine/packages.lock.json",
        "tools/StrataLint.Lean/packages.lock.json",
    ];

    pub(crate) fn yaml_dependencies(deps: &serde_json::Value) -> bool {
        let Some(target) = deps["runtimeTarget"]["name"].as_str() else {
            return false;
        };
        let runtime = &deps["targets"][target];
        let key = format!("YamlDotNet/{YAML_DOTNET_NEW}");
        let library = &deps["libraries"][&key];
        runtime["StrataLint.Engine/1.0.0"]["dependencies"]["YamlDotNet"] == YAML_DOTNET_NEW
            && runtime[&key]["runtime"]["lib/net10.0/YamlDotNet.dll"].is_object()
            && library["sha512"] == format!("sha512-{YAML_DOTNET_LOCK_HASH}")
    }

    pub(crate) const INSPECTOR_FILES: [&str; 4] = [
        "tools/lean-inspector/Inspector.lean",
        "tools/lean-inspector/lakefile.lean",
        "tools/lean-inspector/materials.py",
        "tools/lean-inspector/native.py",
    ];
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (blob && regular && !absolute && !parent && !git && selected),
))]
fn accepted_entry(
    blob: bool,
    regular: bool,
    absolute: bool,
    parent: bool,
    git: bool,
    selected: bool,
) -> bool {
    blob && regular && !absolute && !parent && !git && selected
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (fields == 3 && expected_id && blob),
))]
fn accepted_header(fields: usize, expected_id: bool, blob: bool) -> bool {
    fields == 3 && expected_id && blob
}

// The payload must leave room for the batch protocol's final newline.
#[cfg_attr(verus_keep_ghost, verus_spec(end => ensures
    end.is_some() <==> start + size < length,
    end.is_some() ==> end.unwrap() == start + size && end.unwrap() < length,
))]
fn blob_end(start: usize, size: usize, length: usize) -> Option<usize> {
    if start < length && size < length - start {
        Some(start + size)
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::extract;

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{accepted_entry, accepted_header, blob_end};
    use std::collections::BTreeSet;
    use std::ffi::OsStr;
    use std::fs::{self, File, Permissions};
    use std::io::{self, Write};
    use std::os::unix::{ffi::OsStrExt, fs::PermissionsExt, process::ExitStatusExt};
    use std::path::{Component, Path, PathBuf};
    use std::process::{Command, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn git(source: &Path) -> Command {
        let mut cmd = Command::new("git");
        cmd.arg("-C")
            .arg(source)
            .env("GIT_NO_LAZY_FETCH", "1")
            .env("GIT_NO_REPLACE_OBJECTS", "1")
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_INDEX_FILE");
        cmd
    }

    fn output(cmd: &mut Command, input: Option<&[u8]>) -> Result<Vec<u8>> {
        cmd.stdout(Stdio::piped()).stderr(Stdio::inherit());
        let result = if let Some(bytes) = input {
            let mut child = cmd.stdin(Stdio::piped()).spawn()?;
            let mut stdin = child.stdin.take().ok_or("missing git stdin")?;
            // Both pipes can exceed their kernel buffers on a directory selection.
            std::thread::scope(|scope| -> Result<_> {
                let writer = scope.spawn(move || stdin.write_all(bytes));
                let result = child.wait_with_output()?;
                match writer.join().map_err(|_| "git input writer failed")? {
                    Err(e) if e.kind() != io::ErrorKind::BrokenPipe => return Err(e.into()),
                    _ => {}
                }
                Ok(result)
            })?
        } else {
            cmd.stdin(Stdio::inherit()).output()?
        };
        if !result.status.success() {
            let code = result
                .status
                .code()
                .or_else(|| result.status.signal().map(|n| -n));
            return Err(format!("git exited {}", code.ok_or("missing git status")?).into());
        }
        Ok(result.stdout)
    }

    struct Entry<'a> {
        path: PathBuf,
        mode: u32,
        oid: &'a [u8],
    }

    fn fields(data: &[u8]) -> Vec<&[u8]> {
        data.split(|b| b.is_ascii_whitespace() || *b == 0x0b)
            .filter(|field| !field.is_empty())
            .collect()
    }

    // pathlib drops redundant separators and '.' but preserves '..' for validation.
    fn normalized(path: &Path) -> PathBuf {
        let path: PathBuf = path
            .components()
            .filter(|c| *c != Component::CurDir)
            .collect();
        if path.as_os_str().is_empty() {
            PathBuf::from(".")
        } else {
            path
        }
    }

    fn entries<'a>(tree: &'a [u8], paths: &[&str], revision: &str) -> Result<Vec<Entry<'a>>> {
        let selected: Vec<_> = paths.iter().map(|s| normalized(Path::new(s))).collect();
        let mut entries = Vec::new();
        let mut records = tree.split(|b| *b == 0);
        // ls-tree -z: the original reader consumes only NUL-terminated records.
        records.next_back();
        for record in records {
            let tab = record
                .iter()
                .position(|b| *b == b'\t')
                .ok_or("not enough values to unpack (expected 2, got 1)")?;
            let info = fields(&record[..tab]);
            let [mode, kind, oid] = info.as_slice() else {
                if info.len() > 3 {
                    return Err("too many values to unpack (expected 3)".into());
                }
                return Err(format!(
                    "not enough values to unpack (expected 3, got {})",
                    info.len()
                )
                .into());
            };
            let path = normalized(Path::new(OsStr::from_bytes(&record[tab + 1..])));
            if !accepted_entry(
                *kind == b"blob",
                matches!(*mode, b"100644" | b"100755"),
                path.is_absolute(),
                path.components().any(|c| c == Component::ParentDir),
                path.iter().any(|part| part == ".git"),
                selected
                    .iter()
                    .any(|p| p == Path::new(".") || path.starts_with(p)),
            ) {
                return Err(
                    format!("invalid source entry at {revision}: {}", path.display()).into(),
                );
            }
            entries.push(Entry {
                path,
                mode: if *mode == b"100755" { 0o755 } else { 0o644 },
                oid,
            });
        }
        let unique: BTreeSet<_> = entries.iter().map(|entry| &entry.path).collect();
        if unique.len() != entries.len() {
            return Err(format!("duplicate source entry at {revision}").into());
        }
        Ok(entries)
    }

    fn file_error(error: io::Error, path: &Path) -> String {
        let Some(n) = error.raw_os_error() else {
            return error.to_string();
        };
        let message = error.to_string();
        let reason = message.split(" (os error ").next().unwrap_or(&message);
        format!("[Errno {n}] {reason}: '{}'", path.display())
    }

    pub(crate) fn write_blob(target: &Path, bytes: &[u8], mode: u32) -> Result<()> {
        let parent = target.parent().ok_or("missing source parent")?;
        fs::create_dir_all(parent).map_err(|e| file_error(e, parent))?;
        let mut file = File::create_new(target).map_err(|e| file_error(e, target))?;
        file.write_all(bytes)?;
        drop(file);
        fs::set_permissions(target, Permissions::from_mode(mode))
            .map_err(|e| file_error(e, target))?;
        Ok(())
    }

    // package.py uses int(bytes) and a Python slice, even for malformed batch replies.
    fn batch_end(start: usize, field: &[u8], length: usize) -> Result<Option<usize>> {
        let (negative, digits) = match field {
            [b'-', rest @ ..] => (true, rest),
            [b'+', rest @ ..] => (false, rest),
            _ => (false, field),
        };
        let mut size = 0usize;
        for part in digits.split(|b| *b == b'_') {
            if part.is_empty() || !part.iter().all(u8::is_ascii_digit) {
                let text = String::from_utf8_lossy(field);
                return Err(format!("invalid literal for int() with base 10: b'{text}'").into());
            }
            for digit in part {
                size = size
                    .saturating_mul(10)
                    .saturating_add(usize::from(digit - b'0'));
            }
        }
        if !negative {
            return Ok(blob_end(start, size, length));
        }
        if size <= start {
            return Ok(blob_end(start - size, 0, length));
        }
        // [-1:0] is empty. Other negative indices count from the end of the buffer.
        let back = size - start;
        Ok(if back == 1 {
            None
        } else {
            length.checked_sub(back)
        })
    }

    fn unpack(
        destination: &Path,
        entries: &[Entry<'_>],
        blobs: &[u8],
        revision: &str,
    ) -> Result<()> {
        let mut offset = 0;
        for entry in entries {
            let path = entry.path.display();
            let end = blobs[offset..]
                .iter()
                .position(|b| *b == b'\n')
                .ok_or("subsection not found")?
                + offset;
            let header = fields(&blobs[offset..end]);
            if !accepted_header(
                header.len(),
                header.first() == Some(&entry.oid),
                header.get(1).is_some_and(|kind| *kind == b"blob"),
            ) {
                return Err(format!("missing Git blob for {path} at {revision}").into());
            }
            offset = end + 1;
            let truncated = || format!("truncated Git blob for {path} at {revision}");
            let end = batch_end(offset, header[2], blobs.len())?
                .filter(|&pos| blobs[pos] == b'\n')
                .ok_or_else(truncated)?;
            write_blob(
                &destination.join(&entry.path),
                &blobs[offset.min(end)..end],
                entry.mode,
            )?;
            offset = end + 1;
        }
        if offset != blobs.len() {
            return Err("unexpected data after the last Git blob".into());
        }
        Ok(())
    }

    pub(crate) fn extract(
        source: &Path,
        destination: &Path,
        paths: &[&str],
        revision: &str,
    ) -> Result<()> {
        extract_with(source, destination, paths, revision, output)
    }

    fn extract_with(
        source: &Path,
        destination: &Path,
        paths: &[&str],
        revision: &str,
        mut run: impl FnMut(&mut Command, Option<&[u8]>) -> Result<Vec<u8>>,
    ) -> Result<()> {
        let tree = run(
            git(source)
                .args([
                    "--literal-pathspecs",
                    "ls-tree",
                    "-rz",
                    "--full-tree",
                    revision,
                    "--",
                ])
                .args(paths),
            None,
        )?;
        let entries = entries(&tree, paths, revision)?;
        let mut input = Vec::new();
        for entry in &entries {
            input.extend_from_slice(entry.oid);
            input.push(b'\n');
        }
        let blobs = run(git(source).args(["cat-file", "--batch"]), Some(&input))?;
        unpack(destination, &entries, &blobs, revision)?;
        for path in paths {
            if !destination.join(path).exists() {
                return Err(format!("missing source input at {revision}: {path}").into());
            }
        }
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn fixture(dir: &Path, paths: &[&str], tree: &[u8], batch: &[u8]) -> Result<()> {
            extract_with(Path::new("src"), dir, paths, "rev", |_, input| {
                Ok(if input.is_none() { tree } else { batch }.to_vec())
            })
        }

        #[test]
        fn git_arguments_environment_and_order() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let mut calls = 0;
            extract_with(
                Path::new("repo path"),
                temp.path(),
                &["a*"],
                "rev",
                |cmd, input| {
                    calls += 1;
                    assert_eq!(cmd.get_program(), "git");
                    let env: std::collections::BTreeMap<_, _> = cmd.get_envs().collect();
                    for key in ["GIT_NO_LAZY_FETCH", "GIT_NO_REPLACE_OBJECTS"] {
                        assert_eq!(env[OsStr::new(key)], Some(OsStr::new("1")));
                    }
                    for key in ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"] {
                        assert_eq!(env[OsStr::new(key)], None);
                    }
                    let args: Vec<_> = cmd.get_args().collect();
                    if calls == 1 {
                        assert_eq!(
                            args,
                            [
                                "-C",
                                "repo path",
                                "--literal-pathspecs",
                                "ls-tree",
                                "-rz",
                                "--full-tree",
                                "rev",
                                "--",
                                "a*"
                            ]
                        );
                        assert_eq!(input, None);
                        Ok(b"100755 blob z\ta*/run\x00100644 blob a\ta*/empty\0".to_vec())
                    } else {
                        assert_eq!(args, ["-C", "repo path", "cat-file", "--batch"]);
                        assert_eq!(input, Some(b"z\na\n".as_slice()));
                        Ok(b"z blob 3\n\0\n!\na blob 0\n\n".to_vec())
                    }
                },
            )?;
            assert_eq!(calls, 2);
            for (name, mode, data) in [
                ("a*/run", 0o755, b"\0\n!".as_slice()),
                ("a*/empty", 0o644, b"".as_slice()),
            ] {
                let path = temp.path().join(name);
                assert_eq!(fs::read(&path)?, data);
                assert_eq!(fs::metadata(path)?.permissions().mode() & 0o777, mode);
            }
            Ok(())
        }

        #[test]
        fn bad_entries_win_over_normalized_duplicates_before_batch() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let duplicate = "100644 blob a\td/file\x00100755 blob b\t./d//./file\0";
            for bad in [
                "120000 blob b\td/link",
                "160000 commit b\td/module",
                "100644 tree b\td/tree",
                "100644 blob b\td/../x",
                "100644 blob b\td/.git/x",
                "100644 blob b\t/d/x",
                "100644 blob b\tdifferent/x",
            ] {
                let tree = format!("{duplicate}{bad}\0");
                let e = extract_with(Path::new("src"), temp.path(), &["d"], "rev", |_, input| {
                    assert!(input.is_none(), "an invalid tree must not request objects");
                    Ok(tree.as_bytes().to_vec())
                })
                .unwrap_err();
                assert!(
                    e.to_string().starts_with("invalid source entry at rev: "),
                    "{e}"
                );
            }
            let err = fixture(temp.path(), &["d"], duplicate.as_bytes(), b"").unwrap_err();
            assert_eq!(err.to_string(), "duplicate source entry at rev");
            assert_eq!(fs::read_dir(temp.path())?.count(), 0);
            Ok(())
        }

        #[test]
        fn raw_names_and_unterminated_tree_tail() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let tree = b"100644 blob a\t./d/.gitignore\t\xff\0unterminated";
            let entry = entries(tree, &["d"], "rev")?;
            assert_eq!(entry[0].path.as_os_str().as_bytes(), b"d/.gitignore\t\xff");
            fixture(
                temp.path(),
                &["d"],
                b"100644 blob a\td/file\0ignored",
                b"a blob 1\nx\n",
            )?;
            assert_eq!(fs::read(temp.path().join("d/file"))?, b"x");
            Ok(())
        }

        #[test]
        fn a_late_blob_error_preserves_only_the_written_prefix() -> Result<()> {
            let tree = b"100644 blob a\td/one\x00100644 blob b\td/two\0";
            for (tail, reason) in [
                ("", "subsection not found"),
                ("b missing\n", "missing Git blob for d/two at rev"),
                ("a blob 1\nx\n", "missing Git blob for d/two at rev"),
                ("b tree 1\nx\n", "missing Git blob for d/two at rev"),
                ("b blob 1 extra\nx\n", "missing Git blob for d/two at rev"),
                ("b blob 2\nx\n", "truncated Git blob for d/two at rev"),
                ("b blob 1\nx!", "truncated Git blob for d/two at rev"),
                (
                    "b blob 18446744073709551616\n",
                    "truncated Git blob for d/two at rev",
                ),
            ] {
                let temp = tempfile::tempdir()?;
                let batch = format!("a blob 1\nx\n{tail}");
                let e = fixture(temp.path(), &["d"], tree, batch.as_bytes()).unwrap_err();
                assert_eq!(e.to_string(), reason);
                assert_eq!(fs::read(temp.path().join("d/one"))?, b"x");
                assert!(!temp.path().join("d/two").exists());
            }
            Ok(())
        }

        #[test]
        fn integer_headers_follow_the_package_reader() -> Result<()> {
            let tree = b"100644 blob a\tx\0";
            for (batch, expected) in [
                ("a blob -1\n", ""),
                ("a blob -0\n\n", ""),
                ("a blob 0_1\na\n", "a"),
                ("a blob +1\nb\n", "b"),
            ] {
                let temp = tempfile::tempdir()?;
                fixture(temp.path(), &["x"], tree, batch.as_bytes())?;
                assert_eq!(fs::read(temp.path().join("x"))?, expected.as_bytes());
            }
            let temp = tempfile::tempdir()?;
            let e = fixture(temp.path(), &["x"], tree, b"a blob __\n").unwrap_err();
            assert_eq!(
                e.to_string(),
                "invalid literal for int() with base 10: b'__'"
            );
            Ok(())
        }

        #[test]
        fn trailing_bytes_precede_presence_checks_and_existing_files_are_exclusive() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let dir = temp.path();
            let tree = b"100644 blob a\tx\0";
            let batch = b"a blob 1\nx\nextra";
            let error = fixture(dir, &["x", "y"], tree, batch).unwrap_err();
            assert_eq!(error.to_string(), "unexpected data after the last Git blob");
            let collision = fixture(dir, &["x"], tree, b"a blob 1\ny\n").unwrap_err();
            assert!(collision.to_string().contains("File exists"));
            assert_eq!(fs::read(dir.join("x"))?, b"x");
            let missing = fixture(dir, &["x", "y", "z"], b"", b"").unwrap_err();
            assert_eq!(missing.to_string(), "missing source input at rev: y");
            fixture(dir, &["x", "x"], b"", b"")
        }
    }
}
