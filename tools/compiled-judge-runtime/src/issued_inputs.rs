//! Recover the original source inputs from the pinned Lean and Scribe distributions.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && safe && !duplicate &&
        (if scribe { mode == 0o664u32 } else { mode == 0o644u32 || mode == 0o755u32 })),
))]
fn admit(regular: bool, safe: bool, duplicate: bool, scribe: bool, mode: u32) -> bool {
    regular
        && safe
        && !duplicate
        && if scribe {
            mode == 0o664
        } else {
            mode == 0o644 || mode == 0o755
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (total == 174 && from_scribe == 16 && patched == 1 && all_match),
))]
fn complete(total: usize, from_scribe: usize, patched: usize, all_match: bool) -> bool {
    total == 174 && from_scribe == 16 && patched == 1 && all_match
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (launcher_matches && files == 368 && readers == 3),
))]
fn restore_layout(launcher_matches: bool, files: usize, readers: usize) -> bool {
    launcher_matches && files == 368 && readers == 3
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (root_file || engineering || runtime),
))]
fn supplement(root_file: bool, engineering: bool, runtime: bool) -> bool {
    root_file || engineering || runtime
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use release::{original, Issued, MANIFEST};

#[cfg(not(verus_keep_ghost))]
mod release {
    use super::{admit, complete, supplement};
    use crate::native::{
        write_blob, Result, FETCH, MANAGED, PR_FACETS, READER, REPORT, REPORT_SOURCES, REVISION,
    };
    use flate2::read::GzDecoder;
    use sha2::{Digest, Sha256};
    use std::{collections::BTreeMap, fs, io::Read, path::Path};

    pub(crate) const MANIFEST: &str = include_str!("../managed-inputs.sha256");
    const FROZEN_FETCH: &str = "6ff45e57d111792d8e577eaae165493cbc88d94cfe94f079791a97772ec655dd";
    const SCRIBE: &str = "24b85ffb6864c13f9a664880792698b4f533d20034d190099fea5161a9fa3259";
    pub(crate) type Files = BTreeMap<String, (Vec<u8>, u32)>;

    fn digest(bytes: &[u8]) -> String {
        format!("{:x}", Sha256::digest(bytes))
    }

    fn safe(name: &str) -> bool {
        name.split('/')
            .all(|part| !matches!(part, "" | "." | ".." | ".git"))
    }

    // Scribe contributes only the root policy and the two missing projects.
    // Even identically named Engine or Truth files may differ in that package.
    fn scribe_input(name: &str) -> bool {
        supplement(
            !name.contains('/'),
            name.starts_with("tools/StrataLint.Engineering/"),
            name.starts_with("tools/StrataLint.Runtime/"),
        )
    }

    fn archive(path: &Path, expected: &str, scribe: bool) -> Result<Files> {
        read_archive(path, expected, scribe, false)
    }

    pub(crate) fn original(path: &Path, expected: &str) -> Result<Files> {
        read_archive(path, expected, false, true)
    }

    fn read_archive(path: &Path, expected: &str, scribe: bool, full: bool) -> Result<Files> {
        if !fs::symlink_metadata(path)?.is_file() {
            return Err(format!("expected a regular archive: {}", path.display()).into());
        }
        let bytes = fs::read(path)?;
        if digest(&bytes) != expected {
            return Err(format!("archive digest mismatch: {}", path.display()).into());
        }
        // Authenticate and decode the same bytes. Never unpack a release over a checkout.
        let mut files = Files::new();
        let mut tar = tar::Archive::new(GzDecoder::new(&bytes[..]));
        for item in tar.entries()? {
            let mut item = item?;
            let raw = item.path_bytes();
            let name = std::str::from_utf8(&raw)?;
            let name = if scribe {
                let Some(name) = name.strip_prefix("trureturing-scribe/") else {
                    continue;
                };
                if !scribe_input(name)
                    || !MANIFEST
                        .lines()
                        .any(|row| row.split_once("  ").is_some_and(|(_, p)| p == name))
                {
                    continue;
                }
                name
            } else {
                if !full
                    && (name.starts_with("managed/")
                        || name == "trureturing-compiled-judge-runtime")
                {
                    continue;
                }
                name
            };
            let mode = item.header().mode()?;
            if !admit(
                item.header().entry_type().is_file(),
                safe(name),
                files.contains_key(name),
                scribe,
                mode,
            ) {
                return Err(format!("invalid issued input: {name}").into());
            }
            let name = name.to_owned();
            let mut data = Vec::new();
            item.read_to_end(&mut data)?;
            files.insert(name, (data, if scribe { 0o644 } else { mode }));
        }
        Ok(files)
    }

    pub(crate) struct Issued {
        runtime: Files,
        scribe: Files,
    }

    impl Issued {
        pub(crate) fn open(dir: &Path, platform: &str) -> Result<Self> {
            let pin = match platform {
                "linux-x86_64" => {
                    "365a09bac67af581d7445116bc21a44fada61f791fb3ba5c21c22f455961919c"
                }
                "linux-aarch64" => {
                    "3328dde9f033430e0a62fc3ca9fa469c2f4b0924972de7044826a5e82008c83d"
                }
                "macos-aarch64" => {
                    "d95327228816596d7d41ab984f2f8d94f749cb9eb3d9b8653d7d904c3bbe15d4"
                }
                _ => return Err(format!("unknown runtime issuer platform: {platform}").into()),
            };
            let runtime = dir.join(format!(
                "trureturing-compiled-judge-runtime-{platform}.tar.gz"
            ));
            Ok(Self {
                runtime: archive(&runtime, pin, false)?,
                scribe: archive(&dir.join("trureturing-scribe.tar.gz"), SCRIBE, true)?,
            })
        }

        fn copy(&self, dest: &Path, name: &str, source: &str, scribe: bool) -> Result<()> {
            if !safe(name) {
                return Err(format!("invalid input path: {name}").into());
            }
            let files = if scribe { &self.scribe } else { &self.runtime };
            let (bytes, mode) = files
                .get(source)
                .ok_or_else(|| format!("missing issued input: {source}"))?;
            write_blob(&dest.join(name), bytes, *mode)
        }

        fn managed(&self, dest: &Path) -> Result<()> {
            for row in MANIFEST.lines() {
                let (_, name) = row.split_once("  ").ok_or("invalid managed input row")?;
                if !MANAGED
                    .iter()
                    .any(|prefix| Path::new(name).starts_with(prefix))
                {
                    return Err(format!("unexpected managed input: {name}").into());
                }
                self.copy(dest, name, name, scribe_input(name))?;
            }
            Ok(())
        }

        // Only the private compiler uses the cce70baf method. The published
        // workspace must retain the exact 46ede580 file, including its mode.
        fn reader(&self, dest: &Path) -> Result<()> {
            self.copy(dest, FETCH, FETCH, false)?;
            let original = fs::read_to_string(dest.join(FETCH))?;
            if digest(original.as_bytes()) != FROZEN_FETCH {
                return Err("unexpected frozen archive reader".into());
            }
            // The single zero-context hunk is applied only at the registered line.
            let mut hunk = include_str!("../lean-archive-fetch.patch").lines();
            if hunk.next() != Some(&format!("--- a/{FETCH}"))
                || hunk.next() != Some(&format!("+++ b/{FETCH}"))
                || hunk.next() != Some("@@ -38,6 +38,9 @@")
            {
                return Err("invalid managed reader patch".into());
            }
            let mut lines = original.split_inclusive('\n');
            let mut patched_text: String = lines.by_ref().take(37).collect();
            for _ in 0..6 {
                let removed = hunk
                    .next()
                    .and_then(|s| s.strip_prefix('-'))
                    .ok_or("missing reader preimage")?;
                if lines.next().and_then(|s| s.strip_suffix('\n')) != Some(removed) {
                    return Err("managed reader preimage mismatch".into());
                }
            }
            for _ in 0..9 {
                patched_text.push_str(
                    hunk.next()
                        .and_then(|s| s.strip_prefix('+'))
                        .ok_or("missing reader change")?,
                );
                patched_text.push('\n');
            }
            if hunk.next().is_some() {
                return Err("unexpected reader patch suffix".into());
            }
            patched_text.extend(lines);
            fs::write(dest.join(FETCH), patched_text)?;
            Self::verify_managed(dest, false)
        }

        fn verify_managed(dest: &Path, frozen: bool) -> Result<()> {
            let mut count = 0;
            let mut from_scribe = 0;
            let mut fetchers = 0;
            let mut matches = true;
            use std::os::unix::fs::PermissionsExt;
            for row in MANIFEST.lines() {
                let (expected, name) = row.split_once("  ").ok_or("invalid managed input row")?;
                let expected = if frozen && name == FETCH {
                    FROZEN_FETCH
                } else {
                    expected
                };
                let path = dest.join(name);
                let metadata = fs::symlink_metadata(&path)?;
                matches &= metadata.is_file()
                    && metadata.permissions().mode() & 0o777 == 0o644
                    && digest(&fs::read(&path)?) == expected;
                count += 1;
                from_scribe += usize::from(scribe_input(name));
                fetchers += usize::from(name == FETCH);
            }
            if !complete(count, from_scribe, fetchers, matches) {
                return Err("managed inputs differ from pinned inventory".into());
            }
            Ok(())
        }

        // Reconstruct the complete private source even for early profiles
        // that shipped only scripts. The public files come from each profile.
        pub(crate) fn profile_source(&self, dest: &Path, archive_reader: bool) -> Result<()> {
            self.managed(dest)?;
            Self::verify_managed(dest, true)?;
            if archive_reader {
                fs::remove_file(dest.join(FETCH))?;
                self.reader(dest)?;
            }
            Ok(())
        }

        // #633 compiled the frozen fetcher and used cce70baf only for its
        // private Python inventory. The source archive owns the complete
        // non-managed layout, including provenance and all three readers.
        pub(crate) fn restore633(
            dir: &Path,
            platform: &str,
            executable: &Path,
            source: &Path,
            payload: &Path,
        ) -> Result<Vec<u8>> {
            let (pin, launcher) = match platform {
                "macos-aarch64" => (
                    "0ce9c602a766a4e430dfcadf7dc8fed2792c0a711b8e1ffd8ab9ae9014cf2aab",
                    "34129439701e3446fa002621d65b9c9201819e42e5748414bd1c74af74fcdaf7",
                ),
                "linux-x86_64" => (
                    "2d292bb8aafbcc10432e9ef16cba35fe328a69540891b7ccf235ada321023e6a",
                    "26e2c674696456e286a0699b0c1239abef2118e307431f627334f2bd25699232",
                ),
                "linux-aarch64" => (
                    "db0be98d7af5da85a84dc3bdd2e599e6b9525ae43f6a29f3afa49f32dbc8d24a",
                    "e2c44b7aa8e008253d74f893e928626abd8fa0b30fbc2eb85297323136cd256b",
                ),
                _ => return Err(format!("unknown restore issuer platform: {platform}").into()),
            };
            let runtime = dir.join(format!(
                "trureturing-compiled-judge-runtime-{platform}.tar.gz"
            ));
            let issued = Self {
                runtime: archive(&runtime, pin, false)?,
                scribe: archive(&dir.join("trureturing-scribe.tar.gz"), SCRIBE, true)?,
            };
            let binary = fs::read(executable)?;
            let readers = issued
                .runtime
                .keys()
                .filter(|name| name.starts_with("pr-report-readers/"))
                .count();
            if !super::restore_layout(digest(&binary) == launcher, issued.runtime.len(), readers) {
                return Err("unexpected #633 launcher or layout".into());
            }
            issued.profile_source(source, false)?;
            for (name, (bytes, mode)) in issued.runtime {
                write_blob(&payload.join(name), &bytes, mode)?;
            }
            write_blob(&payload.join(crate::native::RUNTIME), &binary, 0o755)?;
            Ok(binary)
        }

        pub(crate) fn extract(&self, dest: &Path, paths: &[&str], revision: &str) -> Result<()> {
            if revision == REVISION && paths == MANAGED {
                return self.managed(dest);
            }
            if revision == REPORT && paths == [FETCH] {
                return self.reader(dest);
            }
            for &name in paths {
                match revision {
                    REVISION if REPORT_SOURCES.contains(&name) => {
                        self.copy(dest, name, &format!("workspace/{name}"), false)?
                    }
                    REVISION | REPORT => self.copy(dest, name, name, false)?,
                    READER => self.copy(dest, name, PR_FACETS, false)?,
                    _ => return Err(format!("unknown source revision: {revision}").into()),
                }
            }
            Ok(())
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn rejects_untrusted_inputs_and_incomplete_inventories() {
            assert!(super::super::restore_layout(true, 368, 3));
            assert!(!super::super::restore_layout(false, 368, 3));
            assert!(!super::super::restore_layout(true, 367, 3));
            assert!(!super::super::restore_layout(true, 368, 2));
            for name in [
                "/absolute",
                "tools/../outside",
                "./tools",
                ".git/config",
                "a//b",
                "",
            ] {
                assert!(!safe(name));
            }
            assert!(!admit(false, true, false, false, 0o644));
            assert!(!admit(true, true, true, false, 0o644));
            assert!(!admit(true, true, false, true, 0o775));
            assert!(!admit(true, false, false, false, 0o755));
            assert!(admit(true, true, false, true, 0o664));
            assert!(admit(true, true, false, false, 0o755));
            assert!(!complete(173, 16, 1, true));
            assert!(!complete(174, 15, 1, true));
            assert!(!complete(174, 16, 0, true));
            assert!(!complete(174, 16, 1, false));
            assert_eq!(MANIFEST.lines().count(), 174);
            assert_eq!(
                MANIFEST
                    .lines()
                    .filter(|row| scribe_input(row.split_once("  ").unwrap().1))
                    .count(),
                16
            );
            assert!(!scribe_input("tools/StrataLint.Engine/AssemblyInfo.cs"));
        }

        #[test]
        fn refuse_wrong_package_or_platform_before_decoding() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let file = temp.path().join("wrong.tar.gz");
            fs::write(&file, b"not a distribution")?;
            assert!(archive(&file, SCRIBE, true)
                .unwrap_err()
                .to_string()
                .contains("digest mismatch"));
            assert!(Issued::open(temp.path(), "../not-a-platform").is_err());
            assert!(Issued::open(temp.path(), "linux-x86_64").is_err());
            Ok(())
        }

        #[test]
        #[ignore = "requires pinned runtime and Scribe release archives"]
        fn issued_round_trip() -> Result<()> {
            let root = std::env::var_os("TRURETURING_ISSUED_FIXTURE")
                .ok_or("missing issued input fixture")?;
            let platform = std::env::var("TRURETURING_FIXTURE_PLATFORM")?;
            let mut issued = Issued::open(Path::new(&root), &platform)?;
            let stage = tempfile::tempdir()?;
            let payload = stage.path().join("payload");
            let paths = crate::native::manifest(
                crate::native::FILES,
                crate::native::FROZEN,
                crate::native::ARCHIVE,
            )?;
            crate::native::inputs(stage.path(), &payload, &paths, |dest, names, rev| {
                issued.extract(dest, names, rev)
            })?;
            let mut total = 0;
            for (name, (expected, mode)) in &issued.runtime {
                if matches!(
                    name.as_str(),
                    "tools/lean-inspector/cache_prepare_inputs.py"
                        | "tools/lean-inspector/cache_prepare_native.py"
                        | "tools/scripts/worktree/lean-cache-public-build.sh"
                        | "tools/lean-inspector/tests/test_native_support.py"
                        | "tools/lean-inspector/tests/test_typed_capacity.py"
                ) {
                    assert!(!payload.join(name).try_exists()?, "{name}");
                    continue;
                }
                if matches!(
                    name.as_str(),
                    "runtime-files.txt"
                        | "provenance.json"
                        | "pr-report-readers/restore_pr_reports.py"
                ) {
                    continue;
                }
                use std::os::unix::fs::PermissionsExt;
                let file = payload.join(name);
                assert_eq!(&fs::read(&file)?, expected, "{name}");
                assert_eq!(
                    fs::metadata(&file)?.permissions().mode() & 0o777,
                    *mode,
                    "{name}"
                );
                total += 1;
            }
            assert_eq!(total, 361);
            assert_eq!(digest(&fs::read(payload.join(FETCH))?), FROZEN_FETCH);
            assert_eq!(
                digest(&fs::read(stage.path().join("source").join(FETCH))?),
                "7bedca65bb2185becd107c53d65c0dd1670c67841190696faa1dfb850406b11d"
            );
            let original = issued.scribe.remove("global.json").unwrap();
            assert!(issued.managed(&stage.path().join("missing")).is_err());
            issued
                .scribe
                .insert("global.json".into(), (b"bad".to_vec(), 0o644));
            let wrong = stage.path().join("changed");
            issued.managed(&wrong)?;
            fs::remove_file(wrong.join(FETCH))?;
            assert!(issued.reader(&wrong).is_err());
            issued.scribe.insert("global.json".into(), original);
            let restored = stage.path().join("restored");
            issued.managed(&restored)?;
            fs::remove_file(restored.join(FETCH))?;
            issued.reader(&restored)?;
            Ok(())
        }
    }
}
