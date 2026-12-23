//! Per-key observation in an installer's private staging directory.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Payload {
    Miss,
    Reject,
    Extract,
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice is Miss) == (!matches && !bundled),
    (choice is Reject) == (!matches && bundled),
    (choice is Extract) == matches,
))]
fn payload(bundled: bool, matches: bool) -> Payload {
    if matches {
        Payload::Extract
    } else if bundled {
        Payload::Reject
    } else {
        Payload::Miss
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (part.len() > 0 && !(part.len() == 1 && part@[0] == 46)
        && !(part.len() == 2 && part@[0] == 46 && part@[1] == 46)
        && forall|i:int| 0 <= i < part.len() ==> (#[trigger] part@[i]) != 0)
))]
fn component(part: &[u8]) -> bool {
    if part.is_empty()
        || (part.len() == 1 && part[0] == 46)
        || (part.len() == 2 && part[0] == 46 && part[1] == 46)
    {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= part.len(), forall|j:int| 0 <= j < i ==> (#[trigger] part@[j]) != 0,
        decreases part.len() - i,
    ))]
    while i < part.len() {
        if part[i] == 0 {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0 == (regular && registered && !duplicate),
    result.1 == (regular && registered && !duplicate && !retired),
))]
fn member(regular: bool, registered: bool, duplicate: bool, retired: bool) -> (bool, bool) {
    let valid = regular && registered && !duplicate;
    (valid, valid && !retired)
}

// Each observation is for one required output in this key's own extraction.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (forall|i:int| 0 <= i < present.len() ==> (#[trigger] present@[i]))
))]
fn covers_required(present: &[bool]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= present.len(), forall|j:int| 0 <= j < i ==> (#[trigger] present@[j]),
        decreases present.len() - i,
    ))]
    while i < present.len() {
        if !present[i] {
            return false;
        }
        i += 1;
    }
    true
}

// 0 is pending, 1 is success, 2 is failure. Only the first non-success
// in key order can end the batch, even if later jobs have already failed.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0 <= states.len(),
    forall|i:int| 0 <= i < result.0 ==> (#[trigger] states@[i]) == 1,
    result.0 < states.len() ==> states@[result.0 as int] != 1,
    result.1 == (result.0 < states.len() && states@[result.0 as int] == 2),
))]
fn ordered_prefix(states: &[u8]) -> (usize, bool) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= states.len(), forall|j:int| 0 <= j < i ==> (#[trigger] states@[j]) == 1,
        decreases states.len() - i,
    ))]
    while i < states.len() {
        if states[i] != 1 {
            return (i, states[i] == 2);
        }
        i += 1;
    }
    (i, false)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{Payload, component, covers_required, member, ordered_prefix, payload};
    use crate::{actions_identity::runtime::file_error, legacy_seed::install_readers};
    use flate2::bufread::GzDecoder;
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::ffi::OsStr;
    use std::fs::{self, File, Permissions};
    use std::io::{self, BufRead, BufReader, Read, Seek};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::PermissionsExt;
    use std::path::{Path, PathBuf};
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        mpsc,
    };

    /// The caller holds both guards and owns the fresh private parent of
    /// unpacked until publication or cleanup. No worker touches the live build.
    pub(crate) struct Stage<'a> {
        pub(crate) workspace: &'a Path,
        pub(crate) preparation: Option<&'a Path>,
        pub(crate) unpacked: &'a Path,
        pub(crate) registrations: &'a [String],
        pub(crate) required: &'a Value,
        pub(crate) continuation: bool,
    }

    #[derive(Debug, Default)]
    pub(crate) struct Staged {
        pub(crate) verified: BTreeMap<String, Option<String>>,
        pub(crate) paths: BTreeSet<PathBuf>,
    }

    struct Observation {
        actual: Option<String>,
        paths: BTreeSet<PathBuf>,
    }

    fn ordered_map<T: Send>(
        count: usize,
        observe: impl Fn(usize) -> Result<T, String> + Sync,
    ) -> Result<Vec<T>, String> {
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            let (send, recv) = mpsc::channel();
            let mut states = vec![0; count];
            let mut slots: Vec<_> = (0..count).map(|_| None).collect();
            for _ in 0..install_readers(count) {
                let (send, next, observe) = (send.clone(), &next, &observe);
                std::thread::Builder::new()
                    .spawn_scoped(scope, move || {
                        loop {
                            let i = next.fetch_add(1, Ordering::Relaxed);
                            if i >= count || send.send((i, observe(i))).is_err() {
                                break;
                            }
                        }
                    })
                    .map_err(|_| {
                        next.store(count, Ordering::Relaxed);
                        "RuntimeError: can't start new thread"
                    })?;
            }
            drop(send);
            let mut cursor = 0;
            for (i, result) in recv {
                states[i] = if result.is_ok() { 1 } else { 2 };
                slots[i] = Some(result);
                if i == cursor {
                    let (n, failed) = ordered_prefix(&states[cursor..]);
                    cursor += n;
                    if failed {
                        next.store(count, Ordering::Relaxed);
                        return Err(slots[cursor]
                            .take()
                            .and_then(Result::err)
                            .expect("the failed slot holds the reader's error"));
                    }
                }
            }
            // The scope also joins in-flight readers on the early error path.
            slots
                .into_iter()
                .map(|slot| slot.ok_or("RuntimeError: missing shard observation")?)
                .collect()
        })
    }

    // Registered patterns admit '*' across path separators and no other
    // metacharacters. The second spelling also matches zero intervening levels.
    fn wildcard(pattern: &[u8], name: &[u8]) -> bool {
        let (mut i, mut j) = (0, 0);
        let mut retry = None;
        while j < name.len() {
            if pattern.get(i) == Some(&b'*') {
                i += 1;
                retry = Some((i, j));
            } else if pattern.get(i) == Some(&name[j]) {
                i += 1;
                j += 1;
            } else if let Some((start, end)) = retry {
                i = start;
                j = end + 1;
                retry = Some((i, j));
            } else {
                return false;
            }
        }
        pattern[i..].iter().all(|&b| b == b'*')
    }

    fn tracked(registrations: &[String], name: &[u8]) -> bool {
        let mut full = b".lake/build/".to_vec();
        full.extend_from_slice(name);
        registrations.iter().any(|spec| {
            if spec.contains('*') {
                wildcard(spec.as_bytes(), &full)
                    || (spec.contains("/**/")
                        && wildcard(spec.replace("/**/", "/").as_bytes(), &full))
            } else {
                full.strip_prefix(spec.as_bytes())
                    .is_some_and(|rest| rest.is_empty() || rest.starts_with(b"/"))
            }
        })
    }

    fn retired(name: &[u8]) -> bool {
        if let Some(leaf) = name.strip_prefix(b"stratalint/") {
            !leaf.contains(&b'/') && leaf.starts_with(b"raw-lean-report.json")
        } else if let Some(leaf) = name.strip_prefix(b"lean-inspector/") {
            !leaf.contains(&b'/') && (leaf.starts_with(b"report.zip") || leaf == b"inputs.json")
        } else {
            false
        }
    }

    fn tar_error(error: io::Error) -> String {
        let reason = error.to_string();
        if reason.contains("cksum")
            || reason.contains("checksum")
            || reason.contains("numeric field")
        {
            "tarfile.ReadError: invalid header".into()
        } else if error.kind() == io::ErrorKind::UnexpectedEof {
            "tarfile.ReadError: unexpected end of data".into()
        } else if error.kind() == io::ErrorKind::InvalidInput && reason.contains("deflate") {
            "tarfile.ReadError: invalid compressed data".into()
        } else {
            format!("tarfile.ReadError: {reason}")
        }
    }

    fn display_name(name: &[u8]) -> String {
        use std::fmt::Write;
        let mut text = String::new();
        for chunk in name.utf8_chunks() {
            text.push_str(chunk.valid());
            for byte in chunk.invalid() {
                write!(text, "\\udc{byte:02x}").expect("writing to a String");
            }
        }
        text
    }

    fn extract(file: File, stage: &Stage<'_>, paths: &mut BTreeSet<PathBuf>) -> Result<(), String> {
        let mut input = BufReader::new(file);
        let header = input.fill_buf().map_err(tar_error)?;
        if !header.starts_with(&[0x1f, 0x8b]) {
            return Err("tarfile.ReadError: not a gzip file".into());
        }
        if header.get(2) != Some(&8) {
            return Err("tarfile.CompressionError: unknown compression method".into());
        }
        // The streaming reader requires a first header. A zero block is a
        // valid empty tar, but a gzip stream with no tar bytes is not.
        let mut gzip = GzDecoder::new(input);
        let mut first = Vec::with_capacity(512);
        gzip.by_ref()
            .take(512)
            .read_to_end(&mut first)
            .map_err(tar_error)?;
        match first.len() {
            0 => return Err("tarfile.ReadError: empty file".into()),
            512 => (),
            _ => return Err("tarfile.ReadError: truncated header".into()),
        }
        let mut archive = tar::Archive::new(first.as_slice().chain(gzip));
        for entry in archive.entries().map_err(tar_error)? {
            let mut entry = entry.map_err(tar_error)?;
            let kind = entry.header().entry_type();
            let mode = entry.header().mode().map_err(tar_error)? & 0o777;
            let bytes = entry.path_bytes();
            let mut name = bytes.as_ref();
            if kind.is_dir() {
                while let Some(shorter) = name.strip_suffix(b"/") {
                    name = shorter;
                }
            }
            let path = Path::new(OsStr::from_bytes(name));
            if !name.split(|&b| b == b'/').all(component) {
                return Err(format!(
                    "ValueError: invalid member path: {}",
                    display_name(name)
                ));
            }
            let (valid, write) = member(
                kind.is_file() || matches!(kind.as_byte(), b'7' | b'S'),
                tracked(stage.registrations, name),
                paths.contains(path),
                retired(name),
            );
            if !valid {
                return Err(format!(
                    "ValueError: invalid archived Actions shard path: {}",
                    display_name(name)
                ));
            }
            if !write {
                continue;
            }
            let target = stage.unpacked.join(path);
            paths.insert(path.to_owned());
            let parent = target.parent().ok_or("ValueError: missing parent")?;
            fs::create_dir_all(parent).map_err(|e| file_error(parent.as_os_str(), e))?;
            let mut out =
                File::create_new(&target).map_err(|e| file_error(target.as_os_str(), e))?;
            let size = entry.size();
            let copied = io::copy(&mut entry, &mut out).map_err(|e| {
                if e.raw_os_error().is_some() {
                    file_error(target.as_os_str(), e)
                } else {
                    tar_error(e)
                }
            })?;
            if copied != size {
                return Err("tarfile.ReadError: unexpected end of data".into());
            }
            out.set_permissions(Permissions::from_mode(mode))
                .map_err(|e| file_error(target.as_os_str(), e))?;
        }
        Ok(())
    }

    fn observe_one(stage: &Stage<'_>, key: &str, expected: &str) -> Result<Observation, String> {
        if !crate::digest(expected) {
            return Err("ValueError: invalid Actions shard entry".into());
        }
        let name = format!("{expected}.tar.gz");
        let bundled = stage
            .preparation
            .map(|p| p.join("shards").join(&name))
            .filter(|p| p.is_file());
        let is_bundled = bundled.is_some();
        let path = bundled.unwrap_or_else(|| {
            stage
                .workspace
                .join("build/lean-cache/shards/payload")
                .join(&name)
        });
        let mut result = Observation {
            actual: None,
            paths: BTreeSet::new(),
        };
        let input = if path.is_file() {
            let error = |e| file_error(path.as_os_str(), e);
            let mut file = File::open(&path).map_err(error)?;
            let mut hasher = Sha256::new();
            io::copy(&mut file, &mut hasher).map_err(error)?;
            result.actual = Some(format!("{:x}", hasher.finalize()));
            Some(file)
        } else {
            None
        };
        match payload(is_bundled, result.actual.as_deref() == Some(expected)) {
            Payload::Miss => return Ok(result),
            Payload::Reject => {
                return Err(format!(
                    "ValueError: bundled preparation shard SHA-256 mismatch: {name}"
                ));
            }
            Payload::Extract => {
                let mut file = input.ok_or("ValueError: missing verified payload")?;
                file.rewind().map_err(|e| file_error(path.as_os_str(), e))?;
                extract(file, stage, &mut result.paths)?;
            }
        }
        if let Some(paths) = stage.required.get(key) {
            let required = paths
                .as_array()
                .ok_or("ValueError: invalid required Actions shard inventory")?;
            let present: Vec<_> = required
                .iter()
                .map(|p| {
                    p.as_str()
                        .is_some_and(|s| result.paths.contains(Path::new(s)))
                })
                .collect();
            if !covers_required(&present) {
                return Err(
                    "ValueError: Actions payload omits a required compiler or report output".into(),
                );
            }
        }
        Ok(result)
    }

    pub(crate) fn observe_batch(
        stage: &Stage<'_>,
        selected: &BTreeMap<String, String>,
    ) -> Result<Staged, String> {
        if selected.is_empty() {
            return Ok(Staged::default());
        }
        // Never merge into a previous extraction or traverse a supplied alias.
        match fs::symlink_metadata(stage.unpacked) {
            Ok(_) => {
                return Err(file_error(
                    stage.unpacked.as_os_str(),
                    rustix::io::Errno::EXIST.into(),
                ));
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(file_error(stage.unpacked.as_os_str(), e)),
        }
        let jobs: Vec<_> = selected.iter().collect();
        let observations = ordered_map(jobs.len(), |i| {
            let (key, digest) = jobs[i];
            observe_one(stage, key, digest)
        })?;
        let mut staged = Staged::default();
        for ((key, _), observed) in jobs.into_iter().zip(observations) {
            staged.verified.insert(key.clone(), observed.actual);
            if stage.continuation {
                staged.paths.extend(observed.paths);
            }
        }
        Ok(staged)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use flate2::{Compression, write::GzEncoder};
        use serde_json::json;
        use std::os::unix::fs::symlink;
        use std::sync::Mutex;
        use std::time::Duration;

        struct Fixture(PathBuf);

        impl Fixture {
            fn new() -> Self {
                let root =
                    std::env::temp_dir().join(format!("actions-stage-{}", uuid::Uuid::new_v4()));
                fs::create_dir(&root).unwrap();
                fs::create_dir_all(root.join("build/lean-cache/shards/payload")).unwrap();
                fs::create_dir(root.join("shards")).unwrap();
                Self(root)
            }

            fn stage<'a>(
                &'a self,
                output: &'a Path,
                rules: &'a [String],
                required: &'a Value,
            ) -> Stage<'a> {
                Stage {
                    workspace: &self.0,
                    preparation: None,
                    unpacked: output,
                    registrations: rules,
                    required,
                    continuation: required == &json!({}),
                }
            }

            fn put(&self, bytes: &[u8]) -> String {
                let sha = format!("{:x}", Sha256::digest(bytes));
                fs::write(self.payload(&sha), bytes).unwrap();
                sha
            }

            fn payload(&self, sha: &str) -> PathBuf {
                self.0
                    .join(format!("build/lean-cache/shards/payload/{sha}.tar.gz"))
            }
        }

        impl Drop for Fixture {
            fn drop(&mut self) {
                fs::remove_dir_all(&self.0).unwrap();
            }
        }

        fn archive(rows: &[(&str, u8, &[u8])]) -> Vec<u8> {
            let mut tar = tar::Builder::new(GzEncoder::new(Vec::new(), Compression::fast()));
            for &(name, kind, bytes) in rows {
                let mut header = tar::Header::new_ustar();
                // Include names rejected by the safe builder API.
                header.as_mut_bytes()[..name.len()].copy_from_slice(name.as_bytes());
                header.set_entry_type(tar::EntryType::new(kind));
                header.set_mode(0o6751);
                header.set_size(bytes.len() as u64);
                header.set_cksum();
                tar.append(&header, bytes).unwrap();
            }
            tar.into_inner().unwrap().finish().unwrap()
        }

        fn single(digest: &str) -> BTreeMap<String, String> {
            BTreeMap::from([("group".to_owned(), digest.to_owned())])
        }

        #[test]
        fn pax_path_controls_registration_extraction_and_diagnostics() {
            let fixture = Fixture::new();
            let output = fixture.0.join("unpacked");
            let rules = [".lake/build/lib/**/*.olean".to_owned()];
            let required = json!({});
            let stage = fixture.stage(&output, &rules, &required);
            let with_path = |name: &[u8]| {
                let mut tar = tar::Builder::new(GzEncoder::new(Vec::new(), Compression::fast()));
                tar.append_pax_extensions([("path", name)]).unwrap();
                let mut header = tar::Header::new_ustar();
                header.set_path("lib/fallback.olean").unwrap();
                header.set_mode(0o644);
                header.set_size(1);
                header.set_cksum();
                tar.append(&header, &b"A"[..]).unwrap();
                single(&fixture.put(&tar.into_inner().unwrap().finish().unwrap()))
            };
            for (name, reason) in [
                (b"../outside".as_slice(), "invalid member path: ../outside"),
                (
                    b"other/\xff",
                    "invalid archived Actions shard path: other/\\udcff",
                ),
            ] {
                assert_eq!(
                    observe_batch(&stage, &with_path(name)).unwrap_err(),
                    format!("ValueError: {reason}")
                );
            }
            let name = format!("lib/lean/D5/{}Ω.olean", "x".repeat(100));
            let seen = observe_batch(&stage, &with_path(name.as_bytes())).unwrap();
            assert_eq!(seen.paths, BTreeSet::from([PathBuf::from(&name)]));
            assert_eq!(fs::read(output.join(name)).unwrap(), b"A");
            assert!(!output.join("lib/fallback.olean").exists());
        }

        #[test]
        fn partial_batch_keeps_only_the_verified_files_for_the_installer() {
            let fixture = Fixture::new();
            let output = fixture.0.join("unpacked");
            let rules = [".lake/build/lib".to_owned()];
            let required = json!({});
            let stage = fixture.stage(&output, &rules, &required);
            let mut selected = BTreeMap::new();
            let mut expected = Staged::default();
            for i in 0..6 {
                let key = format!("{i:064x}");
                let name = format!("lib/lean/D5/M{i}.olean");
                let sha = fixture.put(&archive(&[(&name, b'0', &[i])]));
                let actual = match i {
                    1 => {
                        fs::remove_file(fixture.payload(&sha)).unwrap();
                        None
                    }
                    4 => {
                        fs::write(fixture.payload(&sha), b"damaged").unwrap();
                        Some(format!("{:x}", Sha256::digest(b"damaged")))
                    }
                    _ => {
                        expected.paths.insert(name.into());
                        Some(sha.clone())
                    }
                };
                expected.verified.insert(key.clone(), actual);
                selected.insert(key, sha);
            }
            let result = observe_batch(&stage, &selected).unwrap();
            assert_eq!(result.verified, expected.verified);
            assert_eq!(result.paths, expected.paths);
            for i in 0..6 {
                let path = output.join(format!("lib/lean/D5/M{i}.olean"));
                if matches!(i, 1 | 4) {
                    assert!(!path.exists());
                } else {
                    assert_eq!(fs::read(path).unwrap(), [i]);
                }
            }
        }

        #[test]
        fn real_payloads_keep_modes_paths_and_retired_exclusions() {
            let fixture = Fixture::new();
            let rules = [
                ".lake/build/lib/**/*.olean".to_owned(),
                ".lake/build/lean-inspector".to_owned(),
            ];
            let required = json!({});
            let first = fixture.put(&archive(&[
                ("lib/A.olean", b'0', b"A"),
                ("lib/D5/B.olean", b'0', b"B"),
                ("lean-inspector/report.zip.old", b'0', b"ignored"),
                ("lean-inspector/report.zip.old", b'0', b"ignored"),
            ]));
            let second = fixture.put(&archive(&[("lib/D5/C.olean", b'0', b"C")]));
            let mut selected = single(&first);
            selected.insert("extras".into(), second.clone());
            let output = fixture.0.join("unpacked");
            let stage = fixture.stage(&output, &rules, &required);
            let result = observe_batch(&stage, &selected).unwrap();
            assert_eq!(result.verified["group"], Some(first));
            assert_eq!(result.verified["extras"], Some(second));
            assert_eq!(
                result.paths,
                BTreeSet::from([
                    "lib/A.olean".into(),
                    "lib/D5/B.olean".into(),
                    "lib/D5/C.olean".into()
                ])
            );
            assert!(!output.join("lean-inspector").exists());
            for (name, body) in [
                ("lib/A.olean", "A"),
                ("lib/D5/B.olean", "B"),
                ("lib/D5/C.olean", "C"),
            ] {
                let path = output.join(name);
                assert_eq!(fs::read_to_string(&path).unwrap(), body);
                assert_eq!(
                    path.metadata().unwrap().permissions().mode() & 0o7777,
                    0o751
                );
            }
            let complete = fixture.0.join("complete");
            let stage = Stage {
                continuation: false,
                unpacked: &complete,
                required: &json!({"group":["lib/A.olean","lib/D5/B.olean"]}),
                ..stage
            };
            assert!(observe_batch(&stage, &selected).unwrap().paths.is_empty());
            assert!(complete.join("lib/D5/C.olean").is_file());
            assert!(!fixture.0.join(".lake").exists());
        }

        #[test]
        fn missing_corrupt_bundled_and_recovered_are_distinct() {
            let fixture = Fixture::new();
            let output = fixture.0.join("unpacked");
            let rules = [".lake/build/lib".to_owned()];
            let required = json!({"group":["lib/a"]});
            let mut stage = fixture.stage(&output, &rules, &required);
            let bytes = archive(&[("lib/a", b'0', b"restored")]);
            let sha = fixture.put(&bytes);
            let selected = single(&sha);
            assert!(
                observe_batch(&stage, &BTreeMap::new())
                    .unwrap()
                    .verified
                    .is_empty()
            );
            fs::remove_file(fixture.payload(&sha)).unwrap();
            assert_eq!(
                observe_batch(&stage, &selected).unwrap().verified["group"],
                None
            );
            fs::write(fixture.payload(&sha), b"damaged").unwrap();
            let wrong = format!("{:x}", Sha256::digest(b"damaged"));
            assert_eq!(
                observe_batch(&stage, &selected).unwrap().verified["group"],
                Some(wrong)
            );
            assert!(!output.exists());
            fixture.put(&bytes);
            stage.preparation = Some(&fixture.0);
            let bundled = fixture.0.join(format!("shards/{sha}.tar.gz"));
            fs::write(&bundled, b"broken").unwrap();
            assert_eq!(
                observe_batch(&stage, &selected).unwrap_err(),
                format!("ValueError: bundled preparation shard SHA-256 mismatch: {sha}.tar.gz")
            );
            assert!(!output.exists());
            fs::remove_file(&bundled).unwrap();
            assert_eq!(
                observe_batch(&stage, &selected).unwrap().verified["group"],
                Some(sha.clone())
            );
            assert_eq!(fs::read(output.join("lib/a")).unwrap(), b"restored");
            fs::rename(fixture.payload(&sha), bundled).unwrap();
            let next = fixture.0.join("next");
            let stage = Stage {
                unpacked: &next,
                ..stage
            };
            assert_eq!(
                observe_batch(&stage, &selected).unwrap().verified["group"],
                Some(sha)
            );
        }

        #[test]
        fn required_inventory_is_per_key_and_checks_only_written_members() {
            let fixture = Fixture::new();
            let rules = [".lake/build".to_owned()];
            let mut selected = single(&fixture.put(&archive(&[
                ("lib/a", b'0', b"abc"),
                ("stratalint/raw-lean-report.json", b'0', b"ignored"),
            ])));
            selected.insert(
                "extras".into(),
                fixture.put(&archive(&[("lib/b", b'0', b"other")])),
            );
            for (n, absent) in ["lib/b", "stratalint/raw-lean-report.json"]
                .iter()
                .enumerate()
            {
                let output = fixture.0.join(format!("attempt-{n}"));
                let required = json!({"group":[absent]});
                let stage = fixture.stage(&output, &rules, &required);
                assert_eq!(
                    observe_batch(&stage, &selected).unwrap_err(),
                    "ValueError: Actions payload omits a required compiler or report output"
                );
            }
        }

        #[test]
        fn unsafe_duplicate_unregistered_and_link_members_are_rejected() {
            let fixture = Fixture::new();
            let rules = [".lake/build/lib".to_owned()];
            let output = fixture.0.join("unpacked");
            let required = json!({});
            let stage = fixture.stage(&output, &rules, &required);
            for name in ["../escape", "/escape", "lib/../escape", "lib//a", "lib/./a"] {
                let sha = fixture.put(&archive(&[(name, b'0', b"x")]));
                assert_eq!(
                    observe_batch(&stage, &single(&sha)).unwrap_err(),
                    format!("ValueError: invalid member path: {name}")
                );
            }
            for (name, kind) in [
                ("lib/a", b'1'),
                ("lib/b", b'2'),
                ("lib/c", b'5'),
                ("lib/dir/", b'5'),
                ("library/a", b'0'),
                ("lean-inspector/report.zip", b'0'),
            ] {
                let sha = fixture.put(&archive(&[(name, kind, b"")]));
                assert_eq!(
                    observe_batch(&stage, &single(&sha)).unwrap_err(),
                    format!(
                        "ValueError: invalid archived Actions shard path: {}",
                        name.trim_end_matches('/')
                    )
                );
            }
            assert!(!output.exists());
            assert!(!fixture.0.join("escape").exists());
            let sha = fixture.put(&archive(&[
                ("lib/a", b'0', b"first"),
                ("lib/a", b'0', b"second"),
            ]));
            assert_eq!(
                observe_batch(&stage, &single(&sha)).unwrap_err(),
                "ValueError: invalid archived Actions shard path: lib/a"
            );
            assert_eq!(fs::read(output.join("lib/a")).unwrap(), b"first");
        }

        #[test]
        fn equal_digests_still_run_each_key_and_create_exclusively() {
            let fixture = Fixture::new();
            let rules = [".lake/build".to_owned()];
            let output = fixture.0.join("unpacked");
            let required = json!({});
            let stage = fixture.stage(&output, &rules, &required);
            let mut selected = single(&fixture.put(&archive(&[])));
            selected.insert("extras".into(), selected["group"].clone());
            let result = observe_batch(&stage, &selected).unwrap();
            assert_eq!(result.verified.len(), 2);
            assert!(!output.exists());
            let sha = fixture.put(&archive(&[("lib/a", b'0', b"body")]));
            selected = single(&sha);
            selected.insert("extras".into(), sha);
            let error = observe_batch(&stage, &selected).unwrap_err();
            assert!(error.starts_with("FileExistsError: [Errno 17]"), "{error}");
            assert_eq!(fs::read(output.join("lib/a")).unwrap(), b"body");
        }

        #[test]
        fn private_root_cannot_alias_a_live_directory() {
            let fixture = Fixture::new();
            let output = fixture.0.join("unpacked");
            let required = json!({});
            let rules = [".lake/build".to_owned()];
            let stage = fixture.stage(&output, &rules, &required);
            symlink(&fixture.0, &output).unwrap();
            let sha = fixture.put(&archive(&[("lib/a", b'0', b"new")]));
            assert!(
                observe_batch(&stage, &single(&sha))
                    .unwrap_err()
                    .starts_with("FileExistsError:")
            );
            assert!(!fixture.0.join("lib").exists());
        }

        #[test]
        fn four_readers_replenish_while_earlier_keys_are_pending() {
            let readers = Mutex::new(std::collections::HashSet::new());
            let (notify, done) = mpsc::channel();
            let done = Mutex::new(done);
            let values = ordered_map(6, |i| {
                readers.lock().unwrap().insert(std::thread::current().id());
                if i < 3 {
                    done.lock()
                        .unwrap()
                        .recv_timeout(Duration::from_secs(5))
                        .unwrap();
                } else if i == 5 {
                    for _ in 0..3 {
                        notify.send(()).unwrap();
                    }
                }
                Ok(i)
            })
            .unwrap();
            assert_eq!(values, [0, 1, 2, 3, 4, 5]);
            assert_eq!(readers.into_inner().unwrap().len(), 4);
        }

        #[test]
        fn earlier_required_failure_wins_over_faster_bad_bundle() {
            let fixture = Fixture::new();
            let rules = [".lake/build/lib".to_owned()];
            let first = "8".repeat(64);
            let required = json!({(&first):["lib/missing"]});
            let output = fixture.0.join("unpacked");
            let mut stage = fixture.stage(&output, &rules, &required);
            stage.preparation = Some(&fixture.0);
            let good = fixture.put(&archive(&[("lib/a", b'0', b"ok")]));
            let other = "c".repeat(64);
            fs::write(fixture.0.join(format!("shards/{other}.tar.gz")), b"bad").unwrap();
            let (notify, done) = mpsc::channel();
            let done = Mutex::new(done);
            // Three readers block until the fourth has sent its failure and
            // picked up the last job. Arrival order must not decide the error.
            let result = ordered_map(5, |i| {
                if i == 1 {
                    let outcome = observe_one(&stage, "extras", &other);
                    assert!(
                        matches!(&outcome, Err(reason) if reason.starts_with("ValueError: bundled"))
                    );
                    return outcome.map(drop);
                }
                if i == 4 {
                    for _ in 0..3 {
                        notify.send(()).unwrap();
                    }
                } else {
                    done.lock()
                        .unwrap()
                        .recv_timeout(Duration::from_secs(5))
                        .unwrap();
                }
                if i == 0 {
                    observe_one(&stage, &first, &good).map(drop)
                } else {
                    Ok(())
                }
            });
            let omitted = "ValueError: Actions payload omits a required compiler or report output";
            assert_eq!(result.unwrap_err(), omitted);
            let selected = BTreeMap::from([(first, good), ("extras".into(), other)]);
            let retry = fixture.0.join("retry");
            let stage = Stage {
                unpacked: &retry,
                ..stage
            };
            assert_eq!(observe_batch(&stage, &selected).unwrap_err(), omitted);
            assert_eq!(fs::read(retry.join("lib/a")).unwrap(), b"ok");
        }

        #[test]
        fn empty_gzip_short_header_and_truncated_body_do_not_stage_successfully() {
            use std::io::Write;
            let fixture = Fixture::new();
            let required = json!({});
            let rules = [".lake/build/lib".to_owned()];
            let mut header = tar::Header::new_ustar();
            header.set_path("lib/a").unwrap();
            header.set_mode(0o600);
            header.set_size(2);
            header.set_cksum();
            for (i, (bytes, reason)) in [
                (b"".as_slice(), "empty file"),
                (b"partial", "truncated header"),
                (&[42; 512], "invalid header"),
                (header.as_bytes().as_slice(), "unexpected end of data"),
            ]
            .into_iter()
            .enumerate()
            {
                let mut gzip = GzEncoder::new(Vec::new(), Compression::fast());
                gzip.write_all(bytes).unwrap();
                let sha = fixture.put(&gzip.finish().unwrap());
                let output = fixture.0.join(format!("attempt-{i}"));
                let stage = fixture.stage(&output, &rules, &required);
                assert_eq!(
                    observe_batch(&stage, &single(&sha)).unwrap_err(),
                    format!("tarfile.ReadError: {reason}")
                );
            }
        }

        #[test]
        fn bad_gzip_is_a_hard_error_but_a_later_wrong_digest_is_a_miss() {
            let fixture = Fixture::new();
            let output = fixture.0.join("unpacked");
            let required = json!({});
            let stage = fixture.stage(&output, &[], &required);
            for (bytes, reason) in [
                (
                    b"not an archive".as_slice(),
                    "tarfile.ReadError: not a gzip file",
                ),
                (
                    &[0x1f, 0x8b, 0],
                    "tarfile.CompressionError: unknown compression method",
                ),
                (
                    &[0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 0, 7],
                    "tarfile.ReadError: invalid compressed data",
                ),
            ] {
                let sha = fixture.put(bytes);
                assert_eq!(observe_batch(&stage, &single(&sha)).unwrap_err(), reason);
                fs::write(fixture.payload(&sha), b"not this digest").unwrap();
                let result = observe_batch(&stage, &single(&sha)).unwrap();
                assert_eq!(
                    result.verified["group"],
                    Some(format!("{:x}", Sha256::digest(b"not this digest")))
                );
            }
            assert!(!output.exists());
        }
    }
}
