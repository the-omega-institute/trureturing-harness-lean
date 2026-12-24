//! Per-key observation in an installer's private staging directory.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(any(test, verus_keep_ghost))]
pub(crate) mod continuation;
#[cfg(any(test, verus_keep_ghost))]
pub(crate) mod guard;
#[cfg(any(test, verus_keep_ghost))]
pub(crate) mod native;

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

// PurePosixPath validates the spelling before registration. A NUL in a
// registered output is a separate filesystem error, after retired filtering.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (part.len() > 0 && !(part.len() == 1 && part@[0] == 46)
        && !(part.len() == 2 && part@[0] == 46 && part@[1] == 46))
))]
fn component(part: &[u8]) -> bool {
    !part.is_empty()
        && !(part.len() == 1 && part[0] == 46)
        && !(part.len() == 2 && part[0] == 46 && part[1] == 46)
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
    use crate::{
        actions_identity::runtime::{file_error, stream_error},
        legacy_seed::install_readers,
    };
    use flate2::bufread::DeflateDecoder;
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::ffi::OsStr;
    use std::fs::{self, File, Permissions};
    use std::io::{self, BufRead, BufReader, Read, Seek, Write};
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
        pub(crate) quoted: bool,
        pub(crate) continuation: bool,
        pub(crate) semantics: super::guard::Resolve,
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

    fn invalid_header(reason: &str) -> bool {
        reason.contains("cksum") || reason.contains("checksum") || reason.contains("numeric field")
    }

    fn tar_error(error: io::Error) -> String {
        let reason = error.to_string();
        if invalid_header(&reason) {
            "tarfile.ReadError: invalid header".into()
        } else if error.kind() == io::ErrorKind::UnexpectedEof
            || reason.contains("unexpected EOF during skip")
        {
            "tarfile.ReadError: unexpected end of data".into()
        } else if error.kind() == io::ErrorKind::InvalidInput && reason.contains("deflate") {
            "tarfile.ReadError: invalid compressed data".into()
        } else {
            format!("tarfile.ReadError: {reason}")
        }
    }

    pub(super) fn display_name(name: &[u8]) -> String {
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

    // The issued r|gz reader consumes the first deflate stream. A trailer
    // is not required. The whole file was already checked against its digest.
    fn open_stream(file: File) -> Result<(impl Read, bool), String> {
        let mut input = BufReader::new(file);
        let mut header = Vec::with_capacity(10);
        input
            .by_ref()
            .take(10)
            .read_to_end(&mut header)
            .map_err(tar_error)?;
        if !header.starts_with(&[0x1f, 0x8b]) {
            return Err("tarfile.ReadError: not a gzip file".into());
        }
        if header.get(2) != Some(&8) {
            return Err("tarfile.CompressionError: unsupported compression method".into());
        }
        const SHORT: &str = "TypeError: ord() expected a character, but string of length 0 found";
        let flags = *header.get(3).ok_or(SHORT)?;
        let extra = if flags & 4 != 0 {
            let mut length = [0; 2];
            input.read_exact(&mut length).map_err(|e| {
                if e.kind() == io::ErrorKind::UnexpectedEof {
                    SHORT.into()
                } else {
                    tar_error(e)
                }
            })?;
            u16::from_le_bytes(length)
        } else {
            0
        };
        let mut decoder = DeflateDecoder::new(input);
        // In tarfile's streaming mode XLEN counts a *decompressed* read.
        // It advances the tar offset even when the read is shorter than XLEN.
        let mut advanced = false;
        if extra != 0 {
            let mut discard = Vec::new();
            read_prefix(&mut decoder, u64::from(extra), &mut discard)?;
            advanced = !discard.is_empty();
        }
        let input = decoder.get_mut();
        for field in [8, 16] {
            if flags & field != 0 {
                input.skip_until(0).map_err(tar_error)?;
            }
        }
        if flags & 2 != 0 {
            io::copy(&mut input.by_ref().take(2), &mut io::sink()).map_err(tar_error)?;
        }
        Ok((decoder, advanced))
    }

    fn read_prefix(stream: &mut impl Read, limit: u64, data: &mut Vec<u8>) -> Result<(), String> {
        match stream.take(limit).read_to_end(data) {
            Ok(_) => Ok(()),
            // The stream can end without a trailer. The member reader still
            // requires all requested bytes and the final padding.
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => Ok(()),
            Err(e) => Err(tar_error(e)),
        }
    }

    // TarInfo parses all numeric header fields even when only mode is
    // applied. Empty fields are zero and GNU base-256 fields are signed.
    fn number(field: &[u8]) -> Option<i128> {
        if matches!(field[0], 0x80 | 0xff) {
            let initial = if field[0] == 0xff { -1i128 } else { 0 };
            return Some(
                field[1..]
                    .iter()
                    .fold(initial, |n, &b| (n << 8) | i128::from(b)),
            );
        }
        let text = std::str::from_utf8(field.split(|&b| b == 0).next()?)
            .ok()?
            .trim_ascii();
        if text.is_empty() {
            Some(0)
        } else {
            i128::from_str_radix(text, 8).ok()
        }
    }

    fn header_mode(header: &tar::Header) -> Option<u32> {
        let h = header.as_old();
        for field in [&h.uid[..], &h.gid, &h.mtime, &h.size] {
            number(field)?;
        }
        if let Some(u) = header.as_ustar() {
            number(&u.dev_major)?;
            number(&u.dev_minor)?;
        }
        Some((number(&h.mode)? & 0o777) as u32)
    }

    // Finish each 1 MiB read before writing it. A truncated member must not
    // leave a partial final chunk, even if a write would also fail.
    fn copy_member(
        input: &mut impl Read,
        out: &mut impl Write,
        buffer: &mut Vec<u8>,
        mut remaining: u64,
    ) -> Result<(), String> {
        while remaining != 0 {
            let block = remaining.min(1024 * 1024) as usize;
            buffer.resize(block, 0);
            input.read_exact(buffer).map_err(tar_error)?;
            // The open stream reports errno alone. Opening the file and
            // setting its mode still report the destination path.
            out.write_all(buffer).map_err(stream_error)?;
            remaining -= block as u64;
        }
        Ok(())
    }

    fn extract(file: File, stage: &Stage<'_>, paths: &mut BTreeSet<PathBuf>) -> Result<(), String> {
        let (mut gzip, advanced) = open_stream(file)?;
        let mut first = Vec::with_capacity(512);
        read_prefix(&mut gzip, 512, &mut first)?;
        match first.len() {
            n if n < 512 && advanced => return Ok(()),
            0 => return Err("tarfile.ReadError: empty file".into()),
            512 => (),
            _ => return Err("tarfile.ReadError: truncated header".into()),
        }
        let mut archive = tar::Archive::new(first.as_slice().chain(gzip));
        let mut global_name = None;
        let mut buffer = Vec::new();
        for (index, entry) in archive.entries().map_err(tar_error)?.enumerate() {
            // A malformed initial header is fatal. After a complete member,
            // the stream reader treats a short or invalid next header as EOF.
            let mut entry = match entry {
                Ok(e) => e,
                Err(e) => {
                    let reason = e.to_string();
                    if (index > 0 || advanced)
                        && (reason.contains("failed to read entire block")
                            || invalid_header(&reason))
                    {
                        break;
                    }
                    return Err(tar_error(e));
                }
            };
            let Some(mode) = header_mode(entry.header()) else {
                if index > 0 || advanced {
                    break;
                }
                return Err("tarfile.ReadError: invalid header".into());
            };
            let kind = entry.header().entry_type();
            let global = kind.is_pax_global_extensions();
            let mut local_name = None;
            if let Some(fields) = entry.pax_extensions().map_err(tar_error)? {
                for field in fields {
                    let field = field.map_err(tar_error)?;
                    if field.key_bytes() == b"path" {
                        local_name = Some(field.value_bytes().to_vec());
                    }
                }
            }
            if global {
                if local_name.is_some() {
                    global_name = local_name;
                }
                continue;
            }
            let bytes = entry.path_bytes();
            let pax = local_name.as_ref().or(global_name.as_ref());
            let mut name = pax.map_or(bytes.as_ref(), Vec::as_slice);
            // The V7 type is inferred before a PAX path replaces the header name.
            let raw = entry.header().as_old();
            let old_dir = raw.linkflag[0] == 0
                && raw
                    .name
                    .split(|&b| b == 0)
                    .next()
                    .is_some_and(|s| s.ends_with(b"/"));
            if kind.is_dir() || old_dir || pax.is_some() {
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
                !old_dir && (kind.is_file() || matches!(kind.as_byte(), b'7' | b'S')),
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
            if name.contains(&0) {
                return Err("ValueError: embedded null byte".into());
            }
            let target = stage.unpacked.join(path);
            paths.insert(path.to_owned());
            let parent = target.parent().ok_or("ValueError: missing parent")?;
            fs::create_dir_all(parent).map_err(|e| file_error(parent.as_os_str(), e))?;
            let mut out =
                File::create_new(&target).map_err(|e| file_error(target.as_os_str(), e))?;
            let size = entry.size();
            copy_member(&mut entry, &mut out, &mut buffer, size)?;
            out.set_permissions(Permissions::from_mode(mode))
                .map_err(|e| file_error(target.as_os_str(), e))?;
        }
        Ok(())
    }

    // Compare Python strings. Quoting maps a literal U+E000 and a
    // surrogate-escaped byte to different words. Decoding the requested
    // path to Unix bytes instead would collapse adjacent surrogate words
    // that happen to form valid UTF-8.
    fn quoted_name(path: &Path) -> String {
        use crate::actions_identity::runtime::json_input::MARKER;
        use std::fmt::Write;
        let mut name = String::new();
        for chunk in path.as_os_str().as_bytes().utf8_chunks() {
            for c in chunk.valid().chars() {
                name.push(c);
                if c == MARKER {
                    name.push_str("e000");
                }
            }
            for byte in chunk.invalid() {
                write!(name, "{MARKER}dc{byte:02x}").expect("writing to a String");
            }
        }
        name
    }

    fn observe_one(stage: &Stage<'_>, key: &str, expected: &str) -> Result<Observation, String> {
        if !crate::digest(expected) {
            return Err("ValueError: invalid Actions shard entry".into());
        }
        let name = format!("{expected}.tar.gz");
        let bundled = match stage.preparation {
            Some(p) => {
                let file = p.join("shards").join(&name);
                stage.semantics.is_file(&file)?.then_some(file)
            }
            None => None,
        };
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
        let input = if stage.semantics.is_file(&path)? {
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
            let quoted = stage.quoted.then(|| {
                result
                    .paths
                    .iter()
                    .map(|p| quoted_name(p))
                    .collect::<BTreeSet<_>>()
            });
            let present: Vec<_> = required
                .iter()
                .map(|p| {
                    p.as_str().is_some_and(|s| match &quoted {
                        Some(names) => names.contains(s),
                        None => result.paths.contains(Path::new(s)),
                    })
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
    pub(crate) mod tests {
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
                    quoted: false,
                    continuation: required == &json!({}),
                    semantics: crate::actions_stage::guard::Resolve::Python312,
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

        pub(crate) fn archive(rows: &[(&str, u8, &[u8])]) -> Vec<u8> {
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
            let direct = with_path(b"lib/lean/D5/test.olean/");
            let result = observe_batch(&stage, &direct).unwrap();
            assert_eq!(
                result.paths,
                BTreeSet::from([PathBuf::from("lib/lean/D5/test.olean")])
            );
            fs::remove_dir_all(&output).unwrap();
            let name = format!("lib/lean/D5/{}Ω.olean", "x".repeat(100));
            let seen = observe_batch(&stage, &with_path(name.as_bytes())).unwrap();
            assert_eq!(seen.paths, BTreeSet::from([PathBuf::from(&name)]));
            assert_eq!(fs::read(output.join(name)).unwrap(), b"A");
            assert!(!output.join("lib/fallback.olean").exists());
        }

        #[test]
        fn required_paths_preserve_surrogateescaped_bytes_without_joining_them() {
            use crate::actions_identity::runtime::json_input::MARKER;
            let name = |bytes: &[u8]| quoted_name(Path::new(OsStr::from_bytes(bytes)));
            assert_eq!(name(b"lib/\xff"), format!("lib/{MARKER}dcff"));
            assert_ne!(name(b"lib/\xff"), name(br"lib/\udcff"));
            assert_eq!(
                name("lib/\u{e000}dcff".as_bytes()),
                format!("lib/{MARKER}e000dcff")
            );
            assert_ne!(
                name("lib/é".as_bytes()),
                format!("lib/{MARKER}dcc3{MARKER}dca9")
            );
            assert_eq!(name("lib/é".as_bytes()), "lib/é");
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
        fn short_write_reports_the_stream_error_without_the_private_path() {
            struct Limited(Vec<u8>);
            impl Write for Limited {
                fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                    if !self.0.is_empty() {
                        return Err(io::Error::from_raw_os_error(libc::EFBIG));
                    }
                    let n = bytes.len().min(8);
                    self.0.extend_from_slice(&bytes[..n]);
                    Ok(n)
                }

                fn flush(&mut self) -> io::Result<()> {
                    Ok(())
                }
            }

            let data = b"compiler product";
            let size = data.len() as u64;
            let mut buffer = Vec::new();
            let mut out = Limited(Vec::new());
            assert_eq!(
                copy_member(&mut &data[..8], &mut out, &mut buffer, size).unwrap_err(),
                "tarfile.ReadError: unexpected end of data"
            );
            assert!(out.0.is_empty());
            assert_eq!(
                copy_member(&mut &data[..], &mut out, &mut buffer, size).unwrap_err(),
                "OSError: [Errno 27] File too large"
            );
            assert_eq!(out.0, &data[..8]);
            let mut retry = Vec::new();
            copy_member(&mut &data[..], &mut retry, &mut buffer, size).unwrap();
            assert_eq!(retry, data);
        }

        #[test]
        fn truncated_member_keeps_only_complete_read_blocks() {
            let fixture = Fixture::new();
            let rules = [".lake/build/lib".to_owned()];
            let required = json!({});
            const BLOCK: usize = 1 << 20;
            for actual in [3, BLOCK - 1, BLOCK, BLOCK + 17] {
                let mut header = tar::Header::new_ustar();
                header.set_path("lib/output").unwrap();
                header.set_mode(0o600);
                header.set_size((actual + 1) as u64);
                header.set_cksum();
                let mut gz = GzEncoder::new(Vec::new(), Compression::fast());
                gz.write_all(header.as_bytes()).unwrap();
                gz.write_all(&vec![b'z'; actual]).unwrap();
                let sha = fixture.put(&gz.finish().unwrap());
                let output = fixture.0.join(format!("partial-{actual}"));
                let stage = fixture.stage(&output, &rules, &required);
                assert_eq!(
                    observe_batch(&stage, &single(&sha)).unwrap_err(),
                    "tarfile.ReadError: unexpected end of data"
                );
                assert_eq!(
                    fs::metadata(output.join("lib/output")).unwrap().len() as usize,
                    actual / BLOCK * BLOCK
                );
            }
        }

        #[test]
        fn invalid_later_header_stops_before_the_required_file_check() {
            let fixture = Fixture::new();
            let rules = [".lake/build/lib".to_owned()];
            let mut header = tar::Header::new_ustar();
            header.set_path("lib/A").unwrap();
            header.set_mode(0o751);
            header.set_size(3);
            header.set_cksum();
            let mut bad = header.clone();
            bad.as_old_mut().uid = *b"XXXXXXX\0";
            bad.set_cksum();
            let mut body = [0u8; 512];
            body[..3].copy_from_slice(b"ABC");
            for (i, tail) in [bad.as_bytes().as_slice(), &[42; 512], b"short"]
                .into_iter()
                .enumerate()
            {
                let mut gz = GzEncoder::new(Vec::new(), Compression::fast());
                gz.write_all(header.as_bytes()).unwrap();
                gz.write_all(&body).unwrap();
                gz.write_all(tail).unwrap();
                let selected = single(&fixture.put(&gz.finish().unwrap()));
                for missing in [false, true] {
                    let output = fixture.0.join(format!("attempt-{i}-{missing}"));
                    let required = json!({"group":[if missing {"lib/B"} else {"lib/A"}]});
                    let stage = fixture.stage(&output, &rules, &required);
                    let result = observe_batch(&stage, &selected);
                    if missing {
                        assert_eq!(
                            result.unwrap_err(),
                            "ValueError: Actions payload omits a required compiler or report output"
                        );
                    } else {
                        result.unwrap();
                    }
                    assert_eq!(fs::read(output.join("lib/A")).unwrap(), b"ABC");
                }
            }
            let mut gz = GzEncoder::new(Vec::new(), Compression::fast());
            gz.write_all(bad.as_bytes()).unwrap();
            let output = fixture.0.join("first");
            let required = json!({});
            let stage = fixture.stage(&output, &rules, &required);
            assert_eq!(
                observe_batch(&stage, &single(&fixture.put(&gz.finish().unwrap()))).unwrap_err(),
                "tarfile.ReadError: invalid header"
            );
        }

        #[test]
        fn issued_gzip_extra_length_advances_the_inflated_stream() {
            let fixture = Fixture::new();
            let rules = [".lake/build/lib".to_owned()];
            let required = json!({"group":["lib/A"]});
            let normal = archive(&[("lib/A", b'0', b"contents")]);
            for (i, (extra, expected)) in [
                (
                    b"XY\x03\0abc".as_slice(),
                    Some("tarfile.ReadError: invalid compressed data"),
                ),
                (b"\x03\x04\x01\0A", Some("tarfile.ReadError: empty file")),
                (
                    b"\x33\x34\x01\0A",
                    Some("ValueError: Actions payload omits a required compiler or report output"),
                ),
                (b"", None),
            ]
            .into_iter()
            .enumerate()
            {
                let mut encoded = normal[..10].to_vec();
                encoded[3] = 4;
                encoded.extend((extra.len() as u16).to_le_bytes());
                encoded.extend(extra);
                encoded.extend(&normal[10..]);
                let output = fixture.0.join(format!("extra-{i}"));
                let stage = fixture.stage(&output, &rules, &required);
                let result = observe_batch(&stage, &single(&fixture.put(&encoded)));
                assert_eq!(result.err().as_deref(), expected);
                assert_eq!(output.join("lib/A").exists(), expected.is_none());
            }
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
                    "tarfile.CompressionError: unsupported compression method",
                ),
                (
                    &[0x1f, 0x8b, 8],
                    "TypeError: ord() expected a character, but string of length 0 found",
                ),
                (&[0x1f, 0x8b, 8, 0], "tarfile.ReadError: empty file"),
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
