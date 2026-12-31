//! Read SDK archives without interpreting the contents of a checkpoint or module.
use crate::inspector_rows::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use super::transport::{Failure, Result};
#[cfg(not(verus_keep_ghost))]
use std::io::{self, Read, Write};

#[cfg(not(verus_keep_ghost))]
pub(super) const MEMBER: &str = "build/lean-cache/shards/compiler-checkpoints/unit";

#[cfg(not(verus_keep_ghost))]
pub(super) fn version() -> &'static str {
    use std::sync::LazyLock;
    static VERSION: LazyLock<String> = LazyLock::new(|| Compression::Zstd.version(MEMBER));
    &VERSION
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy)]
pub(super) enum Compression {
    Zstd,
    Gzip,
}

#[cfg(not(verus_keep_ghost))]
impl Compression {
    fn version(self, member: &str) -> String {
        use sha2::{Digest, Sha256};
        let method = match self {
            Self::Zstd => "zstd-without-long",
            Self::Gzip => "gzip",
        };
        format!("{:x}", Sha256::digest(format!("{member}|{method}|1.0")))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (enabled && 0 < units <= 512 && bytes > 0 && digest.len() == 64 &&
        (forall|i: int| 0 <= i < digest.len() ==>
            (48 <= #[trigger] digest@[i] <= 57 || 97 <= digest@[i] <= 102)) &&
        (forall|i: int| 0 <= i < key.len() ==>
            (#[trigger] key@[i] != 44 && key@[i] != 10 && key@[i] != 13))),
))]
fn available(enabled: bool, units: usize, bytes: u64, key: &[u8], digest: &[u8]) -> bool {
    if !enabled
        || units == 0
        || !crate::inputs::report_key_length(units)
        || bytes == 0
        || !crate::policy::report_digest(digest)
    {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= key.len(), forall|j: int| 0 <= j < i ==>
            (#[trigger] key@[j] != 44 && key@[j] != 10 && key@[j] != 13),
        decreases key.len() - i,
    ))]
    while i < key.len() {
        if matches!(key[i], 44 | 10 | 13) {
            return false;
        }
        i += 1;
    }
    true
}

// The SDK computes the address from the literal relative path, not the
// destination on disk. The same key can have several live content versions.
// Retry at the request boundary so a failed download does not reuse its URL.
#[cfg(not(verus_keep_ghost))]
pub(super) fn module(
    remote: &impl super::transport::Remote,
    enabled: bool,
    codec: Compression,
    key: &str,
    sha: &str,
    bytes: u64,
    dest: &std::fs::File,
) -> Result<bool> {
    if !available(
        enabled,
        key.encode_utf16().count(),
        bytes,
        key.as_bytes(),
        sha.as_bytes(),
    ) {
        return Ok(false);
    }
    let member = format!("build/lean-cache/modules/{sha}/payload");
    let version = codec.version(&member);
    super::transport::module_request(remote, || {
        let Some(hit) = super::blob::lookup(remote, key, &version, None)? else {
            return Ok(false);
        };
        if !equal_bytes(key.as_bytes(), hit.key.as_bytes()) {
            return Err(Failure::invalid("Unexpected module cache key"));
        }
        let input = remote.get(&hit.url)?;
        super::transport::write_verified(dest, |out| {
            unpack(codec, input, &member, sha, bytes, out)
        })?;
        Ok(true)
    })
}

// Like the Actions SDK, archive a single relative payload and bind the
// compression method into the version. The input is already a Report tar.gz.
#[cfg(not(verus_keep_ghost))]
fn envelope(
    codec: Compression,
    member: &str,
    file: &mut std::fs::File,
    bytes: u64,
) -> Result<std::fs::File> {
    use std::io::Seek;
    fn append(
        out: &mut impl Write,
        member: &str,
        file: &mut std::fs::File,
        bytes: u64,
    ) -> io::Result<()> {
        let mut tar = tar::Builder::new(out);
        let mut header = tar::Header::new_gnu();
        header.set_mode(0o600);
        header.set_size(bytes);
        tar.append_data(&mut header, member, file)?;
        tar.finish()
    }
    file.rewind()?;
    let mut stage = tempfile::tempfile()?;
    match codec {
        Compression::Zstd => {
            let mut out = zstd::Encoder::new(&stage, 3)?;
            append(&mut out, member, file, bytes)?;
            out.finish()?;
        }
        Compression::Gzip => {
            let mut out = flate2::write::GzEncoder::new(&stage, flate2::Compression::fast());
            append(&mut out, member, file, bytes)?;
            out.finish()?;
        }
    }
    stage.rewind()?;
    Ok(stage)
}

// A reservation, upload or finalization can lose its reply. The only positive
// result is an exact-key readback of the original payload, never an RPC ID.
#[cfg(not(verus_keep_ghost))]
pub(super) fn save_module(
    remote: &impl super::transport::Remote,
    codec: Compression,
    key: &str,
    sha: &str,
    bytes: u64,
    file: &mut std::fs::File,
    read: bool,
    write: bool,
) -> Result<()> {
    use super::{
        blob::lookup,
        transport::{https, module_request},
    };
    use serde_json::json;
    use std::io::Seek;
    if !available(
        read || write,
        key.encode_utf16().count(),
        bytes,
        key.as_bytes(),
        sha.as_bytes(),
    ) || !key.ends_with("-report")
    {
        return Err(Failure::invalid("invalid module cache address"));
    }
    let member = format!("build/lean-cache/modules/{sha}/payload");
    let version = codec.version(&member);
    let locate = || lookup(remote, key, &version, None);
    let existing = read && module_request(remote, locate)?.is_some_and(|loc| loc.key == key);
    if !existing && write {
        let mut frame = envelope(codec, &member, file, bytes)?;
        let size = frame.metadata()?.len();
        let result = module_request(remote, || {
            let reserve = remote.rpc("CreateCacheEntry", json!({"key":key,"version":version}))?;
            if reserve["ok"] != true {
                return Err(Failure::invalid("module reservation declined"));
            }
            let url = reserve["signed_upload_url"]
                .as_str()
                .or_else(|| reserve["signedUploadUrl"].as_str())
                .ok_or_else(|| Failure::invalid("missing module upload destination"))?;
            https(url)?;
            frame.rewind()?;
            remote.put(url, size, &mut frame)?;
            let receipt = remote.rpc(
                "FinalizeCacheEntryUpload",
                json!({"key":key,"version":version,"size_bytes":size.to_string()}),
            )?;
            if receipt["ok"] != true {
                return Err(Failure::invalid("module finalization declined"));
            }
            Ok(())
        });
        if !read {
            result?;
        }
    }
    if !read {
        return Err(Failure::invalid("module readback disabled"));
    }
    // Match restoreCheckpoint(waitForPublication=true). A delayed index
    // does not authorize a second reservation or a different key.
    for delay in [0, 1000, 2000, 4000, 8000, 16000] {
        if delay != 0 {
            if std::time::Duration::from_millis(delay) >= remote.remaining() {
                break;
            }
            remote.wait(delay);
        }
        if module_request(remote, || {
            let Some(location) = locate()? else {
                return Ok(false);
            };
            if location.key != key {
                return Err(Failure::invalid("unexpected module cache key"));
            }
            unpack(
                codec,
                remote.get(&location.url)?,
                &member,
                sha,
                bytes,
                &mut io::sink(),
            )?;
            Ok(true)
        })? {
            return Ok(());
        }
    }
    Err(Failure::invalid("module cache entry unavailable"))
}

enum Action {
    Skip,
    Reject,
    Copy,
}

// tar normalizes both regular-file flags to '0' and resolves local PAX paths.
#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action == Action::Skip) <==> name@ != member@,
    (action == Action::Copy) <==> (name@ == member@ && !seen && kind == 48
        && declared == expected && expected > 0),
    (action == Action::Reject) <==> (name@ == member@ && (seen || kind != 48
        || declared != expected || expected == 0)),
))]
fn select(
    name: &[u8],
    member: &[u8],
    seen: bool,
    kind: u8,
    declared: u64,
    expected: u64,
) -> Action {
    if !equal_bytes(name, member) {
        Action::Skip
    } else if seen || kind != 48u8 || declared != expected || expected == 0 {
        Action::Reject
    } else {
        Action::Copy
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (measured == Some(expected) && actual@ == digest@),
))]
fn verified(measured: Option<u64>, expected: u64, actual: &[u8], digest: &[u8]) -> bool {
    measured == Some(expected) && equal_bytes(actual, digest)
}

// A short HTTP body and an unfinished zstd frame can both raise UnexpectedEof.
// Preserve the transport failure before passing the reader to the decoder.
#[cfg(not(verus_keep_ghost))]
struct Download<R>(R);

#[cfg(not(verus_keep_ghost))]
impl<R: Read> Read for Download<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        loop {
            match self.0.read(buf) {
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(io::Error::other(Failure::from(e))),
                result => return result,
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn archive_error(error: io::Error) -> Failure {
    if let Some(failure) = error.get_ref().and_then(|e| e.downcast_ref::<Failure>()) {
        return failure.clone();
    }
    if error.kind() == io::ErrorKind::UnexpectedEof {
        Failure::invalid("Incomplete compiler SDK stream")
    } else {
        Failure::corrupt("Invalid compiler SDK archive")
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn install(
    input: impl Read,
    sha: &str,
    bytes: u64,
    dest: &std::path::Path,
) -> Result<()> {
    let parent = dest.parent().unwrap_or_else(|| std::path::Path::new("."));
    let mut staged = tempfile::NamedTempFile::new_in(parent)?;
    unpack(Compression::Zstd, input, MEMBER, sha, bytes, &mut staged)?;
    staged.flush()?;
    staged.persist(dest).map_err(|e| Failure::from(e.error))?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn unpack(
    codec: Compression,
    input: impl Read,
    member: &str,
    sha: &str,
    bytes: u64,
    staged: &mut impl Write,
) -> Result<()> {
    use sha2::{Digest, Sha256};
    let stream = Download(input);
    let decoder: Box<dyn Read + '_> = match codec {
        Compression::Zstd => Box::new(zstd::Decoder::new(stream)?),
        Compression::Gzip => Box::new(flate2::read::MultiGzDecoder::new(stream)),
    };
    let mut archive = tar::Archive::new(io::BufReader::new(decoder));
    // Scan past zero blocks through decoder EOF, including subsequent frames.
    archive.set_ignore_zeros(true);
    let mut measured = None;
    let mut hash = Sha256::new();
    for entry in archive.entries().map_err(archive_error)? {
        let mut entry = entry.map_err(archive_error)?;
        let kind = entry.header().entry_type();
        // path_bytes skips malformed PAX records. Never fall back to the raw
        // header name when an extension describing this member is unreadable.
        if !kind.is_pax_global_extensions() {
            if let Some(fields) = entry.pax_extensions().map_err(archive_error)? {
                for field in fields {
                    field.map_err(archive_error)?;
                }
            }
        }
        match select(
            &entry.path_bytes(),
            member.as_bytes(),
            measured.is_some(),
            kind.as_byte(),
            entry.size(),
            bytes,
        ) {
            Action::Skip => continue,
            Action::Reject => return Err(Failure::corrupt("Invalid compiler SDK member or size")),
            Action::Copy => {}
        }
        let mut buf = [0; 32 * 1024];
        let mut count = 0;
        loop {
            let n = entry.read(&mut buf).map_err(archive_error)?;
            if n == 0 {
                break;
            }
            staged.write_all(&buf[..n])?;
            hash.update(&buf[..n]);
            count += n as u64;
        }
        measured = Some(count);
    }
    let actual = format!("{:x}", hash.finalize());
    if !verified(measured, bytes, actual.as_bytes(), sha.as_bytes()) {
        return Err(Failure::corrupt(
            "Compiler SDK payload differs in digest or size",
        ));
    }
    Ok(())
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::{install, MEMBER};
    use sha2::{Digest, Sha256};
    use std::{
        fs,
        io::{self, Read},
    };
    use tar::{Builder, EntryType, Header};

    // The inner bytes are deliberately not a decodable gzip stream.
    const PAYLOAD: &[u8] = b"\x1f\x8b\x08opaque checkpoint";

    fn digest() -> String {
        format!("{:x}", Sha256::digest(PAYLOAD))
    }

    fn append(tar: &mut Builder<Vec<u8>>, name: &str, kind: EntryType, data: &[u8]) {
        let mut header = Header::new_ustar();
        header.set_entry_type(kind);
        header.set_size(data.len() as u64);
        tar.append_data(&mut header, name, data).unwrap();
    }

    fn archive(name: &str, kind: EntryType, data: &[u8]) -> Vec<u8> {
        let mut tar = Builder::new(Vec::new());
        append(&mut tar, name, kind, data);
        tar.into_inner().unwrap()
    }

    fn frame(tar: &[u8]) -> Vec<u8> {
        zstd::encode_all(tar, 1).unwrap()
    }

    #[test]
    fn pax_overrides_decoy_and_real_names_and_only_the_unit_is_installed() {
        let mut tar = Builder::new(Vec::new());
        let long = "x".repeat(128);
        tar.append_pax_extensions([("path", long.as_bytes())])
            .unwrap();
        append(&mut tar, MEMBER, EntryType::Regular, b"decoy");
        tar.append_pax_extensions([("path", MEMBER.as_bytes())])
            .unwrap();
        append(&mut tar, "short", EntryType::Regular, PAYLOAD);
        let mut raw = tar.into_inner().unwrap();
        raw.resize(raw.len() + 1024 * 1024, 0);
        let root = tempfile::tempdir().unwrap();
        let dest = root.path().join("unit");
        fs::write(&dest, b"old").unwrap();
        install(
            frame(&raw).as_slice(),
            &digest(),
            PAYLOAD.len() as u64,
            &dest,
        )
        .unwrap();
        assert_eq!(fs::read(&dest).unwrap(), PAYLOAD);
        assert_eq!(fs::read_dir(root.path()).unwrap().count(), 1);
    }

    #[test]
    fn damaged_archives_and_late_conflicts_preserve_the_previous_unit() {
        let root = tempfile::tempdir().unwrap();
        let dest = root.path().join("unit");
        fs::write(&dest, b"old").unwrap();
        let good = archive(MEMBER, EntryType::Regular, PAYLOAD);
        let mut damaged = good.clone();
        damaged[0] ^= 1;
        let mut duplicate = frame(&good);
        duplicate.extend(frame(&archive(MEMBER, EntryType::Regular, PAYLOAD)));
        let mut trailing = good.clone();
        trailing.extend_from_slice(b"short header");
        let mut wrong = PAYLOAD.to_vec();
        wrong[0] ^= 1;
        for data in [
            b"not zstd".to_vec(),
            frame(&damaged),
            frame(&good[..514]),
            frame(&trailing),
            duplicate,
            frame(&archive("another-unit", EntryType::Regular, PAYLOAD)),
            frame(&archive(MEMBER, EntryType::Symlink, PAYLOAD)),
            frame(&archive(MEMBER, EntryType::Regular, &wrong)),
            frame(&archive(MEMBER, EntryType::Regular, b"short")),
        ] {
            let failure =
                install(data.as_slice(), &digest(), PAYLOAD.len() as u64, &dest).unwrap_err();
            assert!(failure.corrupt, "{failure}");
            assert_eq!(fs::read(&dest).unwrap(), b"old");
        }
        assert_eq!(fs::read_dir(root.path()).unwrap().count(), 1);
    }

    struct Cut;
    impl Read for Cut {
        fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
            Err(io::ErrorKind::UnexpectedEof.into())
        }
    }

    #[test]
    fn interrupted_download_and_unfinished_frame_have_distinct_failures() {
        let root = tempfile::tempdir().unwrap();
        let dest = root.path().join("unit");
        let compressed = frame(&archive(MEMBER, EntryType::Regular, PAYLOAD));
        let size = PAYLOAD.len() as u64;
        for end in [3, compressed.len() - 1] {
            let failure = install(&compressed[..end], &digest(), size, &dest).unwrap_err();
            assert!(!failure.corrupt);
            assert_eq!(failure.to_string(), "Incomplete compiler SDK stream");
        }
        // Even after a complete frame, the download still has to reach EOF.
        for end in [3, compressed.len()] {
            let input = compressed[..end].chain(Cut);
            let failure = install(input, &digest(), size, &dest).unwrap_err();
            assert!(!failure.corrupt);
            assert_eq!(failure.to_string(), "fetch failed");
        }
        assert_eq!(fs::read_dir(root.path()).unwrap().count(), 0);
        install(compressed.as_slice(), &digest(), size, &dest).unwrap();
        assert_eq!(fs::read(&dest).unwrap(), PAYLOAD);
    }

    #[test]
    fn failed_persist_is_an_output_error_and_removes_the_staging_file() {
        let root = tempfile::tempdir().unwrap();
        let dest = root.path().join("directory");
        fs::create_dir(&dest).unwrap();
        let data = frame(&archive(MEMBER, EntryType::Regular, PAYLOAD));
        let failure = install(data.as_slice(), &digest(), PAYLOAD.len() as u64, &dest).unwrap_err();
        assert!(!failure.corrupt);
        assert!(dest.is_dir());
        assert_eq!(fs::read_dir(root.path()).unwrap().count(), 1);
    }

    #[test]
    fn unavailable_staging_directory_does_not_start_the_download() {
        struct Unread;
        impl Read for Unread {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                panic!("failed staging must precede archive decoding");
            }
        }
        let root = tempfile::tempdir().unwrap();
        let dest = root.path().join("absent/checkpoint");
        assert!(install(Unread, &digest(), PAYLOAD.len() as u64, &dest).is_err());
        assert!(!dest.exists());
    }

    #[test]
    fn module_writes_preserve_the_sdk_version_and_wait_for_exact_readback() {
        use super::{save_module, Compression, Failure};
        use crate::report_cache::transport::{Remote, Result};
        use serde_json::{json, Value};
        use std::{io::Write, sync::Mutex};

        const KEY: &str = "v4.35.0-D5.tar.gz-report";
        #[derive(Default)]
        struct State {
            calls: Vec<&'static str>,
            waits: Vec<u64>,
            archive: Vec<u8>,
            visible: bool,
        }
        struct Service {
            case: &'static str,
            version: String,
            state: Mutex<State>,
        }
        impl Remote for Service {
            fn page(&self, _: &str, _: u64) -> Result<Value> {
                panic!("unexpected inventory")
            }
            fn wait(&self, delay: u64) {
                self.state.lock().unwrap().waits.push(delay);
            }
            fn rpc(&self, method: &'static str, args: Value) -> Result<Value> {
                let mut state = self.state.lock().unwrap();
                assert_eq!(args["key"], KEY);
                assert_eq!(args["version"], self.version);
                assert!(args.get("restore_keys").is_none());
                state.calls.push(method);
                match method {
                    "GetCacheEntryDownloadURL" => {
                        if !state.visible || self.case == "delayed" && state.waits.len() < 5 {
                            return Ok(json!({"ok":false}));
                        }
                        Ok(
                            json!({"ok":true,"matched_key":if self.case=="wrong"{"wrong"}else{KEY},"signed_download_url":"https://blob.invalid/read"}),
                        )
                    }
                    "CreateCacheEntry" => Ok(
                        json!({"ok":self.case!="decline","signed_upload_url":"https://blob.invalid/write"}),
                    ),
                    "FinalizeCacheEntryUpload" => {
                        assert_eq!(args["size_bytes"], state.archive.len().to_string());
                        state.visible = true;
                        if self.case == "lost" {
                            return Err(Failure::invalid("lost receipt"));
                        }
                        Ok(json!({"ok":true}))
                    }
                    _ => panic!("unexpected method {method}"),
                }
            }
            fn get(&self, url: &str) -> Result<Box<dyn Read>> {
                assert_eq!(url, "https://blob.invalid/read");
                let mut state = self.state.lock().unwrap();
                state.calls.push("get");
                let bytes = if self.case == "corrupt" {
                    vec![0]
                } else {
                    state.archive.clone()
                };
                Ok(Box::new(io::Cursor::new(bytes)))
            }
            fn put(&self, url: &str, size: u64, data: &mut dyn Read) -> Result<()> {
                assert_eq!(url, "https://blob.invalid/write");
                let mut state = self.state.lock().unwrap();
                state.calls.push("put");
                assert!(state.archive.is_empty());
                assert_eq!(data.read_to_end(&mut state.archive)? as u64, size);
                Ok(())
            }
        }

        for (codec, method) in [
            (Compression::Gzip, "gzip"),
            (Compression::Zstd, "zstd-without-long"),
        ] {
            let sha = digest();
            let version = format!(
                "{:x}",
                Sha256::digest(format!(
                    "build/lean-cache/modules/{sha}/payload|{method}|1.0"
                ))
            );
            for case in [
                "normal",
                "delayed",
                "decline",
                "lost",
                "wrong",
                "corrupt",
                "write-only",
                "disabled",
            ] {
                let service = Service {
                    case,
                    version: version.clone(),
                    state: Mutex::default(),
                };
                let mut file = tempfile::tempfile().unwrap();
                file.write_all(PAYLOAD).unwrap();
                let save = |file: &mut fs::File, read, write| {
                    save_module(
                        &service,
                        codec,
                        KEY,
                        &sha,
                        PAYLOAD.len() as u64,
                        file,
                        read,
                        write,
                    )
                };
                let result = save(
                    &mut file,
                    !matches!(case, "disabled" | "write-only"),
                    case != "disabled",
                );
                assert_eq!(
                    result.is_ok(),
                    matches!(case, "normal" | "delayed" | "lost"),
                    "{case} {result:?}"
                );
                if case == "normal" {
                    save(&mut file, true, false).unwrap();
                }
                let state = service.state.lock().unwrap();
                if matches!(case, "delayed" | "decline") {
                    assert_eq!(state.waits, [1000, 2000, 4000, 8000, 16000]);
                } else {
                    assert!(state.waits.is_empty(), "{case}");
                }
                let count = |name: &str| state.calls.iter().filter(|&&s| s == name).count();
                assert_eq!(count("CreateCacheEntry"), usize::from(case != "disabled"));
                assert_eq!(
                    count("put"),
                    usize::from(!matches!(case, "disabled" | "decline"))
                );
                assert_eq!(count("FinalizeCacheEntryUpload"), count("put"));
                if case == "normal" {
                    assert_eq!(count("get"), 2);
                }
                if matches!(case, "wrong" | "disabled" | "write-only" | "decline") {
                    assert_eq!(count("get"), 0);
                }
                if matches!(case, "write-only" | "disabled") {
                    assert_eq!(count("GetCacheEntryDownloadURL"), 0);
                }
            }
        }
    }
    // Unlike a compiler unit, a module is looked up by the original key and
    // a content-specific version. A retry suffix must never select a hit.
    #[test]
    fn module_lookup_preserves_versions_and_only_installs_exact_payloads() {
        use super::{module, Compression};
        use crate::report_cache::transport::{Remote, Result};
        use serde_json::{json, Value};
        use std::sync::Mutex;

        struct Modules {
            address: Value,
            reply: Value,
            bytes: Vec<u8>,
            retry: std::sync::atomic::AtomicBool,
            calls: Mutex<Vec<&'static str>>,
        }
        impl Remote for Modules {
            fn page(&self, _: &str, _: u64) -> Result<Value> {
                panic!("no inventory")
            }
            fn put(&self, _: &str, _: u64, _: &mut dyn Read) -> Result<()> {
                panic!("read only")
            }
            fn rpc(&self, method: &'static str, args: Value) -> Result<Value> {
                assert_eq!(method, "GetCacheEntryDownloadURL");
                assert_eq!(args, self.address);
                self.calls.lock().unwrap().push("lookup");
                Ok(self.reply.clone())
            }
            fn get(&self, url: &str) -> Result<Box<dyn Read>> {
                assert_eq!(url, "https://blob.invalid/module");
                self.calls.lock().unwrap().push("get");
                if self.retry.swap(false, std::sync::atomic::Ordering::Relaxed) {
                    return Err(super::Failure::http(503));
                }
                Ok(Box::new(io::Cursor::new(self.bytes.clone())))
            }
            fn wait(&self, delay: u64) {
                assert!((1000..3000).contains(&delay));
                self.calls.lock().unwrap().push("wait");
            }
        }
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("claimed");
        let key = "v4.35.0-D5.tar.gz-report";
        for (codec, method, data) in [
            (Compression::Zstd, "zstd-without-long", PAYLOAD),
            (Compression::Gzip, "gzip", b"report" as &[u8]),
        ] {
            let sha = format!("{:x}", Sha256::digest(data));
            let member = format!("build/lean-cache/modules/{sha}/payload");
            let version = format!("{:x}", Sha256::digest(format!("{member}|{method}|1.0")));
            let encode = |data: &[u8]| {
                let raw = archive(&member, EntryType::Regular, data);
                match codec {
                    Compression::Zstd => frame(&raw),
                    Compression::Gzip => {
                        let mut gzip =
                            flate2::read::GzEncoder::new(&raw[..], flate2::Compression::fast());
                        let mut b = vec![];
                        gzip.read_to_end(&mut b).unwrap();
                        b
                    }
                }
            };
            let mut service = Modules {
                address: json!({"key":key,"version":version}),
                reply: json!({"ok":false}),
                bytes: encode(data),
                retry: false.into(),
                calls: Mutex::default(),
            };
            let len = data.len() as u64;
            let spool = fs::File::create(&path).unwrap();
            let read = |s: &Modules| module(s, true, codec, key, &sha, len, &spool);
            assert!(!module(&service, false, codec, key, &sha, len, &spool).unwrap());
            for bad in ["", "a,b", "key\r", "key\n", &"\u{10000}".repeat(257)] {
                assert!(!module(&service, true, codec, bad, &sha, len, &spool).unwrap());
            }
            assert!(!module(&service, true, codec, key, &sha.to_uppercase(), len, &spool).unwrap());
            assert!(!module(&service, true, codec, key, &sha, 0, &spool).unwrap());
            assert!(service.calls.get_mut().unwrap().is_empty());
            assert!(!read(&service).unwrap());
            service.reply = json!({"ok":true,"matched_key":format!("{key}-retry-0123456789abcdef"),
                "signed_download_url":"https://blob.invalid/module"});
            assert!(read(&service).is_err());
            assert_eq!(*service.calls.get_mut().unwrap(), ["lookup", "lookup"]);
            service.reply["matched_key"] = json!(key);
            let byte = service.bytes.pop().unwrap();
            assert!(read(&service).is_err());
            assert!(fs::read(&path).unwrap().is_empty());
            service.bytes.push(byte);
            let mut altered = data.to_vec();
            altered[0] ^= 1;
            let original = std::mem::replace(&mut service.bytes, encode(&altered));
            let err = read(&service).unwrap_err();
            assert!(err.corrupt);
            assert!(fs::read(&path).unwrap().is_empty());
            service.bytes = original;
            *service.retry.get_mut() = true;
            assert!(read(&service).unwrap());
            assert_eq!(fs::read(&path).unwrap(), data);
            assert_eq!(fs::read_dir(root.path()).unwrap().count(), 1);
            assert_eq!(
                *service.calls.get_mut().unwrap(),
                [
                    "lookup", "lookup", "lookup", "get", "lookup", "get", "lookup", "get", "wait",
                    "lookup", "get"
                ]
            );
        }
    }
}
