//! Deterministic compiler layers for the Python tarfile PAX reader.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(extended => ensures
    extended == (!ascii || length > 100)
))]
fn pax_path(ascii: bool, length: usize) -> bool {
    !ascii || length > 100
}

#[cfg_attr(verus_keep_ghost, verus_spec(extended => ensures
    extended == (size >= 8589934592)
))]
fn pax_size(size: u64) -> bool {
    size >= 8_589_934_592
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{pax_path, pax_size};
    use flate2::{Compression, GzBuilder};
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;
    use std::ffi::CString;
    use std::fs::File;
    use std::io::{self, BufWriter, Read, Write};
    use std::os::fd::{AsRawFd, FromRawFd, RawFd};
    use std::path::Path;
    use std::sync::atomic::{AtomicBool, Ordering};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const MANIFEST: &str = "compile-layer.json";

    fn check(interrupted: &AtomicBool) -> Result<()> {
        if interrupted.load(Ordering::Relaxed) {
            return Err("stage archive was interrupted".into());
        }
        Ok(())
    }

    // Traversal needs search permission, not permission to list directory entries.
    #[cfg(target_os = "macos")]
    const TRAVERSE: i32 = libc::O_SEARCH;
    #[cfg(target_os = "linux")]
    const TRAVERSE: i32 = libc::O_PATH;
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    const TRAVERSE: i32 = libc::O_RDONLY;

    fn open_at(parent: RawFd, path: &Path, directory: bool) -> Result<File> {
        let name = CString::new(path.as_os_str().as_encoded_bytes())?;
        let access = if directory {
            // O_DIRECTORY also excludes O_PATH handles to symlinks on Linux.
            TRAVERSE | libc::O_DIRECTORY
        } else {
            libc::O_RDONLY | libc::O_NONBLOCK
        };
        let flags = access | libc::O_CLOEXEC | libc::O_NOFOLLOW;
        // SAFETY: parent is AT_FDCWD or a live directory fd. No creation flags.
        let fd = unsafe { libc::openat(parent, name.as_ptr(), flags) };
        if fd < 0 {
            return Err(io::Error::last_os_error().into());
        }
        // SAFETY: openat returned a new descriptor owned solely by this File.
        Ok(unsafe { File::from_raw_fd(fd) })
    }

    fn member(build: &File, name: &str) -> Result<File> {
        if name.split('/').any(|part| matches!(part, "" | "." | "..")) {
            return Err(format!("invalid compiler artifact path: {name}").into());
        }
        let mut dir = build.try_clone()?;
        let mut parts = name.split('/').peekable();
        while let Some(part) = parts.next() {
            dir = open_at(dir.as_raw_fd(), Path::new(part), parts.peek().is_some())?;
        }
        if !dir.metadata()?.is_file() {
            return Err(format!("unsupported Lake artifact: {name}").into());
        }
        Ok(dir)
    }

    // TarInfo uses an ASCII fallback even when the PAX path is present.
    fn header(name: &str, size: u64, kind: u8) -> tar::Header {
        let mut h = tar::Header::new_ustar();
        h.set_mode(if kind == b'x' { 0 } else { 0o644 });
        h.set_uid(0);
        h.set_gid(0);
        h.set_mtime(0);
        h.set_size(size);
        let bytes = h.as_mut_bytes();
        for (byte, ch) in bytes[..100].iter_mut().zip(name.chars()) {
            *byte = if ch.is_ascii() { ch as u8 } else { b'?' };
        }
        bytes[156] = kind;
        bytes[148..156].fill(b' ');
        let sum: u32 = bytes.iter().map(|&byte| u32::from(byte)).sum();
        bytes[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
        h
    }

    fn pax_record(key: &str, value: &str) -> String {
        let body = format!(" {key}={value}\n");
        let mut len = body.len() + 1;
        loop {
            let line = format!("{len}{body}");
            if line.len() == len {
                return line;
            }
            len = line.len();
        }
    }

    fn pad(out: &mut impl Write, size: u64) -> Result<u64> {
        let n = (512 - size % 512) % 512;
        out.write_all(&[0; 512][..n as usize])?;
        Ok(n)
    }

    fn start(out: &mut impl Write, name: &str, size: u64) -> Result<u64> {
        let mut extension = String::new();
        if pax_path(name.is_ascii(), name.len()) {
            extension.push_str(&pax_record("path", name));
        }
        let mut stored = size;
        if pax_size(size) {
            extension.push_str(&pax_record("size", &size.to_string()));
            stored = 0;
        }
        let mut bytes = 512;
        if !extension.is_empty() {
            let len = extension.len() as u64;
            out.write_all(header("././@PaxHeader", len, b'x').as_bytes())?;
            out.write_all(extension.as_bytes())?;
            bytes += 512 + len + pad(out, len)?;
        }
        out.write_all(header(name, stored, b'0').as_bytes())?;
        Ok(bytes)
    }

    fn write_member(
        out: &mut impl Write,
        name: &str,
        mut file: File,
        interrupted: &AtomicBool,
        buffer: &mut [u8],
    ) -> Result<(u64, String)> {
        // TarInfo and MemberInput consume exactly the length observed at open.
        let size = file.metadata()?.len();
        let headers = start(out, name, size)?;
        let mut digest = Sha256::new();
        let mut left = size;
        while left > 0 {
            check(interrupted)?;
            let n = left.min(buffer.len() as u64) as usize;
            file.read_exact(&mut buffer[..n])?;
            out.write_all(&buffer[..n])?;
            digest.update(&buffer[..n]);
            left -= n as u64;
        }
        check(interrupted)?;
        let bytes = headers + size + pad(out, size)?;
        Ok((bytes, format!("{:x}", digest.finalize())))
    }

    // Compact, sorted JSON with Python's default ASCII escaping, including DEL.
    fn manifest(identity: &Value, hashes: BTreeMap<&str, String>) -> Result<String> {
        use std::fmt::Write as _;
        let mut data = json!({"identity": identity, "files": hashes});
        data.sort_all_objects();
        let text = serde_json::to_string(&data)?;
        let mut encoded = String::with_capacity(text.len());
        for ch in text.chars() {
            if ch < '\u{7f}' {
                encoded.push(ch);
            } else {
                for unit in ch.encode_utf16(&mut [0; 2]) {
                    write!(encoded, "\\u{unit:04x}")?;
                }
            }
        }
        Ok(encoded)
    }

    fn encode_at(root: &Path, file: File, plan: &Value, interrupted: &AtomicBool) -> Result<()> {
        check(interrupted)?;
        let identity = plan
            .get("identity")
            .filter(|v| v.is_object())
            .ok_or("missing layer identity")?;
        let paths = plan["paths"].as_array().ok_or("missing layer paths")?;
        let mut gzip = GzBuilder::new()
            .mtime(0)
            .operating_system(255)
            .write(BufWriter::new(file), Compression::fast());
        let mut hashes = BTreeMap::new();
        let mut bytes = 0u64;
        if !paths.is_empty() {
            let root = open_at(libc::AT_FDCWD, root, true)?;
            let lake = open_at(root.as_raw_fd(), Path::new(".lake"), true)?;
            let build = open_at(lake.as_raw_fd(), Path::new("build"), true)?;
            let mut buffer = vec![0; 64 * 1024];
            for path in paths {
                check(interrupted)?;
                let name = path.as_str().ok_or("expected a compiler artifact path")?;
                let input = member(&build, name)?;
                let (size, digest) =
                    write_member(&mut gzip, name, input, interrupted, &mut buffer)?;
                hashes.insert(name, digest);
                bytes = (bytes + size) % 10240;
            }
        }
        check(interrupted)?;
        let json = manifest(identity, hashes)?;
        let size = json.len() as u64;
        bytes += start(&mut gzip, MANIFEST, size)?;
        for chunk in json.as_bytes().chunks(65536) {
            check(interrupted)?;
            gzip.write_all(chunk)?;
        }
        bytes += size + pad(&mut gzip, size)?;
        // Two end blocks, followed by zero padding to a 20-block tar record.
        let padding = 1024 + (10240 - (bytes + 1024) % 10240) % 10240;
        gzip.write_all(&[0; 11264][..padding as usize])?;
        check(interrupted)?;
        gzip.finish()?.flush()?;
        check(interrupted)
    }

    pub(crate) fn encode(file: File, plan: &Value, interrupted: &AtomicBool) -> Result<()> {
        encode_at(Path::new("."), file, plan, interrupted)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use flate2::read::GzDecoder;
        use std::fs;
        use std::os::unix::fs::{symlink, PermissionsExt};

        fn plan(paths: &[&str]) -> Value {
            json!({"identity": {"stage": "common", "schema": 1}, "paths": paths})
        }

        fn archive(root: &Path, paths: &[&str]) -> Result<Vec<u8>> {
            let temp = tempfile::NamedTempFile::new()?;
            encode_at(root, temp.reopen()?, &plan(paths), &AtomicBool::new(false))?;
            Ok(fs::read(temp.path())?)
        }

        // Digests of build-compile-layer.py encode with gzip level 1 and mtime 0.
        fn check_bytes(data: &[u8], tar_sha: &str, gzip_sha: &str) -> Result<()> {
            let mut raw = Vec::new();
            GzDecoder::new(data).read_to_end(&mut raw)?;
            assert_eq!(raw.len(), 10240);
            assert_eq!(format!("{:x}", Sha256::digest(raw)), tar_sha);
            assert_eq!(format!("{:x}", Sha256::digest(data)), gzip_sha);
            Ok(())
        }

        #[test]
        fn empty_layer_without_lake() -> Result<()> {
            let root = tempfile::tempdir()?;
            check_bytes(
                &archive(root.path(), &[])?,
                "e09165acf5ee882ad7fed6a16a8e8d210310a8b78914732a44cee1c83bca3010",
                "4bb303f6f927442cf22e0ac22f786dfdab2b162e6879718021a1af265652b499",
            )
        }

        #[test]
        fn preserves_order_pax_and_ascii_manifest() -> Result<()> {
            let root = tempfile::tempdir()?;
            let build = root.path().join(".lake/build");
            fs::create_dir_all(build.join("lib/lean"))?;
            fs::create_dir(build.join("ir"))?;
            let first = "lib/lean/Z.olean";
            let unicode = "lib/lean/\u{3a9}\u{1f600}.olean";
            let long = format!("ir/{}.c", "x".repeat(96));
            fs::write(build.join(first), b"")?;
            fs::set_permissions(build.join(first), fs::Permissions::from_mode(0o600))?;
            fs::write(build.join(unicode), b"layer\n")?;
            fs::write(build.join(&long), [b'x'; 513])?;
            check_bytes(
                &archive(root.path(), &[first, unicode, &long])?,
                "313efcea7238bcd7b161f969d95445969e65db3b21a58b646aaa3a48d1de08d4",
                "a0d35c3d3cf88e06776cf5b86775a036870fe4509d5d9acf2a2efc2cfdf0c62d",
            )
        }

        #[test]
        fn pax_field_limits() -> Result<()> {
            let mut raw = Vec::new();
            assert_eq!(start(&mut raw, &"a".repeat(100), (1 << 33) - 1)?, 512);
            assert_eq!(&raw[124..136], b"77777777777\0");
            raw.clear();
            assert_eq!(start(&mut raw, "A", 1 << 33)?, 1536);
            assert_eq!(&raw[512..531], b"19 size=8589934592\n");
            assert_eq!(&raw[1024 + 124..1024 + 136], b"00000000000\0");
            Ok(())
        }

        #[test]
        fn search_only_directories_preserve_bytes_and_reject_links() -> Result<()> {
            let root = tempfile::tempdir()?;
            let build = root.path().join(".lake/build");
            fs::create_dir_all(build.join("lib/lean"))?;
            fs::write(build.join("lib/lean/A.olean"), b"data")?;
            symlink("lean", build.join("lib/alias"))?;
            symlink("A.olean", build.join("lib/lean/link"))?;
            let paths = ["lib/lean/A.olean"];
            let expected = archive(root.path(), &paths)?;
            let leaf_dir = build.join("lib/lean");
            let dirs: Vec<_> = leaf_dir
                .ancestors()
                .take_while(|p| p.starts_with(root.path()))
                .collect();
            for dir in &dirs {
                fs::set_permissions(dir, fs::Permissions::from_mode(0o111))?;
            }
            let result = archive(root.path(), &paths);
            let intermediate = archive(root.path(), &["lib/alias/A.olean"]);
            let leaf = archive(root.path(), &["lib/lean/link"]);
            for dir in dirs.into_iter().rev() {
                fs::set_permissions(dir, fs::Permissions::from_mode(0o700))?;
            }
            assert_eq!(result?, expected);
            assert!(intermediate.is_err());
            assert!(leaf.is_err());
            Ok(())
        }

        #[test]
        fn rejects_aliases_links_and_non_regular_members() -> Result<()> {
            let root = tempfile::tempdir()?;
            let build = root.path().join(".lake/build");
            fs::create_dir_all(build.join("lib"))?;
            fs::write(build.join("lib/A"), b"data")?;
            symlink("lib", build.join("linked"))?;
            symlink("lib/A", build.join("link"))?;
            let fifo = CString::new(build.join("pipe").as_os_str().as_encoded_bytes())?;
            // SAFETY: fifo is a live NUL-terminated path in the private fixture.
            assert_eq!(unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) }, 0);
            for name in [
                "",
                ".",
                "lib",
                "lib/../lib/A",
                "./lib/A",
                "lib//A",
                "lib/A/",
                "lib/A\0",
                "linked/A",
                "link",
                "pipe",
                build.join("lib/A").to_str().unwrap(),
            ] {
                assert!(archive(root.path(), &[name]).is_err(), "{name:?}");
            }
            fs::rename(&build, root.path().join("elsewhere"))?;
            symlink("../elsewhere", &build)?;
            assert!(archive(root.path(), &["lib/A"]).is_err());
            Ok(())
        }

        #[test]
        fn reads_original_length_and_fails_on_short_input() -> Result<()> {
            struct Resize(File, u64);
            impl Write for Resize {
                fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                    self.0.set_len(self.1)?;
                    Ok(bytes.len())
                }
                fn flush(&mut self) -> io::Result<()> {
                    Ok(())
                }
            }
            let signal = AtomicBool::new(false);
            let mut source = tempfile::NamedTempFile::new()?;
            source.write_all(b"abcd")?;
            let mut out = Resize(source.reopen()?, 8);
            let (_, digest) = write_member(&mut out, "A", source.reopen()?, &signal, &mut [0; 2])?;
            assert_eq!(digest, format!("{:x}", Sha256::digest(b"abcd")));
            out.1 = 1;
            assert!(write_member(&mut out, "A", source.reopen()?, &signal, &mut [0; 2]).is_err());
            Ok(())
        }

        #[test]
        fn preserves_repeated_members_and_unix_names() -> Result<()> {
            let root = tempfile::tempdir()?;
            let build = root.path().join(".lake/build");
            fs::create_dir_all(&build)?;
            let path = "lib\\A";
            fs::write(build.join(path), b"data")?;
            let bytes = archive(root.path(), &[path, path])?;
            let mut tar = tar::Archive::new(GzDecoder::new(&bytes[..]));
            let names = tar
                .entries()?
                .map(|e| Ok(e?.path_bytes().into_owned()))
                .collect::<io::Result<Vec<_>>>()?;
            assert_eq!(
                names,
                [path.as_bytes(), path.as_bytes(), MANIFEST.as_bytes()]
            );
            Ok(())
        }

        #[test]
        fn propagates_output_failure_and_cancellation() -> Result<()> {
            let temp = tempfile::NamedTempFile::new()?;
            let signal = AtomicBool::new(false);
            assert!(encode(File::open(temp.path())?, &plan(&[]), &signal).is_err());
            signal.store(true, Ordering::Relaxed);
            assert!(encode(temp.reopen()?, &plan(&[]), &signal).is_err());
            assert_eq!(temp.as_file().metadata()?.len(), 0);
            Ok(())
        }

        #[test]
        fn interruption_stops_the_next_chunk() -> Result<()> {
            struct Cancel<'a>(&'a AtomicBool, usize);
            impl Write for Cancel<'_> {
                fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                    self.1 += bytes.len();
                    if self.1 > 512 {
                        self.0.store(true, Ordering::Relaxed);
                    }
                    Ok(bytes.len())
                }
                fn flush(&mut self) -> io::Result<()> {
                    Ok(())
                }
            }
            let signal = AtomicBool::new(false);
            let mut out = Cancel(&signal, 0);
            let mut source = tempfile::NamedTempFile::new()?;
            source.write_all(b"abcd")?;
            let err =
                write_member(&mut out, "A", source.reopen()?, &signal, &mut [0; 2]).unwrap_err();
            assert_eq!(err.to_string(), "stage archive was interrupted");
            assert_eq!(out.1, 514);
            Ok(())
        }
    }
}
