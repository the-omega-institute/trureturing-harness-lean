//! Deterministic PAX tar and gzip wire format of the worker package.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(mode => ensures
    mode == if permissions & 0o111u32 != 0 { 0o755u32 } else { 0o644u32 },
))]
fn normalized_mode(permissions: u32) -> u32 {
    if permissions & 0o111 != 0 {
        0o755
    } else {
        0o644
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(pax => ensures
    pax == (!ascii || length > 100),
))]
fn extended_path(ascii: bool, length: usize) -> bool {
    !ascii || length > 100
}

#[cfg_attr(verus_keep_ghost, verus_spec(admit => ensures
    admit == (regular && !(links > 1 && already_archived)),
))]
fn regular_member(regular: bool, links: u64, already_archived: bool) -> bool {
    regular && (links <= 1 || !already_archived)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::package;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{extended_path, normalized_mode, regular_member};
    use std::collections::BTreeSet;
    use std::fs::{self, File};
    use std::io::{self, BufWriter, Read, Write};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::MetadataExt;
    use std::path::{Path, PathBuf};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const BLOCK: usize = 512;
    const RECORD: usize = 20 * BLOCK;
    const ZEROS: [u8; RECORD] = [0; RECORD];

    use crate::gzip;

    fn header(
        out: &mut impl Write,
        name: &[u8],
        mode: u32,
        size: u64,
        kind: tar::EntryType,
    ) -> io::Result<()> {
        let mut header = tar::Header::new_ustar();
        header.set_mode(mode);
        header.set_uid(0);
        header.set_gid(0);
        header.set_mtime(0);
        header.set_size(size);
        header.set_entry_type(kind);
        let bytes = header.as_mut_bytes();
        let len = name.len().min(100);
        bytes[..len].copy_from_slice(&name[..len]);
        // tarfile's checksum ends with NUL and a space, unlike tar-rs.
        bytes[148..156].fill(b' ');
        let sum: u32 = bytes.iter().map(|b| u32::from(*b)).sum();
        bytes[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
        out.write_all(bytes)
    }

    fn attribute(pax: &mut Vec<u8>, key: &str, value: &[u8]) {
        // The decimal length includes its own digits, the space, '=' and LF.
        let fixed = key.len() + value.len() + 3;
        let mut len = fixed + 1;
        loop {
            let next = fixed + len.ilog10() as usize + 1;
            if len == next {
                break;
            }
            len = next;
        }
        pax.extend_from_slice(format!("{len} {key}=").as_bytes());
        pax.extend_from_slice(value);
        pax.push(b'\n');
    }

    fn padding(size: u64, boundary: usize) -> &'static [u8] {
        let remainder = (size % boundary as u64) as usize;
        &ZEROS[..(boundary - remainder) % boundary]
    }

    fn file_header(out: &mut impl Write, path: &[u8], mode: u32, size: u64) -> io::Result<()> {
        let mut pax = Vec::new();
        let mut name = Vec::with_capacity(100);
        if extended_path(path.is_ascii(), path.len()) {
            if std::str::from_utf8(path).is_err() {
                attribute(&mut pax, "hdrcharset", b"BINARY");
            }
            attribute(&mut pax, "path", path);
            // tarfile encodes the fallback name as ASCII with replacement.
            for chunk in path.utf8_chunks() {
                name.extend(
                    chunk
                        .valid()
                        .chars()
                        .map(|c| if c.is_ascii() { c as u8 } else { b'?' }),
                );
                name.extend(std::iter::repeat_n(b'?', chunk.invalid().len()));
            }
        }
        let stored = if size >= 1 << 33 {
            attribute(&mut pax, "size", size.to_string().as_bytes());
            0
        } else {
            size
        };
        if !pax.is_empty() {
            header(
                out,
                b"././@PaxHeader",
                0,
                pax.len() as u64,
                tar::EntryType::XHeader,
            )?;
            out.write_all(&pax)?;
            out.write_all(padding(pax.len() as u64, BLOCK))?;
        }
        header(
            out,
            if name.is_empty() { path } else { &name },
            mode,
            stored,
            tar::EntryType::Regular,
        )
    }

    fn inventory(payload: &Path) -> io::Result<Vec<PathBuf>> {
        let mut dirs = vec![payload.to_owned()];
        let mut paths = Vec::new();
        while let Some(dir) = dirs.pop() {
            for entry in fs::read_dir(dir)? {
                let entry = entry?;
                let path = entry.path();
                if entry.file_type()?.is_dir() {
                    dirs.push(path);
                } else {
                    paths.push(path);
                }
            }
        }
        // Both Path and pathlib.Path compare components, not the joined bytes.
        paths.sort_unstable();
        Ok(paths)
    }

    fn write_tar(
        payload: &Path,
        paths: Vec<PathBuf>,
        out: &mut gzip::Encoder<impl Write>,
    ) -> Result<()> {
        let mut inodes = BTreeSet::new();
        let mut buffer = [0u8; 16 * 1024];
        for path in paths {
            let meta = path.symlink_metadata()?;
            // TarFile.gettarinfo classifies the second name of a hard link
            // as a link even though lstat reports a regular file.
            let seen = !inodes.insert((meta.dev(), meta.ino()));
            if !regular_member(meta.is_file(), meta.nlink(), seen) {
                return Err(format!("expected a regular package file: {}", path.display()).into());
            }
            let name = path.strip_prefix(payload)?.as_os_str().as_bytes();
            let mut file = File::open(&path)?;
            file_header(out, name, normalized_mode(meta.mode()), meta.len())?;
            let mut remaining = meta.len();
            while remaining > 0 {
                let n = remaining.min(buffer.len() as u64) as usize;
                file.read_exact(&mut buffer[..n]).map_err(|e| {
                    if e.kind() == io::ErrorKind::UnexpectedEof {
                        io::Error::new(e.kind(), "unexpected end of data")
                    } else {
                        e
                    }
                })?;
                out.write_all(&buffer[..n])?;
                remaining -= n as u64;
            }
            out.write_all(padding(meta.len(), BLOCK))?;
        }
        out.write_all(&ZEROS[..2 * BLOCK])?;
        out.write_all(padding(out.position, RECORD))?;
        Ok(())
    }

    pub(crate) fn package(payload: &Path, output: &Path) -> Result<()> {
        // A failed scan must not truncate the output or silently omit a subtree.
        let paths = inventory(payload)?;
        let mut out = gzip::Encoder::new(BufWriter::new(File::create(output)?), 9)?;
        // GzipFile closes on exceptions, while TarFile writes its terminal
        // blocks only when the traversal succeeded.
        let result = write_tar(payload, paths, &mut out);
        out.finish()?;
        result
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use flate2::read::GzDecoder;
        use sha2::Digest;
        use std::os::unix::fs::{symlink, PermissionsExt};

        fn decode(path: &Path) -> Result<Vec<u8>> {
            let bytes = fs::read(path)?;
            assert_eq!(&bytes[..10], &[31, 139, 8, 0, 0, 0, 0, 0, 2, 255]);
            let mut tar = Vec::new();
            GzDecoder::new(bytes.as_slice()).read_to_end(&mut tar)?;
            Ok(tar)
        }

        #[test]
        fn component_order_permissions_and_record_padding() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let root = temp.path().join("payload");
            fs::create_dir_all(root.join("d"))?;
            fs::create_dir(root.join("empty"))?;
            let prog = root.join("d/prog");
            fs::write(&prog, b"x")?;
            fs::set_permissions(&prog, fs::Permissions::from_mode(0o601))?;
            fs::write(root.join("d.txt"), [1; 513])?;
            let out = temp.path().join("package.tar.gz");
            package(&root, &out)?;
            let raw = decode(&out)?;
            assert_eq!(raw.len(), RECORD);
            assert!(raw[5 * BLOCK..].iter().all(|&b| b == 0));
            let mut archive = tar::Archive::new(raw.as_slice());
            let mut items = archive.entries()?;
            for (name, mode, size) in [("d/prog", 0o755, 1), ("d.txt", 0o644, 513)] {
                let item = items.next().unwrap()?;
                assert_eq!(item.path()?.as_ref(), Path::new(name));
                let header = item.header();
                assert_eq!(header.mode()?, mode);
                assert_eq!(header.size()?, size);
                assert_eq!((header.uid()?, header.gid()?, header.mtime()?), (0, 0, 0));
                assert_eq!(&header.as_bytes()[154..156], b"\0 ");
            }
            assert!(items.next().is_none());
            Ok(())
        }

        #[test]
        fn pax_length_counts_its_digits_and_utf8_bytes() -> Result<()> {
            let mut block = Vec::new();
            file_header(&mut block, &[b'x'; 100], 0o644, 0)?;
            assert_eq!(block.len(), BLOCK);
            assert_eq!(&block[..100], &[b'x'; 100]);
            block.clear();
            file_header(&mut block, &[b'x'; 101], 0o644, 1 << 33)?;
            assert_eq!(block.len(), 3 * BLOCK);
            assert_eq!(&block[..14], b"././@PaxHeader");
            let pax = format!("111 path={}\n19 size=8589934592\n", "x".repeat(101));
            assert!(block[BLOCK..].starts_with(pax.as_bytes()));
            assert_eq!(&block[2 * BLOCK + 124..2 * BLOCK + 136], b"00000000000\0");
            block.clear();
            let unicode = "unicode-\u{10000}\u{4e2d}";
            file_header(&mut block, unicode.as_bytes(), 0o644, 1)?;
            assert!(block[BLOCK..].starts_with(format!("24 path={unicode}\n").as_bytes()));
            assert!(block[2 * BLOCK..].starts_with(b"unicode-??\0"));
            block.clear();
            file_header(&mut block, b"hi\xff", 0o644, 1)?;
            assert!(block[BLOCK..].starts_with(b"21 hdrcharset=BINARY\n12 path=hi\xff\n"));
            Ok(())
        }

        #[test]
        fn links_stop_after_the_first_regular_member_without_tar_end_blocks() -> Result<()> {
            for hard in [false, true] {
                let temp = tempfile::tempdir()?;
                let root = temp.path().join("payload");
                fs::create_dir(&root)?;
                fs::write(root.join("a"), b"x")?;
                let link = root.join("b");
                if hard {
                    fs::hard_link(root.join("a"), &link)?;
                } else {
                    symlink("a", &link)?;
                }
                let out = temp.path().join("out");
                let error = package(&root, &out).unwrap_err();
                assert_eq!(
                    error.to_string(),
                    format!("expected a regular package file: {}", link.display())
                );
                let raw = decode(&out)?;
                assert_eq!(raw.len(), BLOCK * 2);
                assert_eq!(raw[BLOCK], b'x');
            }
            Ok(())
        }

        #[test]
        fn failed_payload_scan_does_not_replace_an_archive() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let root = temp.path().join("payload");
            let out = temp.path().join("archive");
            fs::write(&out, b"prior")?;
            for kind in [io::ErrorKind::NotFound, io::ErrorKind::NotADirectory] {
                let error = package(&root, &out).unwrap_err();
                assert_eq!(error.downcast_ref::<io::Error>().unwrap().kind(), kind);
                assert_eq!(fs::read(&out)?, b"prior");
                fs::write(&root, b"file")?;
            }
            Ok(())
        }

        #[test]
        fn failed_nested_scan_cannot_leave_a_launcher_only_archive() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let root = temp.path().join("payload");
            let nested = root.join("inputs");
            let out = temp.path().join("archive");
            fs::create_dir_all(&nested)?;
            fs::write(root.join("launcher"), b"program")?;
            fs::write(nested.join("data"), b"required")?;
            package(&root, &out)?;
            let expected = fs::read(&out)?;
            fs::remove_file(&out)?;
            fs::set_permissions(&nested, fs::Permissions::from_mode(0))?;
            // Privileged builds may still be able to list mode 000 directories.
            let denied = fs::read_dir(&nested).is_err();
            let result = package(&root, &out);
            fs::set_permissions(&nested, fs::Permissions::from_mode(0o700))?;
            if denied {
                let error = result.unwrap_err();
                assert_eq!(
                    error.downcast_ref::<io::Error>().unwrap().kind(),
                    io::ErrorKind::PermissionDenied
                );
                assert!(!out.exists());
            } else {
                result?;
                assert_eq!(fs::read(&out)?, expected);
            }
            package(&root, &out)?;
            assert_eq!(fs::read(&out)?, expected);
            Ok(())
        }

        #[test]
        fn empty_directory_preserves_the_empty_archive_digest() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let root = temp.path().join("payload");
            fs::create_dir(&root)?;
            let out = temp.path().join("archive");
            package(&root, &out)?;
            assert_eq!(decode(&out)?, ZEROS);
            let digest = sha2::Sha256::digest(fs::read(&out)?);
            assert_eq!(
                format!("{digest:x}"),
                "272adeccafe73e7009d51f2ec2be9871db5e0eb14239f483ea429be26c3c6402"
            );
            Ok(())
        }
    }
}
