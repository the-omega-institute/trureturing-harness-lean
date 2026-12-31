#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (source && expected == present && (!expected || bound)),
))]
pub fn report_source(source: bool, expected: bool, present: bool, bound: bool) -> bool {
    source && expected == present && (!expected || bound)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!directory && !encrypted && (if outer { regular } else { !link }))
))]
fn admitted(outer: bool, regular: bool, link: bool, directory: bool, encrypted: bool) -> bool {
    !directory && !encrypted && if outer { regular } else { !link }
}

// Every referenced address has already been opened by name in a unique index.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (references == entries)))]
fn covered(references: usize, entries: usize) -> bool {
    references == entries
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn inner_material_types_differ_from_outer_members() {
    assert!(!admitted(true, false, false, false, false));
    assert!(admitted(false, false, false, false, false));
    for outer in [true, false] {
        assert!(admitted(outer, true, false, false, false));
        assert!(!admitted(outer, false, true, false, false));
        assert!(!admitted(outer, true, false, true, false));
        assert!(!admitted(outer, true, false, false, true));
    }
    assert!(covered(0, 0));
    assert!(!covered(1, 2));
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::inputs;
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::fs::{self, OpenOptions};
    use std::io::{self, Read, Seek};
    use std::os::unix::fs::{FileExt, OpenOptionsExt};
    use std::path::{Path, PathBuf};
    use zip::ZipArchive;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    const RAW: &str = "raw-lean-report.json";
    const MATERIALS: &str = "raw-lean-report.json.materials.zip";
    const ORIGIN: &str = "raw-lean-report.json.provenance.json";

    fn member<R: Read + Seek, T>(
        archive: &mut ZipArchive<R>,
        file: &fs::File,
        name: &str,
        outer: bool,
        read: impl FnOnce(&mut dyn Read) -> Result<T>,
    ) -> Result<T> {
        let mut entry = archive.by_name(name)?;
        // Python's ZipFile.open compares the local name with the central
        // directory. It does not require all other local fields to agree.
        let offset = entry.header_start();
        let mut local = [0u8; 30];
        file.read_exact_at(&mut local, offset)?;
        let len = u16::from_le_bytes([local[26], local[27]]) as usize;
        let mut local_name = vec![0; len];
        file.read_exact_at(
            &mut local_name,
            offset.checked_add(30).ok_or("invalid header offset")?,
        )?;
        if local_name != name.as_bytes() {
            return Err("inconsistent Inspector ZIP member name".into());
        }
        let kind = (entry.external_attributes() >> 16) & 0o170000;
        if !super::admitted(
            outer,
            kind == 0 || kind == 0o100000,
            kind == 0o120000,
            entry.is_dir(),
            entry.encrypted(),
        ) {
            return Err("invalid Inspector ZIP member".into());
        }
        let result = read(&mut entry)?;
        // Read through EOF so that the decoder checks the member checksum.
        if entry.read(&mut [0])? != 0 {
            return Err("incomplete Inspector ZIP read".into());
        }
        Ok(result)
    }

    fn document(reader: &mut dyn Read) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        reader.read_to_end(&mut bytes)?;
        Ok(bytes)
    }

    struct Documents {
        raw: Vec<u8>,
        origin: Vec<u8>,
        spool: fs::File,
    }

    fn documents(path: &Path) -> Result<Documents> {
        let file = fs::File::open(path)?;
        let mut outer = crate::inspector_directory::open(&file, true)?;
        let raw = member(&mut outer, &file, RAW, true, document)?;
        let origin = member(&mut outer, &file, ORIGIN, true, document)?;
        let mut spool = tempfile::tempfile()?;
        member(&mut outer, &file, MATERIALS, true, |r| {
            Ok(io::copy(r, &mut spool)?)
        })?;
        Ok(Documents { raw, origin, spool })
    }

    fn materials(spool: &fs::File, row: &Value) -> Result<()> {
        let mut materials = crate::inspector_directory::open(spool, false)?;
        let mut used = std::collections::BTreeSet::new();
        let source = row["source_path"].as_str().ok_or("missing source path")?;
        for declaration in row["declarations"]
            .as_array()
            .ok_or("missing declarations")?
        {
            let address = declaration["type_sha256"]
                .as_str()
                .and_then(|s| s.strip_prefix("sha256:"))
                .ok_or("invalid material address")?;
            member(
                &mut materials,
                spool,
                &format!("sha256/{address}"),
                false,
                |mut reader| crate::inspector_material::validate(&mut reader, source, declaration),
            )?;
            used.insert(address);
        }
        if !super::covered(used.len(), materials.len()) {
            return Err("unreferenced material".into());
        }
        Ok(())
    }

    fn read_binding(path: &Path) -> Result<Value> {
        let Documents { raw, origin, spool } = documents(path)?;
        let (row, _) = crate::inspector_origin::source_row(&raw, &origin)?;
        materials(&spool, &row)?;
        Ok(row)
    }

    fn checked_path(root: &Path, name: &str) -> io::Result<Option<PathBuf>> {
        let mut path = root.to_owned();
        for part in name.split('/') {
            if matches!(part, "" | "." | "..") {
                return Ok(None);
            }
            path.push(part);
            if fs::symlink_metadata(&path)?.is_symlink() {
                return Ok(None);
            }
        }
        Ok(Some(path))
    }

    fn matches_file(root: &Path, name: &str, expected: &str) -> Result<bool> {
        let Some(path) = checked_path(root, name)? else {
            return Ok(false);
        };
        let mut file = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(path)?;
        if !file.metadata()?.is_file() {
            return Ok(false);
        }
        let mut hash = Sha256::new();
        io::copy(&mut file, &mut hash)?;
        Ok(format!("sha256:{:x}", hash.finalize()) == expected)
    }

    fn claim_matches(
        root: &Path,
        name: &str,
        path: &str,
        utility: &Value,
        row: &Value,
    ) -> Result<bool> {
        if utility["resultModule"] != name
            || utility["modulePath"] != path
            || crate::inspector_rows::utility_matches(utility, row) != Ok(true)
        {
            return Ok(false);
        }
        matches_file(
            root,
            row["claim_source_path"].as_str().unwrap(),
            row["claim_source_sha256"].as_str().unwrap(),
        )
    }

    pub fn verify(request: Value) -> Result<bool> {
        let (root, archive, name, path, utility): (PathBuf, PathBuf, String, String, Value) =
            serde_json::from_value(request)?;
        if !root.is_absolute() || !archive.is_absolute() || !inputs::report_name(&name) {
            return Ok(false);
        }
        let row = read_binding(&archive)?;
        Ok(mismatch(&root, &name, &path, &utility, &row)?.is_none())
    }

    fn mismatch(
        root: &Path,
        name: &str,
        path: &str,
        utility: &Value,
        row: &Value,
    ) -> Result<Option<&'static str>> {
        let evidence = &row["utility_refutation"];
        let source_ok = row["module"] == name
            && row["source_path"] == path
            && matches_file(
                root,
                path,
                row["source_sha256"]
                    .as_str()
                    .ok_or("missing source digest")?,
            )?;
        let expected = !utility.is_null();
        let present = !evidence.is_null();
        let bound =
            source_ok && expected && present && claim_matches(root, name, path, utility, evidence)?;
        Ok(
            if super::report_source(source_ok, expected, present, bound) {
                None
            } else if !source_ok {
                Some("report differs from the current module or source")
            } else if !expected {
                Some("unexpected report utility evidence")
            } else {
                Some("report utility differs from its current obligation")
            },
        )
    }

    // The final worker checks materials and the checkout before provenance.
    pub(crate) fn verify_final(
        root: &Path,
        archive: &Path,
        name: &str,
        path: &str,
        utility: &Value,
    ) -> Result<()> {
        // Match the final worker's error order. Check the source before
        // opening the ZIP and check it again when reading its digest.
        if !matches!(checked_path(root, path), Ok(Some(p)) if p.is_file()) {
            return Err(format!("unsafe report source: {path}").into());
        }
        let Documents { raw, origin, spool } = documents(archive)?;
        let (row, _) = crate::inspector_rows::validated_row(&raw)?;
        materials(&spool, &row)?;
        if let Some(reason) = mismatch(root, name, path, utility, &row)? {
            return Err(reason.into());
        }
        crate::inspector_origin::validate_origin(&raw, &origin, &row)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::io::{Cursor, Write};
        use zip::{write::SimpleFileOptions, ZipWriter};

        fn archive(extra: Option<&str>, count: u16, material_count: u16) -> Result<Vec<u8>> {
            let raw = format!(
                "{{\"modules\": [{{\"declarations\": [], \"imports\": [], \"module\": \"A\", \"source_path\": \"A.lean\", \"source_sha256\": \"sha256:{}\"}}], \"schema\": \"stratalint-raw-lean-report-v4\"}}\n",
                "a".repeat(64)
            );
            let origin = serde_json::json!({
                "module":"A", "report_sha256":format!("{:x}", Sha256::digest(&raw)),
                "producer_sources_sha256":"a".repeat(64), "inspector_executable_sha256":"b".repeat(64),
                "input_projection":{"schema":"stratalint-judge-input-projection-v1", "module":"A", "inputs":[]}
            });
            let mut materials = ZipWriter::new(Cursor::new(Vec::new()))
                .finish()?
                .into_inner();
            set_count(&mut materials, material_count);
            let mut writer = ZipWriter::new(Cursor::new(Vec::new()));
            let options =
                SimpleFileOptions::default().compression_method(zip::CompressionMethod::Stored);
            writer.start_file(RAW, options)?;
            writer.write_all(raw.as_bytes())?;
            writer.start_file(MATERIALS, options)?;
            writer.write_all(&materials)?;
            writer.start_file(ORIGIN, options)?;
            writer.write_all(&serde_json::to_vec(&origin)?)?;
            if let Some(extra) = extra {
                writer.start_file(extra, options)?;
            }
            let mut bytes = writer.finish()?.into_inner();
            set_count(&mut bytes, count);
            Ok(bytes)
        }

        fn set_count(bytes: &mut [u8], count: u16) {
            let end = bytes.len() - 22;
            assert_eq!(&bytes[end..end + 4], b"PK\x05\x06");
            bytes[end + 8..end + 12].copy_from_slice(&count.to_le_bytes().repeat(2));
        }

        fn check(bytes: &[u8]) -> Result<bool> {
            let mut file = tempfile::NamedTempFile::new()?;
            file.write_all(bytes)?;
            let accepted = read_binding(file.path()).is_ok();
            assert_eq!(fs::read(file.path())?, bytes);
            Ok(accepted)
        }

        #[test]
        fn source_counts_central_entries_in_both_archives() -> Result<()> {
            for (outer, inner) in [(3, 0), (2, 0), (4, 0), (0, 0), (3, 1)] {
                assert!(check(&archive(None, outer, inner)?)?, "{outer}/{inner}");
            }
            Ok(())
        }

        #[test]
        fn source_short_comment_does_not_hide_a_complete_directory() -> Result<()> {
            let mut bytes = archive(None, 3, 0)?;
            bytes.truncate(bytes.len() - 2);
            bytes.extend_from_slice(&12u16.to_le_bytes());
            assert!(check(&bytes)?);
            bytes.extend_from_slice(b"short");
            assert!(check(&bytes)?);
            bytes.extend_from_slice(b"PK\x05\x06");
            assert!(!check(&bytes)?);
            Ok(())
        }

        #[test]
        fn source_checks_the_zip64_directory_instead_of_both_counts() -> Result<()> {
            let mut bytes = archive(None, 2, 0)?;
            let footer = bytes.split_off(bytes.len() - 22);
            let end = bytes.len() as u64;
            let size = u32::from_le_bytes(footer[12..16].try_into()?);
            let offset = u32::from_le_bytes(footer[16..20].try_into()?);
            bytes.extend_from_slice(b"PK\x06\x06");
            bytes.extend_from_slice(&44u64.to_le_bytes());
            bytes.extend_from_slice(&[45, 0, 45, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
            for field in [4, 4, u64::from(size), u64::from(offset)] {
                bytes.extend_from_slice(&field.to_le_bytes());
            }
            bytes.extend_from_slice(b"PK\x06\x07");
            bytes.extend_from_slice(&0u32.to_le_bytes());
            bytes.extend_from_slice(&end.to_le_bytes());
            bytes.extend_from_slice(&1u32.to_le_bytes());
            bytes.extend_from_slice(&footer);
            assert!(check(&bytes)?);
            bytes[end as usize + 4] = 43;
            assert!(!check(&bytes)?);
            Ok(())
        }

        #[test]
        fn source_rejects_extra_or_duplicate_beyond_footer_count() -> Result<()> {
            assert!(!check(&archive(Some("extra"), 3, 0)?)?);
            let mut duplicate = archive(Some("bad-lean-report.json"), 3, 0)?;
            for i in 0..=duplicate.len() - RAW.len() {
                if &duplicate[i..i + RAW.len()] == b"bad-lean-report.json" {
                    duplicate[i..i + RAW.len()].copy_from_slice(RAW.as_bytes());
                }
            }
            assert!(!check(&duplicate)?);
            Ok(())
        }
    }
}
