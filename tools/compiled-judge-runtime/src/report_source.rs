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

    fn read_binding(path: &Path) -> Result<Value> {
        let file = fs::File::open(path)?;
        let mut outer = ZipArchive::new(&file)?;
        if outer.has_duplicate_names() || outer.len() != 3 {
            return Err("invalid native artifact members".into());
        }
        let raw = member(&mut outer, &file, RAW, true, document)?;
        let origin = member(&mut outer, &file, ORIGIN, true, document)?;
        let mut spool = tempfile::tempfile()?;
        member(&mut outer, &file, MATERIALS, true, |r| {
            Ok(io::copy(r, &mut spool)?)
        })?;
        spool.rewind()?;
        let (row, _) = crate::inspector_rows::validated_row(&raw)?;
        crate::inspector_rows::validate_origin(&raw, &origin, &row)?;
        let mut materials = ZipArchive::new(&spool)?;
        let mut used = std::collections::BTreeSet::new();
        if materials.has_duplicate_names() {
            return Err("duplicate material".into());
        }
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
                &spool,
                &format!("sha256/{address}"),
                false,
                |mut reader| crate::inspector_material::validate(&mut reader, source, declaration),
            )?;
            used.insert(address);
        }
        if !super::covered(used.len(), materials.len()) {
            return Err("unreferenced material".into());
        }
        Ok(row)
    }

    fn matches_file(root: &Path, name: &str, expected: &str) -> Result<bool> {
        let mut path = root.to_owned();
        for part in name.split('/') {
            if matches!(part, "" | "." | "..") {
                return Ok(false);
            }
            path.push(part);
            if fs::symlink_metadata(&path)?.is_symlink() {
                return Ok(false);
            }
        }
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
        if utility["resultModule"] != name || utility["modulePath"] != path {
            return Ok(false);
        }
        for (key, field) in [
            ("claimGid", "claim_gid"),
            ("claimSourcePath", "claim_source_path"),
            ("claimSourceSha256", "claim_source_sha256"),
            ("resultGid", "result_gid"),
        ] {
            if !row[field].is_string() || utility[key] != row[field] {
                return Ok(false);
            }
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
        let evidence = &row["utility_refutation"];
        let source_ok = row["module"] == name
            && row["source_path"] == path
            && matches_file(
                &root,
                &path,
                row["source_sha256"]
                    .as_str()
                    .ok_or("missing source digest")?,
            )?;
        let expected = !utility.is_null();
        let present = !evidence.is_null();
        let bound = source_ok
            && expected
            && present
            && claim_matches(&root, &name, &path, &utility, evidence)?;
        Ok(super::report_source(source_ok, expected, present, bound))
    }
}
