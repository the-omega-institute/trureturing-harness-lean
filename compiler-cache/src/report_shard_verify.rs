//! Validate a single Report artifact before the shard-wide Lake hash pass.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (text.len() == 16 && forall|i: int| 0 <= i < text.len() ==>
        (48 <= #[trigger] text@[i] <= 57 || 97 <= text@[i] <= 102)),
))]
fn lake_hash(text: &[u8]) -> bool {
    if text.len() != 16 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= text.len(),
            forall|j: int| 0 <= j < i ==>
                (48 <= #[trigger] text@[j] <= 57 || 97 <= text@[j] <= 102),
        decreases text.len() - i,
    ))]
    while i < text.len() {
        let c = text[i];
        if !matches!(c, 48..=57 | 97..=102) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (module && path && evidence && fields),
))]
fn obligation_matches(module: bool, path: bool, evidence: bool, fields: bool) -> bool {
    module && path && evidence && fields
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!directory && (if outer { kind == 0 || kind == 0o100000u32 } else { kind != 0o120000u32 })),
))]
fn member_type(outer: bool, directory: bool, kind: u32) -> bool {
    !directory
        && if outer {
            kind == 0 || kind == 0o100000
        } else {
            kind != 0o120000
        }
}

// A ZIP64 locator addresses the end of the directory, even when a
// prefix precedes the archive. The record occupies the rest of the gap.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (offset + size == relative && length + 12 == available),
))]
fn valid_record(offset: u64, size: u64, relative: u64, length: u64, available: u64) -> bool {
    offset <= relative
        && size == relative - offset
        && length <= available
        && available - length == 12
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (cursor == end && (wide || entries <= 65535) && (!outer || entries == 3)),
))]
fn complete_directory(cursor: u64, end: u64, entries: u64, wide: bool, outer: bool) -> bool {
    cursor == end && (wide || entries <= 65535) && (!outer || entries == 3)
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    next.is_some() == (cursor + 46 + name + extra + comment <= end),
    next.is_some() ==> next.unwrap() == cursor + 46 + name + extra + comment,
    next.is_some() ==> cursor < next.unwrap() <= end,
))]
fn advance_header(cursor: u64, end: u64, name: u16, extra: u16, comment: u16) -> Option<u64> {
    let step = 46 + u64::from(name) + u64::from(extra) + u64::from(comment);
    if cursor <= end && step <= end - cursor {
        Some(cursor + step)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(start => ensures
    start.is_some() == (size + offset <= end),
    start.is_some() ==> start.unwrap() + size == end && start.unwrap() >= offset,
))]
fn directory_start(end: u64, size: u64, offset: u64) -> Option<u64> {
    if size <= end && end - size >= offset {
        Some(end - size)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (observed_start == start && (duplicates || observed_entries == entries)),
))]
fn same_directory(
    start: u64,
    entries: u64,
    observed_start: u64,
    observed_entries: u64,
    duplicates: bool,
) -> bool {
    start == observed_start && (duplicates || observed_entries == entries)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{lake_hash, member_type, obligation_matches};
    use crate::inspector_child::digest;
    use crate::inspector_module::runtime::{MATERIALS, ORIGIN, RAW};
    use crate::inspector_prepare::runtime::{FileError, read_json};
    use crate::{inspector_material, inspector_rows};
    use serde_json::Value;
    use std::cell::Cell;
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs::{self, File};
    use std::io::{self, Read, Seek};
    use std::os::unix::fs::{FileExt, OpenOptionsExt};
    use std::path::{Path, PathBuf};
    use std::rc::Rc;
    use zip::{ZipArchive, result::ZipError};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn read(path: &Path) -> Result<Vec<u8>> {
        fs::read(path).map_err(|e| FileError::reading(e, path).into())
    }

    #[derive(Debug)]
    pub(crate) struct TraceDecode {
        pub bytes: Vec<u8>,
        diagnostic: Box<dyn std::error::Error>,
    }

    impl std::fmt::Display for TraceDecode {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            std::fmt::Display::fmt(&self.diagnostic, f)
        }
    }

    impl std::error::Error for TraceDecode {}

    fn trace(directory: &Path, name: &str) -> Result<String> {
        let data = read(&directory.join(format!("{name}.zip.trace")))?;
        let doc = read_json(&data).map_err(|e| {
            if let Some(key) = e.to_string().strip_prefix("duplicate JSON field: ") {
                format!("lean-report-inputs.json: {key}: duplicate JSON field").into()
            } else {
                Box::new(TraceDecode {
                    bytes: data,
                    diagnostic: e,
                }) as Box<dyn std::error::Error>
            }
        })?;
        let hash = doc["outputs"].as_str().and_then(|s| s.strip_suffix(".zip"));
        let dep = doc["depHash"].as_str();
        match (hash, dep) {
            (Some(hash), Some(dep))
                if lake_hash(hash.as_bytes())
                    && lake_hash(dep.as_bytes())
                    && read(&directory.join(format!("{name}.zip.hash")))? == hash.as_bytes() =>
            {
                return Ok(hash.to_owned());
            }
            _ => {}
        }
        Err(format!("invalid Lake report trace or hash for {name}").into())
    }

    fn safe_file(root: &Path, relative: &Path) -> bool {
        let path = root.join(relative);
        !path.is_symlink()
            && !root.is_symlink()
            && relative.ancestors().skip(1).all(|parent| {
                let p = root.join(parent);
                !p.is_symlink() && (!p.exists() || p.is_dir())
            })
            && path.is_file()
    }

    fn check_report_utility(
        root: &Path,
        name: &str,
        row: &Value,
        source: &Path,
        utility: Option<&Value>,
    ) -> Result<()> {
        let evidence = &row["utility_refutation"];
        let Some(utility) = utility.filter(|v| !v.is_null()) else {
            if !evidence.is_null() {
                return Err(format!("unexpected report utility evidence: {name}").into());
            }
            return Ok(());
        };
        let field = |key: &str| utility.get(key).ok_or_else(|| format!("'{key}'"));
        let module = field("resultModule")? == name;
        let path = module && field("modulePath")?.as_str() == source.to_str();
        let mut fields = true;
        if path && !evidence.is_null() {
            for (key, target) in [
                ("claimGid", "claim_gid"),
                ("claimSourcePath", "claim_source_path"),
                ("claimSourceSha256", "claim_source_sha256"),
                ("resultGid", "result_gid"),
            ] {
                if field(key)? != &evidence[target] {
                    fields = false;
                    break;
                }
            }
        }
        if !obligation_matches(module, path, !evidence.is_null(), fields) {
            return Err(
                format!("report utility differs from its current obligation: {name}").into(),
            );
        }
        let claim = evidence["claim_source_path"]
            .as_str()
            .ok_or("invalid typed refutation")?;
        if claim.split('/').any(|part| matches!(part, "" | "." | "..")) {
            return Err(format!("invalid member path: {claim}").into());
        }
        if !safe_file(root, Path::new(claim))
            || format!("sha256:{}", digest(&root.join(claim))?) != evidence["claim_source_sha256"]
        {
            return Err(format!("stale or unsafe report utility claim source: {name}").into());
        }
        Ok(())
    }

    // zip 9.9 may try an earlier EOCD after a malformed one. Observe its
    // own reads during open, with no second pass over the report or spool.
    #[derive(Clone, Copy, Default)]
    enum Directory {
        #[default]
        Done,
        Tail,
        Invalid(&'static str),
        WrongMembers,
        Count {
            footer: u64,
            wide: Option<u64>,
            start: u64,
            entries: u64,
        },
    }

    // Only the decoder sees these fields. The file supplied to Lake and the
    // bytes included in the shard are never rewritten.
    fn overlay(buf: &mut [u8], at: u64, position: u64, bytes: &[u8]) {
        for (i, &value) in bytes.iter().enumerate() {
            if let Some(byte) = (position + i as u64)
                .checked_sub(at)
                .and_then(|index| buf.get_mut(index as usize))
            {
                *byte = value;
            }
        }
    }

    struct ZipInput {
        file: File,
        position: u64,
        end: u64,
        outer: bool,
        directory: Option<Rc<Cell<Directory>>>,
    }

    // Python's ZipFile walks the declared directory length. The locked
    // decoder walks the reported count and may fall back to an embedded ZIP.
    // Use its first tail read, fetching only missing directory metadata.
    fn paired_directory(file: &File, bytes: &[u8], at: u64, outer: bool) -> io::Result<Directory> {
        let magic = b"PK\x05\x06";
        let mut tail = Vec::new();
        let (bytes, at) = if bytes.windows(4).any(|w| w == magic) || at == 0 {
            (bytes, at)
        } else {
            let previous = at.min((65535 + 22usize).saturating_sub(bytes.len()) as u64);
            tail.resize(previous as usize, 0);
            file.read_exact_at(&mut tail, at - previous)?;
            tail.extend_from_slice(bytes);
            (tail.as_slice(), at - previous)
        };
        let footer = bytes
            .len()
            .checked_sub(22)
            .filter(|&i| bytes[i..].starts_with(magic) && bytes.ends_with(&[0, 0]))
            .or_else(|| bytes.windows(4).rposition(|w| w == magic));
        let Some(index) = footer.filter(|i| bytes.len() - i >= 22) else {
            return Ok(Directory::Invalid("File is not a zip file"));
        };
        let record = &bytes[index..index + 22];
        let footer = at + index as u64;
        let read = |position: u64, buf: &mut [u8]| -> io::Result<()> {
            if position >= at {
                let index = (position - at) as usize;
                buf.copy_from_slice(&bytes[index..index + buf.len()]);
                Ok(())
            } else {
                file.read_exact_at(buf, position)
            }
        };
        let long = |bytes: &[u8], i| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap());
        let quad = |bytes: &[u8], i| u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap());

        let mut locator = [0; 20];
        if footer >= 20 {
            read(footer - 20, &mut locator)?;
        }
        let (wide, size, offset) = if locator.starts_with(b"PK\x06\x07") {
            if long(&locator, 4) != 0 || long(&locator, 16) > 1 {
                return Ok(Directory::Invalid(
                    "zipfiles that span multiple disks are not supported",
                ));
            }
            let relative = quad(&locator, 8);
            let Some(last) = footer.checked_sub(76).filter(|&p| p >= relative) else {
                return Ok(Directory::Invalid(
                    "Corrupt zip64 end of central directory locator",
                ));
            };
            let mut wide = [0; 56];
            let mut location = relative;
            read(location, &mut wide)?;
            if !wide.starts_with(b"PK\x06\x06") && relative != last {
                location = last;
                read(location, &mut wide)?;
            }
            if !wide.starts_with(b"PK\x06\x06") {
                return Ok(Directory::Invalid(
                    "Zip64 end of central directory record not found",
                ));
            }
            let size = quad(&wide, 40);
            let offset = quad(&wide, 48);
            if !super::valid_record(
                offset,
                size,
                relative,
                quad(&wide, 4),
                footer - 20 - location,
            ) {
                return Ok(Directory::Invalid(
                    "Corrupt zip64 end of central directory record",
                ));
            }
            (Some(location), size, offset)
        } else {
            (
                None,
                u64::from(long(record, 12)),
                u64::from(long(record, 16)),
            )
        };
        let end = wide.unwrap_or(footer);
        let Some(start) = super::directory_start(end, size, offset) else {
            return Ok(Directory::Invalid("Bad offset for central directory"));
        };
        let mut cursor = start;
        let mut entries = 0u64;
        while cursor < end {
            if end - cursor < 46 {
                return Ok(Directory::Invalid("Truncated central directory"));
            }
            let mut header = [0; 46];
            read(cursor, &mut header)?;
            if !header.starts_with(b"PK\x01\x02") {
                return Ok(Directory::Invalid("Bad magic number for central directory"));
            }
            let field = |i| u16::from_le_bytes([header[i], header[i + 1]]);
            let Some(next) = super::advance_header(cursor, end, field(28), field(30), field(32))
            else {
                return Ok(Directory::Invalid("Truncated central directory"));
            };
            cursor = next;
            entries += 1;
        }
        Ok(
            if super::complete_directory(cursor, end, entries, wide.is_some(), outer) {
                Directory::Count {
                    footer,
                    wide,
                    start,
                    entries,
                }
            } else {
                Directory::WrongMembers
            },
        )
    }

    impl Seek for ZipInput {
        fn seek(&mut self, from: io::SeekFrom) -> io::Result<u64> {
            self.position = self.file.seek(from)?;
            if matches!(from, io::SeekFrom::End(0)) {
                self.end = self.position;
            }
            Ok(self.position)
        }
    }

    impl Read for ZipInput {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            let count = self.file.read(buf)?;
            if let Some(state) = &self.directory {
                let bytes = &mut buf[..count];
                if matches!(state.get(), Directory::Tail)
                    && self.position + count as u64 == self.end
                {
                    state.set(paired_directory(
                        &self.file,
                        bytes,
                        self.position,
                        self.outer,
                    )?);
                }
                if let Directory::Count {
                    footer,
                    wide,
                    entries,
                    ..
                } = state.get()
                {
                    if let Some(position) = wide {
                        // Request the validated ZIP64 record even when the
                        // writer did not saturate the ZIP32 fallback count.
                        overlay(bytes, self.position, footer + 8, &[255; 4]);
                        for field in [24, 32] {
                            overlay(
                                bytes,
                                self.position,
                                position + field,
                                &entries.to_le_bytes(),
                            );
                        }
                    } else {
                        // The entire directory is present in this one file.
                        let [lo, hi] = (entries as u16).to_le_bytes();
                        overlay(
                            bytes,
                            self.position,
                            footer + 4,
                            &[0, 0, 0, 0, lo, hi, lo, hi],
                        );
                    }
                }
            }
            self.position += count as u64;
            Ok(count)
        }
    }

    struct Bundle {
        file: File,
        zip: ZipArchive<ZipInput>,
        paired: bool,
    }

    #[derive(Debug)]
    pub(crate) struct ZipDecode {
        module: String,
        cause: String,
    }

    impl std::fmt::Display for ZipDecode {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(f, "invalid report ZIP for {}", self.module)
        }
    }

    impl std::error::Error for ZipDecode {}

    type Failure = Box<dyn std::error::Error>;

    impl ZipDecode {
        pub(crate) fn cause(&self) -> &str {
            &self.cause
        }

        fn diagnostic(name: &str, cause: impl Into<String>) -> Failure {
            Box::new(Self {
                module: name.to_owned(),
                cause: cause.into(),
            })
        }

        fn member(name: &str, error: ZipError) -> Failure {
            if matches!(error, ZipError::InvalidArchive(ref reason) if reason == "Invalid local file header")
            {
                return Self::diagnostic(name, "Bad magic number for file header");
            }
            format!("invalid report ZIP for {name}").into()
        }

        fn stream(name: &str, key: &str, error: io::Error) -> Failure {
            // The pinned CRC reader emits this exact InvalidData on EOF.
            if error.kind() == io::ErrorKind::InvalidData && error.to_string() == "Invalid checksum"
            {
                return Self::diagnostic(name, format!("Bad CRC-32 for file '{key}'"));
            }
            Box::new(FileError::stream(
                error,
                format!("invalid report ZIP for {name}"),
            ))
        }
    }

    fn bytes_repr(bytes: &[u8]) -> String {
        let quote = if bytes.contains(&b'\'') && !bytes.contains(&b'"') {
            b'"'
        } else {
            b'\''
        };
        let mut text = String::from("b");
        text.push(quote as char);
        for &b in bytes {
            if matches!(b, b'\'' | b'"') && b != quote {
                text.push(b as char);
            } else {
                text.extend(std::ascii::escape_default(b).map(char::from));
            }
        }
        text.push(quote as char);
        text
    }

    impl Bundle {
        fn open(file: File, name: &str, paired: bool, outer: bool) -> Result<Self> {
            let directory = paired.then(|| Rc::new(Cell::new(Directory::Tail)));
            let zip = ZipArchive::new(ZipInput {
                file: file.try_clone()?,
                position: 0,
                end: 0,
                directory: directory.clone(),
                outer,
            });
            // Even a complete older directory cannot repair a broken final
            // record. Keep system and unsupported-format failures separate.
            let observed = directory.map(|d| d.take()).unwrap_or_default();
            if matches!(&zip, Ok(_) | Err(ZipError::InvalidArchive(_))) {
                if matches!(observed, Directory::WrongMembers) {
                    return Err(if outer {
                        "invalid native artifact members"
                    } else {
                        "duplicate, missing, or unreferenced material"
                    }
                    .into());
                }
                if let Directory::Invalid(cause) = observed {
                    return Err(ZipDecode::diagnostic(name, cause));
                }
            }
            let zip = zip.map_err(|error| {
                if let ZipError::InvalidArchive(reason) = error {
                    if reason == "Invalid Central Directory header" {
                        return ZipDecode::diagnostic(
                            name,
                            "Bad magic number for central directory",
                        );
                    }
                    if reason == "Could not find EOCD" {
                        return ZipDecode::diagnostic(name, "File is not a zip file");
                    }
                }
                Failure::from(format!("invalid report ZIP for {name}"))
            })?;
            // The decoder counts unique names. Leave duplicates to the
            // outer and materials checks, which report different errors.
            if let Directory::Count { start, entries, .. } = observed {
                if !super::same_directory(
                    start,
                    entries,
                    zip.central_directory_start(),
                    zip.len() as u64,
                    zip.has_duplicate_names(),
                ) {
                    return Err(format!("invalid report ZIP for {name}").into());
                }
            }
            Ok(Self { file, zip, paired })
        }

        fn check_type(&mut self, key: &str, outer: bool, name: &str) -> Result<()> {
            // The paired reader checks every central entry before opening
            // any local header. A later header must not mask an earlier CRC.
            let raw;
            let entry = if self.paired {
                let index = self
                    .zip
                    .index_for_name_raw(key.as_bytes())
                    .ok_or_else(|| format!("invalid report ZIP for {name}"))?;
                self.zip
                    .by_index_data(index)
                    .map_err(|e| ZipDecode::member(name, e))?
            } else {
                raw = self
                    .zip
                    .by_name_raw(key.as_bytes())
                    .map_err(|e| ZipDecode::member(name, e))?;
                raw.entry()
            };
            let kind = (entry.external_attributes() >> 16) & 0o170000;
            if !member_type(outer, key.ends_with('/'), kind) {
                return Err(if outer {
                    "nonregular native artifact member"
                } else {
                    "nonregular material"
                }
                .into());
            }
            if entry.encrypted() {
                return Err(if outer {
                    "encrypted native artifact member"
                } else {
                    "encrypted material"
                }
                .into());
            }
            Ok(())
        }

        fn with_member<T>(
            &mut self,
            key: &str,
            name: &str,
            work: impl FnOnce(&mut dyn Read) -> Result<T>,
        ) -> Result<T> {
            let invalid = || format!("invalid report ZIP for {name}");
            if self.paired {
                let index = self
                    .zip
                    .index_for_name_raw(key.as_bytes())
                    .ok_or_else(invalid)?;
                let data = self
                    .zip
                    .by_index_data(index)
                    .map_err(|e| ZipDecode::member(name, e))?;
                if self
                    .file
                    .metadata()?
                    .len()
                    .saturating_sub(data.header_start())
                    < 30
                {
                    return Err(ZipDecode::diagnostic(name, "Truncated file header"));
                }
            }
            let mut entry = self
                .zip
                .by_name(key)
                .map_err(|e| ZipDecode::member(name, e))?;
            // ZipFile.open compares the local name to the central-directory name.
            let offset = entry.header_start();
            let mut local = [0u8; 30];
            self.file
                .read_exact_at(&mut local, offset)
                .map_err(|_| invalid())?;
            let len = u16::from_le_bytes([local[26], local[27]]) as usize;
            let mut bytes = vec![0; len];
            self.file
                .read_exact_at(&mut bytes, offset.checked_add(30).ok_or_else(invalid)?)
                .map_err(|_| invalid())?;
            if bytes != key.as_bytes() {
                return Err(ZipDecode::diagnostic(
                    name,
                    format!(
                        "File name in directory '{key}' and header {} differ.",
                        bytes_repr(&bytes)
                    ),
                ));
            }
            let result = work(&mut entry).map_err(|e| match e.downcast::<io::Error>() {
                Ok(io) => ZipDecode::stream(name, key, *io),
                Err(other) => other,
            })?;
            if entry.read(&mut [0]).map_err(|_| invalid())? != 0 {
                return Err(invalid().into());
            }
            Ok(result)
        }

        fn document(&mut self, key: &str, name: &str) -> Result<Vec<u8>> {
            self.with_member(key, name, |reader| {
                let mut bytes = Vec::new();
                reader.read_to_end(&mut bytes)?;
                Ok(bytes)
            })
        }

        fn outer(path: &Path, name: &str, paired: bool) -> Result<Self> {
            let file = File::open(path).map_err(|e| FileError::reading(e, path))?;
            let mut bundle = Self::open(file, name, paired, true)?;
            let expected = [RAW, MATERIALS, ORIGIN];
            if bundle.zip.has_duplicate_names()
                || bundle.zip.len() != expected.len()
                || bundle
                    .zip
                    .file_names()
                    .any(|key| !key.is_ok_and(|s| expected.contains(&s.as_ref())))
            {
                return Err("invalid native artifact members".into());
            }
            for key in expected {
                bundle.check_type(key, true, name)?;
            }
            Ok(bundle)
        }

        fn unpack(path: &Path, name: &str, paired: bool) -> Result<(Vec<u8>, Self, Vec<u8>)> {
            let mut bundle = Self::outer(path, name, paired)?;
            let raw = bundle.document(RAW, name)?;
            let temp =
                std::env::temp_dir().join(format!("report-materials-{}", uuid::Uuid::new_v4()));
            let mut spool = File::options()
                .read(true)
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(&temp)
                .map_err(|e| FileError::at(e, &temp))?;
            fs::remove_file(&temp).map_err(|e| FileError::at(e, &temp))?;
            bundle.with_member(MATERIALS, name, |reader| {
                io::copy(reader, &mut spool)?;
                Ok(())
            })?;
            let origin = bundle.document(ORIGIN, name)?;
            spool.rewind()?;
            let materials = Self::open(spool, name, paired, false)?;
            if materials.zip.has_duplicate_names() {
                return Err("duplicate, missing, or unreferenced material".into());
            }
            Ok((raw, materials, origin))
        }

        fn materials(&mut self, name: &str, row: &Value) -> Result<()> {
            let missing = "duplicate, missing, or unreferenced material";
            let source = row["source_path"].as_str().ok_or("invalid source path")?;
            let mut references = BTreeMap::<String, Vec<&Value>>::new();
            let mut order = Vec::new();
            for decl in row["declarations"]
                .as_array()
                .ok_or("invalid declarations")?
            {
                let digest = decl["type_sha256"]
                    .as_str()
                    .and_then(|s| s.strip_prefix("sha256:"))
                    .ok_or(missing)?;
                let key = format!("sha256/{digest}");
                references
                    .entry(key.clone())
                    .or_insert_with(|| {
                        order.push(key);
                        Vec::new()
                    })
                    .push(decl);
            }
            let available: BTreeSet<_> = self
                .zip
                .file_names()
                .collect::<std::result::Result<_, _>>()
                .map_err(|_| format!("invalid report ZIP for {name}"))?;
            if order.iter().any(|key| !available.contains(key.as_str())) {
                return Err(missing.into());
            }
            // Every declaration is bound separately, even with shared material.
            for key in order {
                self.check_type(&key, false, name)?;
                for declaration in &references[&key] {
                    self.with_member(&key, name, |mut reader| {
                        inspector_material::validate(&mut reader, source, declaration)
                    })?;
                }
            }
            if references.len() != self.zip.len() {
                return Err(missing.into());
            }
            Ok(())
        }
    }

    fn exact(value: &Value, fields: &[&str]) -> bool {
        value
            .as_object()
            .is_some_and(|v| v.len() == fields.len() && fields.iter().all(|k| v.contains_key(*k)))
    }

    fn origin_projection(raw: &[u8], origin: &[u8], row: &Value) -> Result<Value> {
        let mut record = read_json(origin)?;
        if !exact(
            &record,
            &[
                "module",
                "report_sha256",
                "input_projection",
                "producer_sources_sha256",
                "inspector_executable_sha256",
            ],
        ) {
            return Err("module production origin has unexpected fields".into());
        }
        let projection = &record["input_projection"];
        let name = row["module"]
            .as_str()
            .ok_or("invalid or duplicate module/source binding")?;
        if !inspector_rows::runtime::projection(projection, &row["module"]) {
            if !exact(projection, &["schema", "module", "inputs"]) {
                return Err("judge input projection has unexpected fields".into());
            }
            if projection["schema"] != "stratalint-judge-input-projection-v1"
                || projection["module"] != name
                || !projection["inputs"].is_array()
            {
                return Err(format!("contract.discovery:invalid_projection:{name}").into());
            }
            if projection["inputs"].as_array().is_some_and(|rows| {
                rows.iter()
                    .any(|entry| !exact(entry, &["type", "owner", "name"]))
            }) {
                return Err("judge input projection entry has unexpected fields".into());
            }
            return Err(format!("contract.discovery:invalid_projection_entry:{name}").into());
        }
        inspector_rows::validate_origin(raw, origin, row)?;
        Ok(record["input_projection"].take())
    }

    fn sorted_strings(value: &Value) -> bool {
        value.as_array().is_some_and(|values| {
            values.iter().all(Value::is_string)
                && values.windows(2).all(|w| w[0].as_str() < w[1].as_str())
        })
    }

    fn row_diagnostic(row: &Value) -> &'static str {
        let mut fields = vec![
            "module",
            "source_path",
            "source_sha256",
            "imports",
            "declarations",
        ];
        fields.extend(
            [
                "information_registration_errors",
                "information_templates",
                "utility_refutation",
            ]
            .into_iter()
            .filter(|key| row.get(*key).is_some()),
        );
        if !exact(row, &fields) {
            return "module has unexpected fields";
        }
        if !["module", "source_path"]
            .iter()
            .all(|k| row[*k].as_str().is_some_and(|s| !s.is_empty()))
            || !row["source_sha256"]
                .as_str()
                .and_then(|s| s.strip_prefix("sha256:"))
                .is_some_and(|s| inspector_rows::report_digest(s.as_bytes()))
        {
            return "invalid or duplicate module/source binding";
        }
        if !sorted_strings(&row["imports"]) {
            return "imports must be sorted and unique strings";
        }
        if row
            .get("information_registration_errors")
            .is_some_and(|v| !sorted_strings(v))
        {
            return "registration errors must be sorted and unique strings";
        }
        if let Some(t) = row.get("information_templates") {
            if !exact(t, &["schema_version", "inventory", "registered", "records"]) {
                return "Inspector declared-template evidence has unexpected fields";
            }
            if t["schema_version"].as_u64() != Some(1)
                || !["inventory", "registered", "records"]
                    .iter()
                    .all(|k| t[*k].is_array())
            {
                return "Inspector declared-template evidence is malformed";
            }
        }
        if let Some(v) = row.get("utility_refutation") {
            if !exact(
                v,
                &[
                    "claim_gid",
                    "claim_source_path",
                    "claim_source_sha256",
                    "result_gid",
                    "is_closed_negation",
                ],
            ) {
                return "utility refutation has unexpected fields";
            }
            if !v["is_closed_negation"].is_boolean()
                || !["claim_gid", "claim_source_path", "result_gid"]
                    .iter()
                    .all(|k| v[*k].as_str().is_some_and(|s| !s.is_empty()))
                || !v["claim_source_sha256"]
                    .as_str()
                    .and_then(|s| s.strip_prefix("sha256:"))
                    .is_some_and(|s| inspector_rows::report_digest(s.as_bytes()))
            {
                return "invalid typed refutation";
            }
        }
        let Some(items) = row["declarations"].as_array() else {
            return "invalid declarations";
        };
        for item in items {
            if !exact(
                item,
                &[
                    "axioms",
                    "include_in_statement",
                    "kind",
                    "name",
                    "name_key",
                    "statement_id",
                    "type_sha256",
                ],
            ) {
                return "declaration has unexpected fields";
            }
            if !sorted_strings(&item["axioms"]) {
                return "axioms must be sorted and unique strings";
            }
        }
        "invalid or duplicate declaration"
    }

    // Translate the shared single-row reader's coarse errors at this boundary.
    // The publication reader checks unused materials before the row count.
    fn report_error(
        raw: &[u8],
        empty_zip: bool,
        name: &str,
        error: Box<dyn std::error::Error>,
    ) -> Box<dyn std::error::Error> {
        let message = error.to_string();
        if let Ok(document) = read_json(raw) {
            if document["schema"] != "stratalint-raw-lean-report-v4"
                || !document["modules"].is_array()
            {
                return "invalid raw report schema".into();
            }
            if message == "native module binding mismatch" {
                if !empty_zip && document["modules"].as_array().is_some_and(Vec::is_empty) {
                    return "duplicate, missing, or unreferenced material".into();
                }
                return format!("report differs from the current module or source: {name}").into();
            }
            if matches!(
                message.as_str(),
                "invalid report module"
                    | "invalid or duplicate declaration"
                    | "invalid template evidence"
            ) {
                return row_diagnostic(&document["modules"][0]).into();
            }
        }
        if message == "expected one canonical report module" {
            return "noncanonical raw report bytes".into();
        }
        error
    }

    /// Return the claimed Lake artifact hash and the authenticated projection.
    /// The shard caller submits the ZIP and its trace to ModuleArtifactHashes.
    pub(crate) fn provenance(path: &Path, name: &str, paired: bool) -> Result<Value> {
        let mut bundle = Bundle::outer(path, name, paired)?;
        read_json(&bundle.document(ORIGIN, name)?)
    }

    pub(crate) fn verify_report(
        root: &Path,
        build: &Path,
        name: &str,
        source: &Path,
        utility: Option<&Value>,
        paired: bool,
    ) -> Result<(String, Value)> {
        let directory = build.join("lean-inspector/modules");
        let hash = trace(&directory, name)?;
        let source: PathBuf = source
            .components()
            .filter(|c| *c != std::path::Component::CurDir)
            .collect();
        let path = root.join(&source);
        if !safe_file(root, &source) {
            return Err(format!("unsafe report source: {}", path.display()).into());
        }
        let (raw, mut materials, origin) =
            Bundle::unpack(&directory.join(format!("{name}.zip")), name, paired)?;
        let mismatch = || format!("report differs from the current module or source: {name}");
        let (row, _) = inspector_rows::validated_row(&raw)
            .map_err(|e| report_error(&raw, materials.zip.is_empty(), name, e))?;
        materials.materials(name, &row)?;
        if row["module"] != name
            || row["source_path"].as_str() != source.to_str()
            || row["source_sha256"] != format!("sha256:{}", digest(&path)?)
        {
            return Err(mismatch().into());
        }
        check_report_utility(root, name, &row, &source, utility)?;
        Ok((hash, origin_projection(&raw, &origin, &row)?))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::inspector_prepare::runtime::canonical;
        use crate::inspector_zip::Writer;
        use serde_json::json;
        use std::os::unix::fs::symlink;

        const HASH: &str = "0123456789abcdef";

        struct Fixture {
            root: PathBuf,
            modules: PathBuf,
        }

        impl Drop for Fixture {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.root);
            }
        }

        impl Fixture {
            fn new() -> Result<Self> {
                let root =
                    std::env::temp_dir().join(format!("verify-report-{}", uuid::Uuid::new_v4()));
                fs::create_dir(&root)?;
                let modules = root.join("lean-inspector/modules");
                fs::create_dir_all(&modules)?;
                fs::write(root.join("A.lean"), "source")?;
                fs::write(modules.join("A.zip.hash"), HASH)?;
                fs::write(
                    modules.join("A.zip.trace"),
                    canonical(&json!({
                        "outputs":format!("{HASH}.zip"),"depHash":"fedcba9876543210"
                    })),
                )?;
                Ok(Self { root, modules })
            }

            fn check(&self, utility: Option<&Value>) -> Result<(String, Value)> {
                verify_report(
                    &self.root,
                    &self.root,
                    "A",
                    Path::new("A.lean"),
                    utility,
                    true,
                )
            }

            fn row(&self) -> Result<Value> {
                Ok(json!({"module":"A","imports":[],"declarations":[],
                    "source_path":"A.lean","source_sha256":format!("sha256:{}",digest(&self.root.join("A.lean"))?)}))
            }

            fn write(&self, row: Value, material: Option<&[u8]>, stale: bool) -> Result<Value> {
                let raw = self.root.join(RAW);
                fs::write(
                    &raw,
                    canonical(&json!({"schema":"stratalint-raw-lean-report-v4","modules":[row]})),
                )?;
                let projection = json!({"module":"A","schema":"stratalint-judge-input-projection-v1",
                    "inputs":[{"type":"LeanInformationAudit.Contract.Seal","name":"audit","owner":"A"}]});
                let sha = if stale { "c".repeat(64) } else { digest(&raw)? };
                fs::write(
                    self.root.join(ORIGIN),
                    canonical(&json!({
                        "module":"A","producer_sources_sha256":"a".repeat(64),
                        "inspector_executable_sha256":"b".repeat(64),"report_sha256":sha,
                        "input_projection":projection
                    })),
                )?;
                let mut inner = Writer::new(&self.root.join(MATERIALS))?;
                if let Some(mut content) = material {
                    let (hash, _, _) = inspector_material::identities(
                        &mut &content[..],
                        "A.lean",
                        &json!({"kind":"def","name_key":"x"}),
                    )?;
                    inner.deflate(
                        &format!("sha256/{}", &hash[7..]),
                        content.len() as u64,
                        &mut content,
                    )?;
                }
                inner.finish()?;
                self.pack()?;
                Ok(projection)
            }

            fn pack(&self) -> Result<()> {
                let mut outer = Writer::new(&self.modules.join("A.zip"))?;
                for key in [RAW, MATERIALS, ORIGIN] {
                    outer.store(key, &self.root.join(key))?;
                }
                outer.finish()
            }
        }

        #[test]
        fn missing_end_record_in_report_and_materials_keeps_the_original_cause() -> Result<()> {
            let f = Fixture::new()?;
            let path = f.modules.join("A.zip");
            for bytes in [b"".as_slice(), b"bad zip", b"PK\x03\x04"] {
                fs::write(&path, bytes)?;
                let error = f.check(None).unwrap_err();
                assert_eq!(error.to_string(), "invalid report ZIP for A");
                assert_eq!(
                    error.downcast_ref::<ZipDecode>().unwrap().cause(),
                    "File is not a zip file"
                );
            }
            f.write(f.row()?, None, false)?;
            fs::write(f.root.join(MATERIALS), "bad zip")?;
            let mut outer = Writer::new(&path)?;
            for key in [RAW, MATERIALS, ORIGIN] {
                outer.store(key, &f.root.join(key))?;
            }
            outer.finish()?;
            let error = f.check(None).unwrap_err();
            assert_eq!(error.to_string(), "invalid report ZIP for A");
            assert_eq!(
                error.downcast_ref::<ZipDecode>().unwrap().cause(),
                "File is not a zip file"
            );
            f.write(f.row()?, None, false)?;
            f.check(None)?;
            Ok(())
        }

        fn directory_start(data: &[u8]) -> usize {
            let record = &data[data.len() - 22..];
            assert!(record.starts_with(b"PK\x05\x06"));
            u32::from_le_bytes(record[16..20].try_into().unwrap()) as usize
        }

        fn set_count(bytes: &mut [u8], count: u16) {
            let at = bytes.len() - 14;
            for pos in [at, at + 2] {
                bytes[pos..pos + 2].copy_from_slice(&count.to_le_bytes());
            }
        }

        #[test]
        fn paired_directory_uses_the_members_even_if_the_footer_count_is_stale() -> Result<()> {
            let f = Fixture::new()?;
            f.write(f.row()?, None, false)?;
            let path = f.modules.join("A.zip");
            let good = fs::read(&path)?;
            let expected = f.check(None)?;
            for count in [2, 4] {
                let mut bytes = good.clone();
                set_count(&mut bytes, count);
                fs::write(&path, &bytes)?;
                assert!(Bundle::outer(&path, "A", false).is_err());
                assert_eq!(f.check(None)?, expected);
                assert_eq!(fs::read(&path)?, bytes);
            }
            fs::write(path, good)?;
            assert_eq!(f.check(None)?, expected);
            Ok(())
        }

        #[test]
        fn paired_directory_rejects_unlisted_and_duplicate_central_entries() -> Result<()> {
            let f = Fixture::new()?;
            f.write(f.row()?, None, false)?;
            let path = f.modules.join("A.zip");
            for hidden in [RAW, "extra"] {
                let mut writer = Writer::new(&path)?;
                for key in [RAW, MATERIALS, ORIGIN, hidden] {
                    writer.store(key, &f.root.join(RAW))?;
                }
                writer.finish()?;
                let mut bytes = fs::read(&path)?;
                set_count(&mut bytes, 3);
                fs::write(&path, &bytes)?;
                let e = Bundle::outer(&path, "A", true).err().expect("extra member");
                assert_eq!(e.to_string(), "invalid native artifact members");
                assert_eq!(fs::read(&path)?, bytes);
            }
            Ok(())
        }

        #[test]
        fn paired_directory_checks_the_actual_set_even_with_a_disk_field_or_comment() -> Result<()>
        {
            let f = Fixture::new()?;
            let path = f.modules.join("A.zip");
            f.write(f.row()?, None, false)?;
            let original = fs::read(&path)?;
            let expected = f.check(None)?;
            for n in [2, 3, 4] {
                let mut writer = Writer::new(&path)?;
                for key in [RAW, MATERIALS, ORIGIN, RAW].into_iter().take(n) {
                    writer.store(key, &f.root.join(key))?;
                }
                writer.finish()?;
                let mut bytes = fs::read(&path)?;
                let first = directory_start(&bytes);
                bytes[first + 34] = 1;
                set_count(&mut bytes, if n == 3 { 2 } else { 3 });
                for length in [0u16, 1004, 1600, u16::MAX] {
                    let mut commented = bytes[..bytes.len() - 2].to_vec();
                    commented.extend_from_slice(&length.to_le_bytes());
                    commented.resize(commented.len() + usize::from(length), b'c');
                    fs::write(&path, &commented)?;
                    if n == 3 {
                        assert_eq!(f.check(None)?, expected);
                    } else {
                        assert_eq!(
                            f.check(None).unwrap_err().to_string(),
                            "invalid native artifact members"
                        );
                    }
                    assert_eq!(fs::read(&path)?, commented);
                }
            }
            fs::write(&path, original)?;
            assert_eq!(f.check(None)?, expected);
            Ok(())
        }

        #[test]
        fn material_counts_cannot_hide_an_unreferenced_member() -> Result<()> {
            let f = Fixture::new()?;
            let path = f.root.join(MATERIALS);
            f.write(f.row()?, None, false)?;
            let expected = f.check(None)?;
            let mut empty = fs::read(&path)?;
            set_count(&mut empty, 2);
            fs::write(&path, empty)?;
            f.pack()?;
            assert_eq!(f.check(None)?, expected);
            f.write(f.row()?, Some(b"Nat"), false)?;
            let mut hidden = fs::read(&path)?;
            set_count(&mut hidden, 0);
            fs::write(&path, hidden)?;
            f.pack()?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "duplicate, missing, or unreferenced material"
            );
            f.write(f.row()?, None, false)?;
            assert_eq!(f.check(None)?, expected);
            Ok(())
        }

        #[test]
        fn paired_directory_keeps_truncation_and_offset_errors_distinct() -> Result<()> {
            let f = Fixture::new()?;
            let path = f.modules.join("A.zip");
            f.write(f.row()?, None, false)?;
            let original = fs::read(&path)?;
            let first = directory_start(&original);
            let end = original.len() - 22;
            let mut offset = original.clone();
            offset[first + 42..first + 46]
                .copy_from_slice(&(original.len() as u32 + 2).to_le_bytes());
            let residual = |length: usize| {
                let mut bytes = original[..end].to_vec();
                bytes.resize(end + length, b'x');
                bytes.extend_from_slice(&original[end..]);
                bytes[end + length + 12..end + length + 16]
                    .copy_from_slice(&((end - first + length) as u32).to_le_bytes());
                bytes
            };
            for (damaged, cause) in [
                (offset, "Truncated file header"),
                (residual(2), "Truncated central directory"),
                (residual(46), "Bad magic number for central directory"),
            ] {
                fs::write(&path, &damaged)?;
                let error = f.check(None).unwrap_err();
                assert_eq!(error.downcast_ref::<ZipDecode>().unwrap().cause(), cause);
                assert_eq!(fs::read(&path)?, damaged);
            }
            fs::write(path, original)?;
            f.check(None)?;
            Ok(())
        }

        #[test]
        fn zip64_counts_use_the_directory_and_a_split_locator_is_never_accepted() -> Result<()> {
            let f = Fixture::new()?;
            let path = f.modules.join("A.zip");
            f.write(f.row()?, None, false)?;
            let expected = f.check(None)?;
            let original = fs::read(&path)?;
            let end = original.len() - 22;
            let start = directory_start(&original);
            for count in [2u64, 4] {
                let mut wide = original[..end].to_vec();
                wide.extend_from_slice(b"PK\x06\x06");
                wide.extend_from_slice(&44u64.to_le_bytes());
                wide.extend_from_slice(&[45, 0, 45, 0]);
                wide.extend_from_slice(&[0; 8]);
                for value in [count, count, (end - start) as u64, start as u64] {
                    wide.extend_from_slice(&value.to_le_bytes());
                }
                wide.extend_from_slice(b"PK\x06\x07");
                wide.extend_from_slice(&[0; 4]);
                wide.extend_from_slice(&(end as u64).to_le_bytes());
                wide.extend_from_slice(&1u32.to_le_bytes());
                wide.extend_from_slice(&original[end..]);
                for sentinel in [3, u16::MAX] {
                    set_count(&mut wide, sentinel);
                    fs::write(&path, &wide)?;
                    assert_eq!(f.check(None)?, expected);
                    assert_eq!(fs::read(&path)?, wide);
                }
                wide[end + 72] = 2;
                fs::write(&path, &wide)?;
                let error = f.check(None).unwrap_err();
                assert_eq!(
                    error.downcast_ref::<ZipDecode>().unwrap().cause(),
                    "zipfiles that span multiple disks are not supported"
                );
            }
            fs::write(path, original)?;
            assert_eq!(f.check(None)?, expected);
            Ok(())
        }

        #[test]
        fn duplicate_names_keep_the_membership_error_after_recounting() -> Result<()> {
            let f = Fixture::new()?;
            f.write(f.row()?, None, false)?;
            let mut writer = Writer::new(&f.modules.join("A.zip"))?;
            for key in [RAW, RAW, ORIGIN] {
                writer.store(key, &f.root.join(key))?;
            }
            writer.finish()?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "invalid native artifact members"
            );
            f.write(f.row()?, None, false)?;
            let mut writer = Writer::new(&f.root.join(MATERIALS))?;
            for _ in 0..2 {
                writer.store("duplicate", &f.root.join(RAW))?;
            }
            writer.finish()?;
            f.pack()?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "duplicate, missing, or unreferenced material"
            );
            Ok(())
        }

        #[test]
        fn rejected_outer_directory_does_not_lose_its_cause_to_the_embedded_zip() -> Result<()> {
            let f = Fixture::new()?;
            f.write(f.row()?, None, false)?;
            let path = f.modules.join("A.zip");
            let data = fs::read(&path)?;
            let mut damaged = data.clone();
            damaged[directory_start(&data)] ^= 1;
            for (input, cause) in [
                (&data[..data.len() - 4], Some("File is not a zip file")),
                (&damaged[..], Some("Bad magic number for central directory")),
                // Without an outer signature the reference reader also sees the inner ZIP.
                (&data[..data.len() - 22], None),
            ] {
                fs::write(&path, input)?;
                for paired in [false, true] {
                    let error = Bundle::unpack(&path, "A", paired).err().unwrap();
                    let actual = error.downcast_ref::<ZipDecode>().map(ZipDecode::cause);
                    assert_eq!(actual, cause.filter(|_| paired));
                    assert_eq!(
                        error.to_string(),
                        if actual.is_some() {
                            "invalid report ZIP for A"
                        } else {
                            "invalid native artifact members"
                        }
                    );
                }
            }
            fs::write(path, data)?;
            f.check(None)?;
            Ok(())
        }

        #[test]
        fn partial_trailer_after_a_valid_directory_is_not_ignored_by_the_paired_reader()
        -> Result<()> {
            let f = Fixture::new()?;
            f.write(f.row()?, None, false)?;
            for path in [f.modules.join("A.zip"), f.root.join(MATERIALS)] {
                let original = fs::read(&path)?;
                let mut bytes = original.clone();
                bytes.extend_from_slice(b"PK\x05\x06");
                fs::write(&path, bytes)?;
                Bundle::open(File::open(&path)?, "A", false, false)?;
                let error = Bundle::open(File::open(&path)?, "A", true, false)
                    .err()
                    .unwrap();
                assert_eq!(
                    error.downcast_ref::<ZipDecode>().unwrap().cause(),
                    "File is not a zip file"
                );
                fs::write(path, original)?;
            }
            f.check(None)?;
            Ok(())
        }

        #[test]
        fn member_diagnostics_use_the_original_name_and_decoder_failure() -> Result<()> {
            let f = Fixture::new()?;
            f.write(f.row()?, None, false)?;
            let path = f.modules.join("A.zip");
            let data = fs::read(&path)?;
            let second = directory_start(&data) + 46 + RAW.len();
            for (offset, cause) in [
                (second, "Bad magic number for central directory"),
                (0, "Bad magic number for file header"),
                (
                    30,
                    "File name in directory 'raw-lean-report.json' and header b'saw-lean-report.json' differ.",
                ),
                (
                    directory_start(&data) + 16,
                    "Bad CRC-32 for file 'raw-lean-report.json'",
                ),
            ] {
                let mut bad = data.clone();
                bad[offset] ^= 1;
                fs::write(&path, bad)?;
                let error = f.check(None).unwrap_err();
                assert_eq!(error.downcast_ref::<ZipDecode>().unwrap().cause(), cause);
            }
            let mut double = data.clone();
            double[directory_start(&data) + 16] ^= 1;
            let last = double.windows(4).rposition(|w| w == b"PK\x03\x04").unwrap();
            double[last] ^= 1;
            fs::write(&path, double)?;
            let error = f.check(None).unwrap_err();
            assert_eq!(
                error.downcast_ref::<ZipDecode>().unwrap().cause(),
                "Bad CRC-32 for file 'raw-lean-report.json'"
            );
            assert_eq!(bytes_repr(b"'\t\n\\\xff"), "b\"'\\t\\n\\\\\\xff\"");
            assert_eq!(bytes_repr(b"'\""), "b'\\'\"'");
            fs::write(path, data)?;
            f.check(None)?;
            Ok(())
        }

        #[test]
        fn material_damage_precedes_source_mismatch() -> Result<()> {
            let f = Fixture::new()?;
            let mut row = f.row()?;
            let mut decl = json!({"kind":"def","name":"a","name_key":"a","axioms":[],"include_in_statement":false});
            let (hash, id, _) = inspector_material::identities(&mut &b"Nat"[..], "A.lean", &decl)?;
            let key = format!("sha256/{}", &hash[7..]);
            decl["type_sha256"] = hash.into();
            decl["statement_id"] = id.into();
            row["declarations"] = json!([decl]);
            f.write(row.clone(), Some(b"Nat"), false)?;
            f.check(None)?;
            let data = fs::read(f.root.join(MATERIALS))?;
            fs::write(f.root.join("A.lean"), "changed")?;
            let start = directory_start(&data);
            for (offset, cause) in [
                (Some(0), "Bad magic number for file header".to_owned()),
                (
                    Some(start),
                    "Bad magic number for central directory".to_owned(),
                ),
                (Some(start + 16), format!("Bad CRC-32 for file '{key}'")),
                (None, "File is not a zip file".to_owned()),
            ] {
                let mut bad = data.clone();
                if let Some(at) = offset {
                    bad[at] ^= 1;
                } else {
                    bad.truncate(data.len() - 1);
                }
                fs::write(f.root.join(MATERIALS), bad)?;
                let mut outer = Writer::new(&f.modules.join("A.zip"))?;
                for member in [RAW, MATERIALS, ORIGIN] {
                    outer.store(member, &f.root.join(member))?;
                }
                outer.finish()?;
                let error = f.check(None).unwrap_err();
                assert_eq!(error.downcast_ref::<ZipDecode>().unwrap().cause(), cause);
            }
            fs::write(f.root.join("A.lean"), "source")?;
            f.write(row, Some(b"Nat"), false)?;
            f.check(None)?;
            Ok(())
        }

        #[test]
        fn member_stream_preserves_os_error_and_zip_diagnostic() -> Result<()> {
            let f = Fixture::new()?;
            f.write(f.row()?, None, false)?;
            let mut bundle = Bundle::outer(&f.modules.join("A.zip"), "A", true)?;
            let failure = bundle
                .with_member::<()>(MATERIALS, "A", |_| {
                    Err(io::Error::from_raw_os_error(libc::ENOSPC).into())
                })
                .unwrap_err();
            assert_eq!(failure.to_string(), "invalid report ZIP for A");
            let record = failure.downcast_ref::<FileError>().unwrap();
            assert_eq!(record.error.raw_os_error(), Some(libc::ENOSPC));
            assert_eq!(record.path, None);
            Ok(())
        }

        #[test]
        fn trace_then_source_then_bundle() -> Result<()> {
            let f = Fixture::new()?;
            fs::remove_file(f.root.join("A.lean"))?;
            fs::write(f.modules.join("A.zip.hash"), format!("{HASH}\n"))?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "invalid Lake report trace or hash for A"
            );
            fs::write(f.modules.join("A.zip.hash"), HASH)?;
            let error = f.check(None).unwrap_err().to_string();
            assert!(error.starts_with("unsafe report source: "));
            fs::write(f.root.join("A.lean"), "source")?;
            fs::write(f.modules.join("A.zip"), "bad zip")?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "invalid report ZIP for A"
            );
            fs::write(
                f.modules.join("A.zip.trace"),
                br#"{"depHash":"a","depHash":"b"}"#,
            )?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "lean-report-inputs.json: depHash: duplicate JSON field"
            );
            Ok(())
        }

        #[test]
        fn verified_hash_and_projection_are_both_returned() -> Result<()> {
            let f = Fixture::new()?;
            let projection = f.write(f.row()?, None, false)?;
            assert_eq!(f.check(None)?, (HASH.into(), projection));
            f.write(f.row()?, None, true)?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "invalid or incompatible module production origin"
            );
            fs::write(f.root.join("A.lean"), "edited")?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "report differs from the current module or source: A"
            );
            Ok(())
        }

        #[test]
        fn material_is_checked_for_each_declaration_before_source_binding() -> Result<()> {
            let f = Fixture::new()?;
            let mut row = f.row()?;
            let text = b"Nat";
            for key in ["a", "b"] {
                let mut decl = json!({"kind":"def","name":key,"name_key":key,"axioms":[],"include_in_statement":false});
                let (hash, id, _) =
                    inspector_material::identities(&mut &text[..], "A.lean", &decl)?;
                decl["type_sha256"] = hash.into();
                decl["statement_id"] = id.into();
                row["declarations"].as_array_mut().unwrap().push(decl);
            }
            f.write(row.clone(), Some(text), false)?;
            f.check(None)?;
            row["declarations"][1]["statement_id"] = row["declarations"][0]["statement_id"].clone();
            f.write(row, Some(text), false)?;
            fs::write(f.root.join("A.lean"), "changed")?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "material or declaration identity mismatch"
            );
            Ok(())
        }

        #[test]
        fn utility_requires_a_current_claim_and_precedes_origin() -> Result<()> {
            let f = Fixture::new()?;
            let path = f.root.join("C.lean");
            fs::write(&path, "claim")?;
            let hash = format!("sha256:{}", digest(&path)?);
            let mut row = f.row()?;
            row["utility_refutation"] = json!({"claim_gid":"c","claim_source_path":"C.lean",
                "claim_source_sha256":hash,"result_gid":"r","is_closed_negation":false});
            let utility = json!({"resultModule":"A","modulePath":"A.lean","claimGid":"c",
                "claimSourcePath":"C.lean","claimSourceSha256":hash,"resultGid":"r"});
            f.write(row.clone(), None, false)?;
            f.check(Some(&utility))?;
            f.write(row.clone(), None, true)?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "unexpected report utility evidence: A"
            );
            for key in [
                "resultModule",
                "modulePath",
                "claimGid",
                "claimSourcePath",
                "claimSourceSha256",
                "resultGid",
            ] {
                let mut bad = utility.clone();
                bad[key] = json!("different");
                assert_eq!(
                    f.check(Some(&bad)).unwrap_err().to_string(),
                    "report utility differs from its current obligation: A"
                );
            }
            fs::write(&path, "new")?;
            assert_eq!(
                f.check(Some(&utility)).unwrap_err().to_string(),
                "stale or unsafe report utility claim source: A"
            );
            fs::write(&path, "claim")?;
            symlink(&f.root, f.root.join("alias"))?;
            for (path, expected) in [
                (
                    "alias/C.lean",
                    "stale or unsafe report utility claim source: A",
                ),
                ("x/../C.lean", "invalid member path: x/../C.lean"),
            ] {
                let mut bad = utility.clone();
                bad["claimSourcePath"] = json!(path);
                row["utility_refutation"]["claim_source_path"] = json!(path);
                assert_eq!(
                    check_report_utility(&f.root, "A", &row, Path::new("A.lean"), Some(&bad))
                        .unwrap_err()
                        .to_string(),
                    expected
                );
            }
            Ok(())
        }
    }
}
