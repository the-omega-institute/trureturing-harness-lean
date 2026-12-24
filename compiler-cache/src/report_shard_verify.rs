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

// An older directory can belong to the embedded materials. Only classify
// the last record the decoder actually read, never an assumed outer offset.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (disks == 0 && entries > 0 && entries < 65535 && entries == total
        && size >= 46 * (entries as int) && size < 4294967295
        && offset < 4294967295 && offset + size <= end),
))]
fn ordinary_directory(
    disks: u32,
    entries: u16,
    total: u16,
    size: u32,
    offset: u32,
    end: u64,
) -> bool {
    disks == 0
        && entries > 0
        && entries < u16::MAX
        && entries == total
        && size >= 46 * u32::from(entries)
        && size != u32::MAX
        && offset != u32::MAX
        && u64::from(offset) + u64::from(size) <= end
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
        Header(u64),
        Short,
        BadMagic,
    }

    impl Directory {
        fn observe(self, at: u64, bytes: &[u8], end: u64) -> Self {
            if let Self::Header(offset) = self {
                let Some(magic) = offset
                    .checked_sub(at)
                    .and_then(|i| bytes.get(i as usize..))
                    .and_then(|rest| rest.get(..4))
                else {
                    return self;
                };
                return if magic == b"PK\x01\x02" {
                    Self::Done
                } else {
                    Self::BadMagic
                };
            }
            if !matches!(self, Self::Tail) || at + bytes.len() as u64 != end {
                return self;
            }
            // Match the reader's unambiguous no-comment record first. A
            // signature in its fields must not count as a truncated trailer.
            let Some(record) = bytes
                .len()
                .checked_sub(22)
                .map(|i| &bytes[i..])
                .filter(|e| e.starts_with(b"PK\x05\x06") && e.ends_with(&[0, 0]))
            else {
                return if bytes
                    .windows(4)
                    .rposition(|w| w == b"PK\x05\x06")
                    .is_some_and(|i| bytes.len() - i < 22)
                {
                    Self::Short
                } else {
                    Self::Done
                };
            };
            let word = |i| u16::from_le_bytes([record[i], record[i + 1]]);
            let long =
                |i| u32::from_le_bytes([record[i], record[i + 1], record[i + 2], record[i + 3]]);
            let size = long(12);
            if super::ordinary_directory(long(4), word(8), word(10), size, long(16), end - 22) {
                Self::Header(end - 22 - u64::from(size)).observe(at, bytes, end)
            } else {
                Self::Done
            }
        }

        fn cause(self) -> Option<&'static str> {
            match self {
                Self::Short => Some("File is not a zip file"),
                Self::BadMagic => Some("Bad magic number for central directory"),
                _ => None,
            }
        }
    }

    struct ZipInput {
        file: File,
        position: u64,
        end: u64,
        directory: Option<Rc<Cell<Directory>>>,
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
                state.set(state.get().observe(self.position, &buf[..count], self.end));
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
        fn open(file: File, name: &str, paired: bool) -> Result<Self> {
            let directory = paired.then(|| Rc::new(Cell::new(Directory::Tail)));
            let zip = ZipArchive::new(ZipInput {
                file: file.try_clone()?,
                position: 0,
                end: 0,
                directory: directory.clone(),
            });
            // Even a complete older directory cannot repair a broken final
            // record. Keep system and unsupported-format failures separate.
            let cause = directory.and_then(|d| d.take().cause());
            if matches!(&zip, Ok(_) | Err(ZipError::InvalidArchive(_))) {
                if let Some(cause) = cause {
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
            let mut bundle = Self::open(file, name, paired)?;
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
            let materials = Self::open(spool, name, paired)?;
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
    pub(crate) fn provenance(path: &Path, name: &str) -> Result<Value> {
        let mut bundle = Bundle::outer(path, name, false)?;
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
                let mut outer = Writer::new(&self.modules.join("A.zip"))?;
                for key in [RAW, MATERIALS, ORIGIN] {
                    outer.store(key, &self.root.join(key))?;
                }
                outer.finish()?;
                Ok(projection)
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
                Bundle::open(File::open(&path)?, "A", false)?;
                let error = Bundle::open(File::open(&path)?, "A", true).err().unwrap();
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
