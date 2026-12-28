//! Validate a single Report artifact before the shard-wide Lake hash pass.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (module && path && evidence),
))]
fn obligation_present(module: bool, path: bool, evidence: bool) -> bool {
    module && path && evidence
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

#[cfg_attr(verus_keep_ghost, verus_spec(bound => ensures
    bound == (module && path && digest),
))]
fn source_bound(module: bool, path: bool, digest: bool) -> bool {
    module && path && digest
}

enum InvalidExecutable {
    Directory,
    Special,
}

// The two observations come from the open descriptor. Pass that same
// descriptor to the digest reader and preserve its result, including errors.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires regular ==> hash.requires((file,)),
    ensures match result {
        Ok(d) => regular && hash.ensures((file,), d),
        Err(InvalidExecutable::Directory) => !regular && directory,
        Err(InvalidExecutable::Special) => !regular && !directory,
    },
))]
fn hash_executable<T, D, F: FnOnce(T) -> D>(
    file: T,
    regular: bool,
    directory: bool,
    hash: F,
) -> Result<D, InvalidExecutable> {
    if regular {
        Ok(hash(file))
    } else if directory {
        Err(InvalidExecutable::Directory)
    } else {
        Err(InvalidExecutable::Special)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{member_type, obligation_present};
    use crate::inspector_directory::{
        self,
        native::{DirectoryError, Input},
    };
    use crate::policy::lowercase_hex;
    pub(crate) const RAW: &str = "raw-lean-report.json";
    pub(crate) const MATERIALS: &str = "raw-lean-report.json.materials.zip";
    pub(crate) const ORIGIN: &str = "raw-lean-report.json.provenance.json";
    use crate::{inspector_material, inspector_rows};
    use serde_json::Value;
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs::{self, File};
    use std::io::{self, Read, Seek};
    use std::os::unix::fs::{FileExt, OpenOptionsExt};
    use std::path::{Path, PathBuf};
    use zip::{ZipArchive, result::ZipError};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // Keep the original CLI diagnostic while the worker can still recover OS details.
    #[derive(Debug)]
    pub(crate) struct FileError {
        pub error: io::Error,
        pub path: Option<PathBuf>,
        pub target: Option<PathBuf>,
        diagnostic: Option<String>,
    }

    impl FileError {
        pub(crate) fn at(error: io::Error, path: &Path) -> Self {
            Self {
                error,
                path: Some(path.to_owned()),
                target: None,
                diagnostic: None,
            }
        }

        pub(crate) fn stream(error: io::Error, diagnostic: String) -> Self {
            Self {
                error,
                path: None,
                target: None,
                diagnostic: Some(diagnostic),
            }
        }

        pub(crate) fn reading(error: io::Error, path: &Path) -> Self {
            let diagnostic = Some(io_message(&error, path));
            Self {
                diagnostic,
                ..Self::at(error, path)
            }
        }
    }

    impl std::fmt::Display for FileError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match &self.diagnostic {
                Some(message) => f.write_str(message),
                None => std::fmt::Display::fmt(&self.error, f),
            }
        }
    }

    impl std::error::Error for FileError {
        fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
            Some(&self.error)
        }
    }

    pub(crate) fn io_message(error: &io::Error, path: &Path) -> String {
        match error.raw_os_error() {
            Some(_) => format!("{}: '{}'", io_detail(error), path.display()),
            None => error.to_string(),
        }
    }

    pub(crate) fn io_detail(error: &io::Error) -> String {
        match error.raw_os_error() {
            Some(n) => {
                let s = error.to_string();
                let reason = s.split(" (os error ").next().unwrap_or(&s);
                format!("[Errno {n}] {reason}")
            }
            None => error.to_string(),
        }
    }

    pub(crate) fn read_json(bytes: &[u8]) -> Result<Value> {
        crate::unique_json::decode(bytes).map_err(|error| {
            let message = error.to_string();
            if let Some((field, _)) = message.rsplit_once(": duplicate JSON field at line ") {
                return format!("duplicate JSON field: {field}").into();
            }
            if let Some((_, position)) = message.split_once("EOF while parsing an object at line ") {
                if let Some((line, column)) = position.split_once(" column ") {
                    if let Ok(column) = column.parse::<usize>() {
                        return format!("Expecting property name enclosed in double quotes: line {line} column {} (char {})",column+1,bytes.len()).into();
                    }
                }
            }
            error
        })
    }

    pub(crate) fn digest(path: &Path) -> Result<String> {
        let file = File::open(path).map_err(|e| FileError::reading(e, path))?;
        crate::observer_io::digest(file)
    }

    pub(crate) fn executable_digest(path: &Path) -> Result<String> {
        // Follow the installed symlink, but never wait for a FIFO writer.
        let file = File::options()
            .read(true)
            .custom_flags(libc::O_NONBLOCK)
            .open(path)
            .map_err(|e| FileError::reading(e, path))?;
        let kind = file
            .metadata()
            .map_err(|e| FileError::reading(e, path))?
            .file_type();
        match super::hash_executable(
            file,
            kind.is_file(),
            kind.is_dir(),
            crate::observer_io::digest,
        ) {
            Ok(result) => result,
            Err(super::InvalidExecutable::Directory) => {
                Err(io::Error::from_raw_os_error(libc::EISDIR).into())
            }
            Err(super::InvalidExecutable::Special) => {
                Err(format!("expected regular Inspector executable: {}", path.display()).into())
            }
        }
    }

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
                if lowercase_hex(hash.as_bytes(), 16)
                    && lowercase_hex(dep.as_bytes(), 16)
                    && read(&directory.join(format!("{name}.zip.hash")))? == hash.as_bytes() =>
            {
                return Ok(hash.to_owned());
            }
            _ => {}
        }
        Err(format!("invalid Lake report trace or hash for {name}").into())
    }

    fn safe_file(root: &Path, relative: &Path) -> bool {
        if !relative
            .components()
            .all(|c| matches!(c, std::path::Component::Normal(_)))
        {
            return false;
        }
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
        if !obligation_present(module, path, !evidence.is_null())
            || !inspector_rows::utility_matches(utility, evidence)
                .map_err(|key| format!("'{key}'"))?
        {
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

    struct Bundle {
        file: File,
        zip: ZipArchive<Input<File>>,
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
        fn open(file: File, name: &str, outer: bool) -> Result<Self> {
            let zip = inspector_directory::open(file.try_clone()?, outer).map_err(
                |error| -> Failure {
                    if let Some(fault) = error.downcast_ref::<DirectoryError>() {
                        let cause = match fault {
                            DirectoryError::Count | DirectoryError::Duplicate => {
                                return if outer {
                                    "invalid native artifact members".into()
                                } else {
                                    "duplicate, missing, or unreferenced material".into()
                                };
                            }
                            DirectoryError::MissingFooter => "File is not a zip file",
                            DirectoryError::Split => {
                                "zipfiles that span multiple disks are not supported"
                            }
                            DirectoryError::Locator => {
                                "Corrupt zip64 end of central directory locator"
                            }
                            DirectoryError::MissingRecord => {
                                "Zip64 end of central directory record not found"
                            }
                            DirectoryError::Record => {
                                "Corrupt zip64 end of central directory record"
                            }
                            DirectoryError::Offset => "Bad offset for central directory",
                            DirectoryError::Truncated => "Truncated central directory",
                            DirectoryError::Signature => "Bad magic number for central directory",
                            DirectoryError::Inconsistent => {
                                return format!("invalid report ZIP for {name}").into();
                            }
                        };
                        return ZipDecode::diagnostic(name, cause);
                    }
                    if let Some(ZipError::InvalidArchive(reason)) = error.downcast_ref::<ZipError>()
                    {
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
                    if error.is::<io::Error>() {
                        return error;
                    }
                    format!("invalid report ZIP for {name}").into()
                },
            )?;
            Ok(Self { file, zip })
        }

        fn check_type(&mut self, key: &str, outer: bool, name: &str) -> Result<()> {
            // The reader checks every central entry before opening
            // any local header. A later header must not mask an earlier CRC.

            let index = self
                .zip
                .index_for_name_raw(key.as_bytes())
                .ok_or_else(|| format!("invalid report ZIP for {name}"))?;
            let entry = self
                .zip
                .by_index_data(index)
                .map_err(|e| ZipDecode::member(name, e))?;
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

        fn outer(path: &Path, name: &str) -> Result<Self> {
            let file = File::open(path).map_err(|e| FileError::reading(e, path))?;
            let mut bundle = Self::open(file, name, true)?;
            let expected = [RAW, MATERIALS, ORIGIN];
            if bundle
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

        fn unpack(path: &Path, name: &str) -> Result<(Vec<u8>, Self, Vec<u8>)> {
            let mut bundle = Self::outer(path, name)?;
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
            let materials = Self::open(spool, name, false)?;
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

    use inspector_rows::OriginError;

    pub(crate) fn check_materials(path: &Path, name: &str, row: &Value) -> Result<()> {
        Bundle::open(File::open(path)?, name, false)?.materials(name, row)
    }

    pub(crate) fn projection(path: &Path, name: &str) -> Result<Value> {
        let value = read_json(&read(path)?)?;
        inspector_rows::check_projection(&value, &Value::String(name.to_owned()), true)
            .map_err(|e| origin_error(name, e))?;
        Ok(value)
    }

    fn origin_error(name: &str, error: OriginError) -> Box<dyn std::error::Error> {
        match error {
            OriginError::Fields => "module production origin has unexpected fields".into(),
            OriginError::ProjectionFields => "judge input projection has unexpected fields".into(),
            OriginError::Projection => {
                format!("contract.discovery:invalid_projection:{name}").into()
            }
            OriginError::EntryFields => "judge input projection entry has unexpected fields".into(),
            OriginError::Entry => {
                format!("contract.discovery:invalid_projection_entry:{name}").into()
            }
            OriginError::Binding => "invalid or incompatible module production origin".into(),
        }
    }

    pub(crate) fn origin_projection(raw: &[u8], origin: &[u8], row: &Value) -> Result<Value> {
        let mut record = read_json(origin)?;
        let name = row["module"]
            .as_str()
            .ok_or("invalid or duplicate module/source binding")?;
        if let Err(error) = inspector_rows::check_origin(&record, &row["module"], raw) {
            return Err(origin_error(name, error));
        }
        Ok(record["input_projection"].take())
    }

    // Translate the shared single-row reader's coarse errors at this boundary.
    // The publication reader checks unused materials before the row count.
    fn report_error(
        raw: &[u8],
        empty_zip: bool,
        name: &str,
        error: Box<dyn std::error::Error>,
    ) -> Box<dyn std::error::Error> {
        if let Some(reason) = error.downcast_ref::<inspector_rows::InvalidModule>() {
            return reason.publisher.into();
        }
        let message = error.to_string();
        if let Ok(document) = read_json(raw) {
            if document["schema"] != "stratalint-raw-lean-report-v4"
                || !document["modules"].is_array()
            {
                return "invalid raw report schema".into();
            }
            if message == "expected one canonical report module"
                && document["modules"].as_array().is_some_and(|m| m.len() != 1)
            {
                if !empty_zip && document["modules"].as_array().is_some_and(Vec::is_empty) {
                    return "duplicate, missing, or unreferenced material".into();
                }
                return format!("report differs from the current module or source: {name}").into();
            }
            // A decodable but noncanonical record must report an invalid
            // declaration before the final byte comparison, as the writer does.
            if error.is::<inspector_rows::Noncanonical>() {
                if let Some([row]) = document["modules"].as_array().map(Vec::as_slice) {
                    if let Err(reason) = inspector_rows::check_module(row) {
                        return reason.into();
                    }
                    return "noncanonical raw report bytes".into();
                }
            }
        }
        if message == "expected one canonical report module" {
            return "noncanonical raw report bytes".into();
        }
        error
    }

    /// The returned projection is bound to the same ZIP as the Lake hash.
    pub(crate) fn verify_report(
        root: &Path,
        build: &Path,
        name: &str,
        source: &Path,
        utility: Option<&Value>,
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
            Bundle::unpack(&directory.join(format!("{name}.zip")), name)?;
        let mismatch = || format!("report differs from the current module or source: {name}");
        let (row, _) = inspector_rows::validated_row(&raw)
            .map_err(|e| report_error(&raw, materials.zip.is_empty(), name, e))?;
        materials.materials(name, &row)?;
        let module_matches = row["module"] == name;
        let path_matches = row["source_path"].as_str() == source.to_str();
        let digest_matches = module_matches
            && path_matches
            && row["source_sha256"] == format!("sha256:{}", digest(&path)?);
        if !super::source_bound(module_matches, path_matches, digest_matches) {
            return Err(mismatch().into());
        }
        check_report_utility(root, name, &row, &source, utility)?;
        Ok((hash, origin_projection(&raw, &origin, &row)?))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::inspector_origin;
        use crate::inspector_zip::archive;
        use rawzip::CompressionMethod;
        use serde_json::json;
        use std::os::unix::fs::symlink;

        const HASH: &str = "0123456789abcdef";

        fn canonical(value: &Value) -> Vec<u8> {
            inspector_rows::canonical_bytes(&mut value.clone(), &[]).unwrap()
        }

        // The raw ZIP writer permits duplicate names for membership rejection cases.
        fn store(path: &Path, files: &[(&str, &Path)]) -> Result<()> {
            let data = files
                .iter()
                .map(|(_, p)| fs::read(p))
                .collect::<io::Result<Vec<_>>>()?;
            let entries = files
                .iter()
                .zip(&data)
                .map(|((name, _), bytes)| (*name, bytes.as_slice()))
                .collect::<Vec<_>>();
            fs::write(path, archive(&entries, CompressionMethod::STORE))?;
            Ok(())
        }

        const NAT: &str = "e55faed5b4486ab2dd4cab41cdc938f428d284ca381ece5737538605ac805b34";
        const A: &str = "8f474a040c22efe3b87f08c1e34f1c8d44dd7c9689e67f39640f0053b6da30e3";
        const B: &str = "f7a0fdf8719a408a2c4bc77f280702c8d0ee2d6eb5786c9ad6e0f69c66ef83f5";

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
                verify_report(&self.root, &self.root, "A", Path::new("A.lean"), utility)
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
                let key = format!("sha256/{NAT}");
                let items = material.map(|bytes| (key.as_str(), bytes));
                fs::write(
                    self.root.join(MATERIALS),
                    archive(items.as_slice(), CompressionMethod::DEFLATE),
                )?;
                self.pack()?;
                Ok(projection)
            }

            fn pack(&self) -> Result<()> {
                self.bundle(&self.modules.join("A.zip"), &[RAW, MATERIALS, ORIGIN])
            }

            fn bundle(&self, path: &Path, members: &[&str]) -> Result<()> {
                let files = members
                    .iter()
                    .map(|name| (*name, self.root.join(name)))
                    .collect::<Vec<_>>();
                let files = files
                    .iter()
                    .map(|(n, p)| (*n, p.as_path()))
                    .collect::<Vec<_>>();
                store(path, &files)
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
            f.pack()?;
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
        fn directory_uses_the_members_even_if_the_footer_count_is_stale() -> Result<()> {
            let f = Fixture::new()?;
            f.write(f.row()?, None, false)?;
            let path = f.modules.join("A.zip");
            let good = fs::read(&path)?;
            let expected = f.check(None)?;
            for count in [2, 4] {
                let mut bytes = good.clone();
                set_count(&mut bytes, count);
                fs::write(&path, &bytes)?;
                assert_eq!(f.check(None)?, expected);
                assert_eq!(fs::read(&path)?, bytes);
            }
            fs::write(path, good)?;
            assert_eq!(f.check(None)?, expected);
            Ok(())
        }

        #[test]
        fn directory_rejects_unlisted_and_duplicate_central_entries() -> Result<()> {
            let f = Fixture::new()?;
            f.write(f.row()?, None, false)?;
            let path = f.modules.join("A.zip");
            for hidden in [RAW, "extra"] {
                let row = f.root.join(RAW);
                store(
                    &path,
                    &[RAW, MATERIALS, ORIGIN, hidden].map(|k| (k, row.as_path())),
                )?;
                let mut bytes = fs::read(&path)?;
                set_count(&mut bytes, 3);
                fs::write(&path, &bytes)?;
                let e = Bundle::outer(&path, "A").err().expect("extra member");
                assert_eq!(e.to_string(), "invalid native artifact members");
                assert_eq!(fs::read(&path)?, bytes);
            }
            Ok(())
        }

        #[test]
        fn directory_checks_the_actual_set_even_with_a_disk_field_or_comment() -> Result<()> {
            let f = Fixture::new()?;
            let path = f.modules.join("A.zip");
            f.write(f.row()?, None, false)?;
            let original = fs::read(&path)?;
            let expected = f.check(None)?;
            for n in [2, 3, 4] {
                f.bundle(&path, &[RAW, MATERIALS, ORIGIN, RAW][..n])?;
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
        fn directory_keeps_truncation_and_offset_errors_distinct() -> Result<()> {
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
            f.bundle(&f.modules.join("A.zip"), &[RAW, RAW, ORIGIN])?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "invalid native artifact members"
            );
            f.write(f.row()?, None, false)?;
            store(
                &f.root.join(MATERIALS),
                &[("duplicate", f.root.join(RAW).as_path()); 2],
            )?;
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
                let error = Bundle::unpack(&path, "A").err().unwrap();
                let actual = error.downcast_ref::<ZipDecode>().map(ZipDecode::cause);
                assert_eq!(actual, cause);
                assert_eq!(
                    error.to_string(),
                    if actual.is_some() {
                        "invalid report ZIP for A"
                    } else {
                        "invalid native artifact members"
                    }
                );
            }
            fs::write(path, data)?;
            f.check(None)?;
            Ok(())
        }

        #[test]
        fn partial_trailer_after_a_valid_directory_is_rejected() -> Result<()> {
            let f = Fixture::new()?;
            f.write(f.row()?, None, false)?;
            for path in [f.modules.join("A.zip"), f.root.join(MATERIALS)] {
                let original = fs::read(&path)?;
                let mut bytes = original.clone();
                bytes.extend_from_slice(b"PK\x05\x06");
                fs::write(&path, bytes)?;
                let error = Bundle::open(File::open(&path)?, "A", false).err().unwrap();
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
            let key = format!("sha256/{NAT}");
            decl["type_sha256"] = json!(format!("sha256:{NAT}"));
            decl["statement_id"] = json!(format!("sha256:{A}"));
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
                f.pack()?;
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
            let mut bundle = Bundle::outer(&f.modules.join("A.zip"), "A")?;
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
        fn report_binding_errors_stay_distinct() -> Result<()> {
            let f = Fixture::new()?;
            let row = f.row()?;
            f.write(row.clone(), None, false)?;
            let wrong_count =
                canonical(&json!({"modules":[], "schema":"stratalint-raw-lean-report-v4"}));
            fs::write(f.root.join(RAW), wrong_count)?;
            f.pack()?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "report differs from the current module or source: A"
            );
            f.write(row.clone(), Some(b"Nat"), false)?;
            fs::write(
                f.root.join(RAW),
                canonical(&json!({"modules":[], "schema":"stratalint-raw-lean-report-v4"})),
            )?;
            f.pack()?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "duplicate, missing, or unreferenced material"
            );
            f.write(row.clone(), None, false)?;
            fs::write(
                f.root.join(RAW),
                json!({"modules":[row],"schema":"stratalint-raw-lean-report-v4"}).to_string(),
            )?;
            f.pack()?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "noncanonical raw report bytes"
            );
            assert!(!safe_file(&f.root, &f.root.join("A.lean")));
            assert!(!safe_file(&f.root, Path::new("../A.lean")));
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
        fn noncanonical_template_bytes_do_not_mask_declaration_errors() -> Result<()> {
            let f = Fixture::new()?;
            let mut row = f.row()?;
            row["information_templates"] =
                json!({"schema_version":1,"inventory":[],"registered":[],"records":[]});
            let raw = f.root.join(RAW);
            for (decls, reason) in [
                (json!([]), "noncanonical raw report bytes"),
                (json!([{}]), "declaration has unexpected fields"),
            ] {
                row["declarations"] = decls;
                f.write(row.clone(), None, false)?;
                let text = fs::read_to_string(&raw)?;
                for (before, after) in [
                    (r#""inventory": []"#, r#""inventory":  []"#),
                    (r#""inventory": []"#, r#""inventory": [ ]"#),
                    (r#""inventory": []"#, r#""inventory" : []"#),
                    (r#""inventory": []"#, r#""inventory": [1,  2]"#),
                    (r#""inventory": []"#, r#""inventory": [{"b": 1, "a": 2}]"#),
                    (
                        r#""information_templates":"#,
                        r#""information_templates" :"#,
                    ),
                ] {
                    let spaced = text.replacen(before, after, 1);
                    assert_ne!(text, spaced);
                    fs::write(&raw, spaced)?;
                    f.pack()?;
                    assert_eq!(f.check(None).unwrap_err().to_string(), reason, "{after}");
                }
                let mut plain = row.clone();
                plain
                    .as_object_mut()
                    .unwrap()
                    .remove("information_templates");
                f.write(plain, None, false)?;
                let plain_text = fs::read_to_string(&raw)?;
                fs::write(&raw, plain_text.trim_end())?;
                f.pack()?;
                assert_eq!(f.check(None).unwrap_err().to_string(), reason);
            }
            row["declarations"] = json!([{}]);
            row["information_templates"]["schema_version"] = json!(0);
            f.write(row, None, false)?;
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "Inspector declared-template evidence is malformed"
            );
            Ok(())
        }

        #[test]
        fn misplaced_numeric_tokens_do_not_change_declaration_diagnostics() -> Result<()> {
            let f = Fixture::new()?;
            let raw = f.root.join(RAW);
            let mut row = f.row()?;
            row["declarations"] = json!([{}]);
            row["information_templates"] =
                json!({"schema_version":1,"inventory":[],"registered":["2.5"],"records":[]});
            f.write(row, None, false)?;
            let text = fs::read_to_string(&raw)?;
            // Shift the string token to the canonical schema_version offset.
            // The encoder may inspect it but must not mutate the decoded row.
            let version =
                text.find(r#""schema_version": 1"#).unwrap() + r#""schema_version": "#.len();
            let padding = version - text.find("2.5").unwrap();
            let input = format!("{}{text}", " ".repeat(padding));
            assert_eq!(&input[version..version + 3], "2.5");
            fs::write(&raw, &input)?;
            f.pack()?;
            assert_eq!(
                inspector_origin::source_row(input.as_bytes(), b"{}")
                    .unwrap_err()
                    .to_string(),
                "expected one canonical report module"
            );
            assert_eq!(
                f.check(None).unwrap_err().to_string(),
                "declaration has unexpected fields"
            );
            Ok(())
        }

        #[test]
        fn noncanonical_row_reuses_the_projected_declarations() -> Result<()> {
            // A second decode of the full document would exceed the JSON
            // recursion limit. The template was already validated iteratively.
            let f = Fixture::new()?;
            let raw = f.root.join(RAW);
            let mut row = f.row()?;
            row["declarations"] = json!([{}]);
            row["information_templates"] =
                json!({"schema_version":1,"inventory":[42],"registered":[],"records":[]});
            f.write(row, None, false)?;
            let text = fs::read_to_string(&raw)?;
            let nested = format!("{}1{}", "[".repeat(130), "]".repeat(130));
            let deep = text.replacen("[42]", &nested, 1);
            assert!(deep.contains(&nested));
            assert!(deep.contains("[{}]"));
            for (input, reader) in [
                (
                    deep.trim_end().to_owned(),
                    "expected one canonical report module",
                ),
                (
                    deep.replace("[{}]", "[{},  1]"),
                    "noncanonical report number",
                ),
                (
                    deep.replace("[{}]", r#"[{}, {"x": -0}]"#),
                    "noncanonical report number",
                ),
            ] {
                fs::write(&raw, &input)?;
                f.pack()?;
                assert_eq!(
                    inspector_origin::source_row(input.as_bytes(), b"{}")
                        .unwrap_err()
                        .to_string(),
                    reader
                );
                assert_eq!(
                    f.check(None).unwrap_err().to_string(),
                    "declaration has unexpected fields"
                );
            }
            Ok(())
        }

        #[test]
        fn declaration_errors_stop_at_the_first_bad_field_or_key() -> Result<()> {
            let f = Fixture::new()?;
            let a = json!({"kind":"def","name":"a","name_key":"a","axioms":[],
                "include_in_statement":false, "type_sha256":format!("sha256:{NAT}"),
                "statement_id":format!("sha256:{A}")});
            let mut kind = a.clone();
            kind["kind"] = json!("other");
            let mut axioms = a.clone();
            axioms["axioms"] = json!(["z", "a"]);
            let mut later = a.clone();
            later["name_key"] = json!("b");
            let invalid = "invalid or duplicate declaration";
            let fields = "declaration has unexpected fields";
            let order = "axioms must be sorted and unique strings";
            for (declarations, message) in [
                (json!([kind, {}]), invalid),
                (json!([{}, kind]), fields),
                (json!([a, a, {}]), invalid),
                (json!([a, axioms]), invalid),
                (json!([later, axioms]), invalid),
                (json!([axioms, {}]), order),
            ] {
                let mut row = f.row()?;
                row["declarations"] = declarations;
                f.write(row, Some(b"Nat"), false)?;
                assert_eq!(f.check(None).unwrap_err().to_string(), message);
            }
            let mut row = f.row()?;
            row["declarations"] = json!([a]);
            f.write(row, Some(b"Nat"), false)?;
            f.check(None)?;
            Ok(())
        }

        #[test]
        fn material_is_checked_for_each_declaration_before_source_binding() -> Result<()> {
            let f = Fixture::new()?;
            let mut row = f.row()?;
            let text = b"Nat";
            for key in ["a", "b"] {
                let mut decl = json!({"kind":"def","name":key,"name_key":key,"axioms":[],"include_in_statement":false});
                decl["type_sha256"] = json!(format!("sha256:{NAT}"));
                decl["statement_id"] = json!(format!("sha256:{}", if key == "a" { A } else { B }));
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
        fn origin_rejects_unexpected_fields_before_a_malformed_projection() {
            let error =
                origin_projection(b"", br#"{"input_projection":{}}"#, &json!({"module":"A"}))
                    .unwrap_err();
            assert_eq!(
                error.to_string(),
                "module production origin has unexpected fields"
            );
        }

        #[test]
        fn origin_rejects_duplicate_fields_with_the_worker_diagnostic() {
            let duplicate = br#"{"module":"A","m\u006fdule":"B"}"#;
            let error = origin_projection(b"", duplicate, &json!({})).unwrap_err();
            assert_eq!(error.to_string(), "duplicate JSON field: module");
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
