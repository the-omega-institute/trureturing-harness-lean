//! Current snapshot inventory for a historical Meta/tools-release.json pin.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (kind == 0 || kind == 48) && tools && valid && length <= 2147483647,
))]
fn admissible(kind: u8, tools: bool, valid: bool, length: u64) -> bool {
    (kind == 0 || kind == 48) && tools && valid && length <= 2147483647
}

#[cfg_attr(verus_keep_ghost, verus_spec(exec => ensures
    exec <==> (mode & 64u32) != 0,
))]
fn executable(mode: u32) -> bool {
    mode & 0o100 != 0
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::{ProducerFailure, files, producer};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{admissible, executable};
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;
    use std::fs::{self, File};
    use std::io::{self, BufRead, BufReader, Read, Seek};
    use std::path::Path;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const PIN: &str = "Meta/tools-release.json";
    const COMPRESSION: &str =
        "The archive entry was compressed using an unsupported compression method.";
    const END: &str = "Unable to read beyond the end of the stream.";

    #[derive(Debug)]
    pub(crate) struct ProducerFailure(String);

    impl std::fmt::Display for ProducerFailure {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(&self.0)
        }
    }

    impl std::error::Error for ProducerFailure {}

    pub(crate) fn producer(message: impl Into<String>) -> Box<dyn std::error::Error> {
        Box::new(ProducerFailure(message.into()))
    }

    fn wrong_type(expected: &str, value: &Value) -> Box<dyn std::error::Error> {
        let actual = match value {
            Value::Null => "Null",
            Value::Bool(true) => "True",
            Value::Bool(false) => "False",
            Value::String(_) => "String",
            Value::Number(_) => "Number",
            Value::Object(_) => "Object",
            Value::Array(_) => "Array",
        };
        producer(format!(
            "The requested operation requires an element of type '{expected}', but the target element has type '{actual}'."
        ))
    }

    fn parse_pin(bytes: &[u8]) -> Result<String> {
        let document: Value = serde_json::from_slice(bytes).map_err(|error| {
            if error.is_eof() {
                let line = bytes.iter().filter(|&&b| b == b'\n').count();
                let column = bytes.rsplit(|&b| b == b'\n').next().unwrap_or_default().len();
                let message = if bytes.iter().all(u8::is_ascii_whitespace) {
                    "The input does not contain any JSON tokens. Expected the input to start with a valid JSON token, when isFinalBlock is true."
                } else {
                    "Expected depth to be zero at the end of the JSON payload. There is an open JSON object or array that should be closed."
                };
                producer(format!("{message} LineNumber: {line} | BytePositionInLine: {column}."))
            } else {
                producer(error.to_string())
            }
        })?;
        let value = document
            .as_object()
            .ok_or_else(|| wrong_type("Object", &document))?
            .get("sha256")
            .ok_or_else(|| producer("The given key was not present in the dictionary."))?;
        if !value.is_string() && !value.is_null() {
            return Err(wrong_type("String", value));
        }
        let digest = value
            .as_str()
            .filter(|s| s.len() == 64 && s.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')))
            .ok_or_else(|| producer("invalid SHA-256 in Meta/tools-release.json"))?;
        Ok(digest.to_owned())
    }

    pub(crate) fn files() -> Result<BTreeMap<String, bool>> {
        current(&std::env::current_dir()?)
    }

    fn current(root: &Path) -> Result<BTreeMap<String, bool>> {
        let pin = root.join(PIN);
        if !pin.is_file() {
            return Ok(BTreeMap::new());
        }
        let digest = parse_pin(&fs::read(pin)?)?;
        let path = root
            .join("build/tools-releases")
            .join(format!("{digest}.tar.gz"));
        read(&path, &digest)
    }

    fn read(path: &Path, digest: &str) -> Result<BTreeMap<String, bool>> {
        let mut file = File::open(path).map_err(|e| {
            if matches!(
                e.kind(),
                io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
            ) && !path.parent().is_some_and(Path::is_dir)
            {
                format!("Could not find a part of the path '{}'.", path.display())
            } else if e.kind() == io::ErrorKind::NotFound {
                format!("Could not find file '{}'.", path.display())
            } else {
                format!("{}: {e}", path.display())
            }
        })?;
        let mut hash = Sha256::new();
        io::copy(&mut file, &mut hash)?;
        if format!("{:x}", hash.finalize()) != digest {
            return Err(producer(format!(
                "tools release digest mismatch: {}",
                path.display()
            )));
        }
        file.rewind()?;
        let mut reader = BufReader::new(file);
        let prefix = reader.fill_buf()?;
        if prefix.len() >= 2 && !prefix.starts_with(&[0x1f, 0x8b]) {
            return Err(producer(COMPRESSION));
        }
        inventory(flate2::bufread::MultiGzDecoder::new(reader)).map_err(|e| producer(e.to_string()))
    }

    fn valid_path(name: &str) -> bool {
        !name.contains(['\\', '\0']) && name.split('/').all(|part| !matches!(part, "" | "." | ".."))
    }

    fn skip(input: &mut impl Read, length: u64) -> Result<()> {
        if io::copy(&mut input.take(length), &mut io::sink())? != length {
            return Err(END.into());
        }
        Ok(())
    }

    // TarReader requires an end block and accepts a numeric checksum without
    // recomputing it. The digest above authenticates the entire compressed file.
    fn inventory(mut input: impl Read) -> Result<BTreeMap<String, bool>> {
        let mut files = BTreeMap::new();
        let mut path = None;
        let mut size = None;
        loop {
            let mut header = tar::Header::new_old();
            input
                .read_exact(header.as_mut_bytes())
                .map_err(|e| match e.kind() {
                    io::ErrorKind::UnexpectedEof => END.to_owned(),
                    io::ErrorKind::InvalidInput | io::ErrorKind::InvalidData => {
                        COMPRESSION.to_owned()
                    }
                    _ => e.to_string(),
                })?;
            if header.as_bytes().iter().all(|&b| b == 0) {
                break;
            }
            // TarReader treats blank octal fields as zero.
            for range in [100..108, 108..116, 116..124, 124..136, 136..148] {
                let field = &mut header.as_mut_bytes()[range];
                if field.iter().all(|&byte| byte == 0 || byte == b' ') {
                    field[0] = b'0';
                }
            }
            header.cksum().map_err(|_| "Unable to parse number.")?;
            header.uid().map_err(|_| "Unable to parse number.")?;
            header.gid().map_err(|_| "Unable to parse number.")?;
            header.mtime().map_err(|_| "Unable to parse number.")?;
            let raw = header.as_bytes();
            if &raw[257..263] == b"ustar\0" && &raw[263..265] != b"00" {
                let name = String::from_utf8_lossy(&header.path_bytes()).into_owned();
                return Err(format!("A POSIX format was expected (Ustar or PAX), but could not be reliably determined for entry '{name}'.").into());
            }
            let kind = header.entry_type().as_byte();
            let mode = header.mode().map_err(|_| "Unable to parse number.")?;
            let mut length = header.entry_size().map_err(|_| "Unable to parse number.")?;
            if matches!(kind, b'x' | b'L' | b'K') {
                let mut data = Vec::new();
                let count = input.by_ref().take(length).read_to_end(&mut data)?;
                if count as u64 != length {
                    return Err(END.into());
                }
                if kind == b'L' {
                    path = Some(
                        String::from_utf8_lossy(&data)
                            .trim_end_matches('\0')
                            .to_owned(),
                    );
                } else if kind == b'x' {
                    for field in tar::PaxExtensions::new(&data) {
                        let field = field?;
                        match field.key_bytes() {
                            b"path" => {
                                path =
                                    Some(String::from_utf8_lossy(field.value_bytes()).into_owned())
                            }
                            b"size" => size = Some(field.value()?.parse::<u64>()?),
                            _ => {}
                        }
                    }
                }
            } else {
                let name = path
                    .take()
                    .unwrap_or_else(|| String::from_utf8_lossy(&header.path_bytes()).into_owned());
                length = size.take().unwrap_or(length);
                if kind != b'5' {
                    if !admissible(kind, name.starts_with("tools/"), valid_path(&name), length) {
                        return Err(format!("invalid tools release member: {name}").into());
                    }
                    if files.contains_key(&name) {
                        return Err(format!(
                            "An item with the same key has already been added. Key: {name}"
                        )
                        .into());
                    }
                    files.insert(name, executable(mode));
                }
                skip(&mut input, length)?;
            }
            skip(&mut input, (512 - length % 512) % 512)?;
        }
        if files.is_empty() {
            return Err("empty tools release".into());
        }
        Ok(files)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use flate2::{Compression, read::MultiGzDecoder, write::GzEncoder};
        use std::path::PathBuf;

        struct Fixture(PathBuf);

        impl Fixture {
            fn new() -> Result<Self> {
                let root = std::env::temp_dir().join(format!("inspector-{}", uuid::Uuid::new_v4()));
                fs::create_dir(&root)?;
                fs::create_dir(root.join("Meta"))?;
                Ok(Self(root))
            }

            fn pin(&self, bytes: &[u8]) -> Result<PathBuf> {
                let digest = format!("{:x}", Sha256::digest(bytes));
                fs::write(
                    self.0.join(PIN),
                    serde_json::json!({"sha256":digest}).to_string(),
                )?;
                Ok(self
                    .0
                    .join("build/tools-releases")
                    .join(format!("{digest}.tar.gz")))
            }

            fn failure(&self, is_producer: bool) -> String {
                let error = current(&self.0).unwrap_err();
                assert_eq!(error.is::<ProducerFailure>(), is_producer, "{error}");
                error.to_string()
            }
        }

        impl Drop for Fixture {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }

        #[test]
        fn absent_pin_and_distinct_missing_archive_errors() -> Result<()> {
            let root = Fixture::new()?;
            assert!(current(&root.0)?.is_empty());
            let path = root.pin(b"bad")?;
            assert_eq!(
                root.failure(false),
                format!("Could not find a part of the path '{}'.", path.display())
            );
            fs::create_dir_all(path.parent().unwrap())?;
            assert_eq!(
                root.failure(false),
                format!("Could not find file '{}'.", path.display())
            );
            fs::write(&path, b"wrong")?;
            assert_eq!(
                root.failure(true),
                format!("tools release digest mismatch: {}", path.display())
            );
            fs::write(&path, b"bad")?;
            assert_eq!(
                root.failure(true),
                "The archive entry was compressed using an unsupported compression method."
            );
            Ok(())
        }

        #[test]
        fn malformed_pin_is_a_producer_failure_without_a_prefix() -> Result<()> {
            let root = Fixture::new()?;
            for (json, message) in [
                (
                    "{",
                    "Expected depth to be zero at the end of the JSON payload. There is an open JSON object or array that should be closed. LineNumber: 0 | BytePositionInLine: 1.",
                ),
                ("{}", "The given key was not present in the dictionary."),
                (
                    r#"{"sha256":"bad"}"#,
                    "invalid SHA-256 in Meta/tools-release.json",
                ),
            ] {
                fs::write(root.0.join(PIN), json)?;
                assert_eq!(root.failure(true), message);
            }
            Ok(())
        }

        fn archive(entries: &[(&str, u32, u8)]) -> Result<Vec<u8>> {
            let mut tar = tar::Builder::new(GzEncoder::new(Vec::new(), Compression::fast()));
            for &(name, mode, kind) in entries {
                let mut h = tar::Header::new_ustar();
                h.set_path(name)?;
                h.set_mode(mode);
                h.set_size(0);
                h.as_mut_bytes()[156] = kind;
                h.set_cksum();
                tar.append(&h, io::empty())?;
            }
            Ok(tar.into_inner()?.finish()?)
        }

        #[test]
        fn only_user_execute_sets_the_mode_and_directories_are_skipped() -> Result<()> {
            let root = Fixture::new()?;
            let bytes = archive(&[
                ("outside", 0o755, b'5'),
                ("tools/run", 0o100, 0),
                ("tools/Run", 0o011, b'0'),
            ])?;
            let path = root.pin(&bytes)?;
            fs::create_dir_all(path.parent().unwrap())?;
            fs::write(path, bytes)?;
            assert_eq!(
                current(&root.0)?,
                BTreeMap::from([("tools/run".into(), true), ("tools/Run".into(), false)])
            );
            Ok(())
        }

        #[test]
        fn invalid_inventory_never_returns_a_partial_map() -> Result<()> {
            let root = Fixture::new()?;
            let file = ("tools/file", 0o644, b'0');
            for rows in [
                vec![],
                vec![file, file],
                vec![file, ("src/x", 0, b'0')],
                vec![file, ("tools/link", 0, b'2')],
                vec![file, ("tools/pipe", 0, b'6')],
            ] {
                let bytes = archive(&rows)?;
                let path = root.pin(&bytes)?;
                fs::create_dir_all(path.parent().unwrap())?;
                fs::write(path, bytes)?;
                root.failure(true);
            }
            for path in [
                "tools//x",
                "tools/./x",
                "tools/../x",
                "tools/x/",
                "tools/a\\b",
            ] {
                assert!(!valid_path(path));
            }
            let mut raw = Vec::new();
            MultiGzDecoder::new(&archive(&[file])?[..]).read_to_end(&mut raw)?;
            assert!(inventory(&raw[..512]).is_err());
            Ok(())
        }
    }
}
