//! Observe the checkout used by actions-shard-identity under the original shared guard.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (protected && writes && ((push && writer_ref) || validated_dispatch))
))]
fn resume_allowed(
    protected: bool,
    writes: bool,
    push: bool,
    writer_ref: bool,
    validated_dispatch: bool,
) -> bool {
    protected && writes && ((push && writer_ref) || validated_dispatch)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (protected && integration && ((push && (release || eviction))
        || (release && validated_dispatch && workflow)))
))]
fn verification_allowed(
    protected: bool,
    integration: bool,
    push: bool,
    release: bool,
    eviction: bool,
    validated_dispatch: bool,
    workflow: bool,
) -> bool {
    protected
        && integration
        && ((push && (release || eviction)) || (release && validated_dispatch && workflow))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == ((!tag && !producer) || (tag && producer && validated_dispatch && valid))
))]
fn seed_allowed(tag: bool, producer: bool, validated_dispatch: bool, valid: bool) -> bool {
    (!tag && !producer) || (tag && producer && validated_dispatch && valid)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{resume_allowed, seed_allowed, verification_allowed};
    use crate::observer_io::wire_json;
    use serde_json::{Map, Value, json};
    use sha2::{Digest, Sha256};
    use std::collections::BTreeSet;
    use std::env;
    use std::ffi::OsStr;
    use std::fmt::Write;
    use std::fs::{self, File, OpenOptions};
    use std::io::{self, Read};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::OpenOptionsExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitStatus, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Fields = Map<String, Value>;

    // os.environ uses surrogateescape on Unix. An undecodable byte contributes
    // a JSON escape to the digest, distinct from both U+FFFD and a literal '\'.
    fn environment_value(value: &[u8]) -> Result<String> {
        let mut wire = String::from("\"");
        for chunk in value.utf8_chunks() {
            let quoted = wire_json(&json!(chunk.valid()))?;
            wire.push_str(&quoted[1..quoted.len() - 1]);
            for byte in chunk.invalid() {
                write!(wire, "\\udc{byte:02x}")?;
            }
        }
        wire.push('"');
        Ok(wire)
    }

    // Eligibility compares only ASCII tokens. Invalid bytes are never absence.
    fn get(name: &str) -> String {
        env::var_os(name)
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned()
    }

    pub(crate) fn quoted(text: &OsStr) -> String {
        use std::fmt::Write;
        use unicode_general_category::{GeneralCategory::*, get_general_category};

        let bytes = text.as_bytes();
        let quote = if bytes.contains(&b'\'') && !bytes.contains(&b'"') {
            '"'
        } else {
            '\''
        };
        let mut result = String::from(quote);
        for chunk in bytes.utf8_chunks() {
            for c in chunk.valid().chars() {
                match c {
                    '\n' => result.push_str("\\n"),
                    '\r' => result.push_str("\\r"),
                    '\t' => result.push_str("\\t"),
                    '\\' => result.push_str("\\\\"),
                    _ if c == quote => {
                        result.push('\\');
                        result.push(c);
                    }
                    _ if c != ' '
                        && matches!(
                            get_general_category(c),
                            Control
                                | Format
                                | Unassigned
                                | PrivateUse
                                | LineSeparator
                                | ParagraphSeparator
                                | SpaceSeparator
                        ) =>
                    {
                        let n = c as u32;
                        if n <= 0xff {
                            write!(result, "\\x{n:02x}").unwrap();
                        } else if n <= 0xffff {
                            write!(result, "\\u{n:04x}").unwrap();
                        } else {
                            write!(result, "\\U{n:08x}").unwrap();
                        }
                    }
                    _ => result.push(c),
                }
            }
            for byte in chunk.invalid() {
                write!(result, "\\udc{byte:02x}").unwrap();
            }
        }
        result.push(quote);
        result
    }

    // Keep the observer's exception and exact argv, without inventing a traceback
    // or running a failed command twice. Never include the child environment.
    fn command_error(command: &Command, status: ExitStatus, path_args: &[&str]) -> String {
        use std::os::unix::process::ExitStatusExt;
        let argv = std::iter::once(command.get_program())
            .chain(command.get_args())
            .map(|arg| {
                let text = quoted(arg);
                if path_args.iter().any(|p| arg == OsStr::new(p)) {
                    format!("PosixPath({text})")
                } else {
                    text
                }
            })
            .collect::<Vec<_>>()
            .join(", ");
        let reason = match status.signal() {
            Some(signal) => match signal_hook::low_level::signal_name(signal) {
                Some(name) => format!("died with <Signals.{name}: {signal}>."),
                None => format!("died with unknown signal {signal}."),
            },
            None => format!("returned non-zero exit status {}.", status.code().unwrap()),
        };
        format!("subprocess.CalledProcessError: Command '[{argv}]' {reason}")
    }

    pub(crate) fn file_error(path: &OsStr, error: std::io::Error) -> String {
        use std::io::ErrorKind;
        let kind = match error.kind() {
            ErrorKind::NotFound => "FileNotFoundError",
            ErrorKind::PermissionDenied => "PermissionError",
            ErrorKind::NotADirectory => "NotADirectoryError",
            ErrorKind::IsADirectory => "IsADirectoryError",
            ErrorKind::AlreadyExists => "FileExistsError",
            _ => "OSError",
        };
        let message = error.to_string();
        let reason = match error.raw_os_error() {
            Some(code) => {
                let text = message
                    .strip_suffix(&format!(" (os error {code})"))
                    .unwrap_or(&message);
                format!("[Errno {code}] {text}")
            }
            None => message,
        };
        format!("{kind}: {reason}: {}", quoted(path))
    }

    pub(crate) fn run(log: &mut Vec<u8>, command: &mut Command) -> Result<Vec<u8>> {
        run_with_paths(log, command, &[])
    }

    // subprocess keeps the original pathlib arguments in CalledProcessError.
    // The child receives the unmodified OS strings in either case.
    pub(crate) fn run_with_paths(
        log: &mut Vec<u8>,
        command: &mut Command,
        path_args: &[&str],
    ) -> Result<Vec<u8>> {
        let output = command
            .output()
            .map_err(|e| file_error(command.get_program(), e))?;
        log.extend_from_slice(&output.stderr);
        if !output.status.success() {
            return Err(command_error(command, output.status, path_args).into());
        }
        Ok(output.stdout)
    }

    fn register(root: &Path, log: &mut Vec<u8>) -> Result<()> {
        let profile = root.join("Meta/checkpoint-workspace");
        if root.join("Meta/tools-release.json").is_file() || !profile.join("mise.toml").is_file() {
            return Ok(());
        }
        let config = root.join(".config/mise/conf.d");
        // The original observer directs both streams to its captured stderr.
        let (mut reader, writer) = io::pipe()?;
        let mut command = Command::new("mise");
        command
            .arg("-C")
            .arg(&profile)
            .args([
                "exec",
                "http:trureturing-compiled-judge-runtime",
                "--",
                "trureturing-compiled-judge-runtime",
                "--host-root",
            ])
            .arg(root)
            .arg("register-workspace")
            .env("MISE_OVERRIDE_CONFIG_FILENAMES", "mise.toml")
            .env("MISE_CEILING_PATHS", root.join("Meta"))
            .env(
                "MISE_TRUSTED_CONFIG_PATHS",
                env::join_paths([&profile, &config])?,
            )
            .env("MISE_ACTIVATE_AGGRESSIVE", "1")
            .stdin(Stdio::null())
            .stdout(writer.try_clone()?)
            .stderr(writer);
        let mut child = command
            .spawn()
            .map_err(|e| file_error(command.get_program(), e))?;
        // Close both parent writers before draining the pipe. Retain argv for errors.
        command.stdout(Stdio::null()).stderr(Stdio::null());
        let read = reader.read_to_end(log);
        drop(reader);
        let status = child.wait()?;
        read?;
        if !status.success() {
            return Err(command_error(&command, status, &[]).into());
        }
        Ok(())
    }

    fn config_dir(root: &Path) -> PathBuf {
        env::var_os("TRURETURING_REG_CONFIG_DIR")
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| root.join(".config/mise/conf.d"))
    }

    // Path.resolve(strict=False) also passes not-yet-created directories to mise.
    fn resolve(path: &Path) -> Result<PathBuf> {
        use std::path::Component;
        let mut result = PathBuf::new();
        for part in std::path::absolute(path)?.components() {
            match part {
                Component::ParentDir => {
                    result.pop();
                }
                Component::CurDir => {}
                _ => {
                    result.push(part);
                    if let Ok(real) = result.canonicalize() {
                        result = real;
                    }
                }
            }
        }
        Ok(result)
    }

    fn install_guard(root: &Path) -> Result<Option<File>> {
        if !root.join("Meta/tools-release.json").is_file()
            && !config_dir(root).join("reg-workspace.toml").is_file()
        {
            return Ok(None);
        }
        let cache = root.join("build/tools-releases");
        for path in [root.join("build"), cache.clone()] {
            if path.is_symlink() {
                return Err(
                    format!("ValueError: unexpected symbolic link at {}", path.display()).into(),
                );
            }
            if let Err(error) = fs::create_dir(&path) {
                if error.kind() != io::ErrorKind::AlreadyExists || !path.is_dir() {
                    return Err(file_error(path.as_os_str(), error).into());
                }
            }
        }
        let lock = cache.join("install.lock");
        let guard = OpenOptions::new()
            .append(true)
            .create(true)
            .custom_flags(rustix::fs::OFlags::NOFOLLOW.bits() as i32)
            .open(&lock)
            .map_err(|e| file_error(lock.as_os_str(), e))?;
        match guard.try_lock_shared() {
            Ok(()) => Ok(Some(guard)),
            Err(std::fs::TryLockError::WouldBlock) => {
                Err("OSError: tools installation guard is busy".into())
            }
            Err(std::fs::TryLockError::Error(e)) => Err(e.into()),
        }
    }

    pub(crate) fn interface_binding(root: &Path, log: &mut Vec<u8>) -> Result<Option<Value>> {
        if !root
            .join(".config/mise/conf.d/reg-interface.toml")
            .is_file()
        {
            return Ok(None);
        }
        let binary = match env::var_os("TRURETURING_INTERFACE_INVENTORY").filter(|s| !s.is_empty())
        {
            Some(path) => path,
            None => {
                let dir = resolve(&config_dir(root))?;
                let bytes = run(
                    log,
                    Command::new("mise")
                        .current_dir(root)
                        .arg("-C")
                        .arg(&dir)
                        .args([
                            "which",
                            "trureturing-interface-inventory",
                            "--tool",
                            "http:trureturing-interface-inventory",
                        ])
                        .env("MISE_OVERRIDE_CONFIG_FILENAMES", "reg-interface.toml")
                        .env("MISE_CEILING_PATHS", dir.parent().unwrap_or(&dir)),
                )?;
                std::str::from_utf8(&bytes)?
                    .trim_end_matches(['\r', '\n'])
                    .into()
            }
        };
        let data: Value =
            serde_json::from_slice(&run(log, Command::new(binary).current_dir(root).arg(root))?)?;
        if matches!(&data, Value::Null | Value::Bool(false))
            || data.as_object().is_some_and(Map::is_empty)
            || data.as_array().is_some_and(Vec::is_empty)
            || data.as_str() == Some("")
            || data.as_f64() == Some(0.0)
        {
            return Ok(None);
        }
        Ok(Some(data))
    }

    fn interface(root: &Path, log: &mut Vec<u8>) -> Result<PathBuf> {
        let Some(data) = interface_binding(root, log)? else {
            return Ok("tools/lean-inspector-interface".into());
        };
        let directory = Path::new(
            data["config_dir"]
                .as_str()
                .ok_or("KeyError: 'config_dir'")?,
        );
        Ok(directory
            .components()
            .filter(|part| *part != std::path::Component::CurDir)
            .collect())
    }

    fn hash(value: &Value) -> Result<String> {
        Ok(format!("{:x}", Sha256::digest(wire_json(value)?)))
    }

    fn read_file(path: &Path) -> Result<Vec<u8>> {
        Ok(fs::read(path).map_err(|e| file_error(path.as_os_str(), e))?)
    }

    fn file_hash(path: &Path) -> Result<Value> {
        Ok(Value::String(format!(
            "{:x}",
            Sha256::digest(read_file(path)?)
        )))
    }

    struct Materials {
        environment: String,
        files: Fields,
    }

    impl Materials {
        fn digest_with(&self, key: &str, value: &Value) -> Result<String> {
            let wire = format!(
                r#"{{"environment":{},"{}":{}}}"#,
                self.environment,
                key,
                wire_json(value)?
            );
            Ok(format!("{:x}", Sha256::digest(wire)))
        }

        fn execution(&self) -> Result<String> {
            self.digest_with("files", &Value::Object(self.files.clone()))
        }

        fn runtime(&self) -> Result<String> {
            self.digest_with("toolchain", &self.files["lean-toolchain"])
        }
    }

    fn json_error(before: &str, problem: &str) -> String {
        let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
        let column = before
            .rsplit('\n')
            .next()
            .unwrap_or_default()
            .chars()
            .count()
            + 1;
        format!(
            "json.decoder.JSONDecodeError: {problem}: line {line} column {column} (char {})",
            before.chars().count()
        )
    }

    pub(crate) fn diagnostic(
        input: &str,
        error: serde_json::Error,
        invalid_string: &str,
    ) -> String {
        let offset = if error.is_eof() {
            input.len()
        } else {
            let start = input
                .split_inclusive('\n')
                .take(error.line().saturating_sub(1))
                .map(str::len)
                .sum::<usize>();
            input.floor_char_boundary((start + error.column()).saturating_sub(1))
        };
        syntax_error(input, offset, false, invalid_string)
    }

    pub(crate) fn syntax_error(
        input: &str,
        offset: usize,
        surrogate: bool,
        invalid_string: &str,
    ) -> String {
        // Only on failure, locate the token at serde's byte position. Python
        // counts characters and reports the start of an incomplete token.
        let before = &input[..offset];
        let mut containers = Vec::new();
        let mut quote = 0;
        let mut in_string = false;
        let mut escaped = false;
        for (i, byte) in before.bytes().enumerate() {
            if escaped {
                escaped = false;
                continue;
            }
            match byte {
                b'"' => {
                    if !in_string {
                        quote = i;
                    }
                    in_string = !in_string;
                }
                b'\\' if in_string => {
                    escaped = true;
                    match input.as_bytes().get(i + 1) {
                        Some(b'u')
                            if !input
                                .as_bytes()
                                .get(i + 2..i + 6)
                                .is_some_and(|digits| digits.iter().all(u8::is_ascii_hexdigit)) =>
                        {
                            return json_error(&input[..i + 1], r"Invalid \uXXXX escape");
                        }
                        None
                        | Some(b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' | b'u') => {}
                        _ => return json_error(&input[..i], r"Invalid \escape"),
                    }
                }
                b'{' | b'[' if !in_string => containers.push(byte),
                b'}' | b']' if !in_string => {
                    containers.pop();
                }
                _ => {}
            }
        }
        if in_string {
            // json.loads decodes bytes with surrogatepass. A lone surrogate
            // outside a string is a syntax error, inside it is string data.
            if input.as_bytes().get(offset).is_some_and(|&b| b < 0x20) {
                return json_error(before, "Invalid control character at");
            }
            if surrogate
                || (offset < input.len()
                    && serde_json::from_str::<serde::de::IgnoredAny>(input).is_ok())
            {
                return invalid_string.to_owned();
            }
            return json_error(&input[..quote], "Unterminated string starting at");
        }
        let object = containers.last() == Some(&b'{');
        let prefix = before.trim_end();
        if let Some(comma) = prefix.strip_suffix(',') {
            if input[offset..].starts_with(if object { '}' } else { ']' }) {
                return json_error(
                    comma,
                    if object {
                        "Illegal trailing comma before end of object"
                    } else {
                        "Illegal trailing comma before end of array"
                    },
                );
            }
        }
        if object && prefix.ends_with(['{', ',']) {
            return json_error(before, "Expecting property name enclosed in double quotes");
        }
        if object && prefix.ends_with('"') && input[..quote].trim_end().ends_with(['{', ',']) {
            return json_error(before, "Expecting ':' delimiter");
        }
        if prefix.is_empty() || prefix.ends_with([':', '[', ',']) {
            return json_error(before, "Expecting value");
        }
        let token = before
            .rsplit([' ', '\n', '\r', '\t', ':', '[', ','])
            .next()
            .unwrap_or_default();
        if matches!(
            token,
            "n" | "nu" | "nul" | "t" | "tr" | "tru" | "f" | "fa" | "fal" | "fals" | "-"
        ) {
            return json_error(&before[..before.len() - token.len()], "Expecting value");
        }
        let before = if matches!(token.as_bytes().first(), Some(b'-' | b'0'..=b'9')) {
            before.trim_end_matches(['.', 'e', 'E', '+', '-'])
        } else {
            before
        };
        json_error(
            before,
            if containers.is_empty() {
                "Extra data"
            } else {
                "Expecting ',' delimiter"
            },
        )
    }

    // Both dependency files were read in text mode. Decode before parsing,
    // including newline translation and the text reader's BOM diagnostic.
    fn text_json(path: &Path) -> Result<Value> {
        let bytes = read_file(path)?;
        let text = std::str::from_utf8(&bytes).map_err(|err| {
            let i = err.valid_up_to();
            let len = err.error_len().unwrap_or(bytes.len() - i);
            let what = if len > 1 {
                format!("bytes in position {i}-{}", i + len - 1)
            } else {
                format!("byte 0x{:02x} in position {i}", bytes[i])
            };
            let reason = match err.error_len() {
                None => "unexpected end of data",
                Some(_) if matches!(bytes[i], 0xc2..=0xf4) => "invalid continuation byte",
                Some(_) => "invalid start byte",
            };
            format!("UnicodeDecodeError: 'utf-8' codec can't decode {what}: {reason}")
        })?;
        if text.starts_with('\u{feff}') {
            return Err(json_error("", "Unexpected UTF-8 BOM (decode using utf-8-sig)").into());
        }
        let normalized;
        let text = if text.contains('\r') {
            normalized = text.replace("\r\n", "\n").replace('\r', "\n");
            &normalized
        } else {
            text
        };
        Ok(serde_json::from_str(text)
            .map_err(|e| diagnostic(text, e, "ValueError: invalid dependency input string"))?)
    }

    // The issued reader indexes both objects before validating the list.
    // Absence and a present but invalid value have different diagnostics.
    fn field<'a>(value: &'a Value, name: &str) -> Result<&'a Value> {
        let kind = match value {
            Value::Object(fields) => {
                return fields
                    .get(name)
                    .ok_or_else(|| format!("KeyError: '{name}'").into());
            }
            Value::Array(_) => {
                return Err("TypeError: list indices must be integers or slices, not str".into());
            }
            Value::String(_) => {
                return Err("TypeError: string indices must be integers, not 'str'".into());
            }
            Value::Number(number) if number.is_f64() => "float",
            Value::Number(_) => "int",
            Value::Null => "NoneType",
            Value::Bool(_) => "bool",
        };
        Err(format!("TypeError: '{kind}' object is not subscriptable").into())
    }

    fn materials(root: &Path) -> Result<Materials> {
        let mut files = Fields::new();
        for name in [
            "lake-manifest.json",
            "lean-toolchain",
            "lakefile.toml",
            "lakefile.lean",
        ] {
            let path = root.join(name);
            if name == "lakefile.lean" && !path.exists() {
                continue;
            }
            if path.is_symlink() || !path.is_file() {
                return Err(
                    format!("ValueError: dependency save input is unavailable: {name}").into(),
                );
            }
            files.insert(name.to_string(), file_hash(&path)?);
        }
        let declaration = text_json(&root.join("lean-report-inputs.json"))?;
        const INVALID: &str = "ValueError: dependency save environment registration is invalid";
        let execution = field(&declaration, "report_execution")?;
        let names = field(execution, "environment")?.as_array().ok_or(INVALID)?;
        let mut keys = BTreeSet::new();
        for name in names {
            let key = name.as_str().filter(|k| !k.is_empty()).ok_or(INVALID)?;
            if !keys.insert(key) {
                return Err(INVALID.into());
            }
        }
        let mut entries = Vec::new();
        for key in keys {
            let value = if key.contains(['\0', '=']) {
                None
            } else {
                env::var_os(key)
            };
            let encoded = match value {
                Some(s) => environment_value(s.as_encoded_bytes())?,
                None => "null".to_owned(),
            };
            entries.push(format!("{}:{encoded}", wire_json(&json!(key))?));
        }
        Ok(Materials {
            files,
            environment: format!("{{{}}}", entries.join(",")),
        })
    }

    fn configuration(root: &Path, log: &mut Vec<u8>) -> Result<String> {
        let mut paths = vec![PathBuf::from("lean-toolchain")];
        for dir in [
            PathBuf::new(),
            "Reg".into(),
            "tools/lean-inspector".into(),
            "tools/lean-inspector-reg".into(),
            interface(root, log)?,
        ] {
            for file in ["lakefile.lean", "lakefile.toml", "lake-manifest.json"] {
                paths.push(dir.join(file));
            }
        }
        let mut config = Fields::new();
        for relative in paths {
            let path = root.join(&relative);
            if path.is_symlink() {
                return Err(format!(
                    "ValueError: Lake config is a symlink: {}",
                    relative.display()
                )
                .into());
            }
            if path.is_file() {
                config.insert(
                    relative
                        .to_str()
                        .ok_or("invalid Lake config path")?
                        .to_owned(),
                    file_hash(&path)?,
                );
            }
        }
        hash(&Value::Object(config))
    }

    fn registrations(root: &Path) -> Result<()> {
        const FILE: &str = "Meta/ci-cache-paths.json";
        // Flatten requires objects at both levels. Plain serde structs also
        // accept positional arrays, which the registration format rejects.
        #[derive(serde::Deserialize)]
        struct Manifest {
            schema_version: Value,
            layers: Layers,
            #[serde(flatten)]
            extra: Fields,
        }
        #[derive(serde::Deserialize)]
        struct Layers {
            #[serde(default)]
            dependency: Value,
            #[serde(default)]
            project: Value,
            #[serde(flatten)]
            extra: Fields,
        }
        let filemap: toml::Value =
            toml::from_str(&fs::read_to_string(root.join("Meta/FILEMAP.toml"))?)?;
        let rows = filemap
            .get("files")
            .and_then(toml::Value::as_array)
            .filter(|rows| rows.iter().all(toml::Value::is_table));
        if rows
            .into_iter()
            .flatten()
            .filter(|row| row.get("pattern").and_then(toml::Value::as_str) == Some(FILE))
            .count()
            != 1
        {
            return Err("manifest must have one literal FILEMAP entry".into());
        }
        let manifest: Manifest = serde_json::from_slice(&read_file(&root.join(FILE))?)?;
        if !manifest.extra.is_empty()
            || !manifest.layers.extra.is_empty()
            || (manifest.schema_version.as_f64() != Some(1.0) && manifest.schema_version != true)
        {
            return Err("invalid schema or layer".into());
        }
        for (name, base, paths) in [
            ("dependency", ".lake/packages", manifest.layers.dependency),
            ("project", ".lake/build", manifest.layers.project),
        ] {
            let paths = paths
                .as_array()
                .filter(|a| !a.is_empty())
                .ok_or_else(|| format!("missing paths for {name}"))?;
            let mut distinct = BTreeSet::new();
            for value in paths {
                let path = value.as_str().unwrap_or_default();
                if !path
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"_./*-".contains(&b))
                    || path.split('/').any(|part| matches!(part, "" | "." | ".."))
                    || !(path == base
                        || path.strip_prefix(base).is_some_and(|s| s.starts_with('/')))
                {
                    return Err(format!("invalid path for {name}: '{path}'").into());
                }
                distinct.insert(path);
            }
            if distinct.len() != paths.len() {
                return Err(format!("duplicate paths for {name}").into());
            }
        }
        Ok(())
    }

    fn slug(s: &str) -> bool {
        !s.is_empty()
            && s.bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
    }
    fn sha(s: &str) -> bool {
        s.len() == 40
            && s.bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    }
    fn suffix(s: &str) -> bool {
        !s.is_empty()
            && s.bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"._/-".contains(&b))
    }

    fn mathlib(root: &Path) -> Result<String> {
        const INVALID: &str = "ValueError: manifest requires exactly one mathlib package with a resolved 40-hex revision";
        let manifest = text_json(&root.join("lake-manifest.json"))?;
        let packages = manifest["packages"]
            .as_array()
            .filter(|a| a.iter().all(Value::is_object))
            .ok_or("ValueError: manifest packages must be an array of objects")?;
        let mut matches = packages.iter().filter(|p| p["name"] == "mathlib");
        let revision = matches
            .next()
            .and_then(|p| p["rev"].as_str())
            .filter(|r| sha(r))
            .ok_or(INVALID)?;
        if matches.next().is_some() {
            return Err(INVALID.into());
        }
        Ok(revision.to_string())
    }

    fn keys(root: &Path) -> Result<String> {
        let revision = mathlib(root)?;
        for name in ["GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"] {
            let value = get(name);
            if value.is_empty() || !value.bytes().all(|c| c.is_ascii_digit()) {
                return Err(
                    "ValueError: snapshot keys require GITHUB_RUN_ID and GITHUB_RUN_ATTEMPT".into(),
                );
            }
        }
        // partition_path observes the manifest again before returning the keys.
        mathlib(root)?;
        Ok(revision)
    }

    fn head(root: &Path, log: &mut Vec<u8>) -> Result<String> {
        let output = run(
            log,
            Command::new("git")
                .current_dir(root)
                .args(["rev-parse", "--verify", "HEAD"]),
        )?;
        Ok(std::str::from_utf8(&output)?.trim().to_string())
    }

    fn resume(root: &Path, binding: &mut Value, log: &mut Vec<u8>) -> Result<()> {
        let revision = keys(root)?;
        let reference = get("GITHUB_REF");
        let protected = get("GITHUB_REF_PROTECTED") == "true";
        let writer_ref = reference == "refs/heads/dev"
            || reference
                .strip_prefix("refs/heads/integration-")
                .is_some_and(suffix);
        let event = get("GITHUB_EVENT_NAME");
        let source = get("STRATALINT_CACHE_SOURCE_COMMIT");
        let dispatch = event == "workflow_dispatch"
            && get("STRATALINT_CACHE_SOURCE_VALIDATED") == "true"
            && writer_ref
            && reference == get("STRATALINT_CACHE_SOURCE_REF")
            && sha(&source)
            && source != "0".repeat(40)
            && source == get("STRATALINT_CACHE_CHECKED_OUT_SHA");
        if !resume_allowed(
            protected,
            get("STRATALINT_CACHE_WRITES") == "true",
            event == "push",
            writer_ref,
            dispatch,
        ) {
            return Err(
                "ValueError: producer resume requires an authorized protected branch".into(),
            );
        }
        let repo = get("GITHUB_REPOSITORY");
        if !repo
            .split_once('/')
            .is_some_and(|(org, repo)| slug(org) && slug(repo))
        {
            return Err("ValueError: producer repository is unavailable".into());
        }
        let mut producer = json!({"repository":repo,"ref":reference,"inputs":materials(root)?.execution()?,
            "mathlib":revision,"os":binding["os"],"arch":binding["arch"]});
        let tag = get("STRATALINT_RELEASE_SEED_TAG");
        let prior = get("STRATALINT_RELEASE_SEED_PRODUCER");
        if !seed_allowed(
            !tag.is_empty(),
            !prior.is_empty(),
            dispatch,
            slug(&tag) && sha(&prior) && prior != "0".repeat(40),
        ) {
            return Err(
                "ValueError: Release continuation requires a protected dispatch and both Release pins".into(),
            );
        }
        if !tag.is_empty() {
            producer["release_seed"] =
                json!({"tag":tag,"producer":prior,"target":source,"run":get("GITHUB_RUN_ID")});
        }
        binding["producer_resume"] = json!(hash(&producer)?);
        registrations(root)
            .map_err(|e| format!("lean_actions.CachePathRegistrationError: cache path registration Meta/ci-cache-paths.json: {e}"))?;
        binding["source_commit"] = json!(head(root, log)?);
        let scenario = get("STRATALINT_SHARD_VERIFICATION");
        if !scenario.is_empty() {
            let integration = reference
                .strip_prefix("refs/heads/integration-ci-")
                .and_then(|s| s.strip_suffix("-tests"))
                .is_some_and(suffix);
            if !verification_allowed(
                protected,
                integration,
                event == "push",
                matches!(scenario.as_str(), "release-none" | "release-partial"),
                scenario == "scoped-eviction",
                dispatch,
                get("GITHUB_WORKFLOW_REF")
                    == format!("{repo}/.github/workflows/ci-publication-verify.yml@{reference}"),
            ) {
                return Err("ValueError: shard verification requires a protected integration event and a known scenario".into());
            }
            binding["verification"] = json!({"scenario":scenario,"run":get("GITHUB_RUN_ID")});
        }
        Ok(())
    }

    pub(crate) fn with_binding<T>(
        root: &Path,
        state: &Path,
        consume: impl FnOnce(&Path, Value, &mut Vec<u8>) -> Result<T>,
    ) -> Result<T> {
        let root = resolve(root)?;
        let mut log = Vec::new();
        register(&root, &mut log)
            .and_then(|()| {
                let _guard = install_guard(&root)?;
                let observed = binding(&root, state, &mut log)?;
                consume(&root, observed, &mut log)
            })
            .map_err(|e| format!("{}{e}", String::from_utf8_lossy(&log)).into())
    }

    fn binding(root: &Path, state: &Path, log: &mut Vec<u8>) -> Result<Value> {
        let revision = keys(root)?;
        let system = match env::consts::OS {
            "macos" => "darwin",
            s => s,
        };
        let arch = match env::consts::ARCH {
            "aarch64" => "arm64",
            "x86_64" | "amd64" => "x64",
            s => s,
        };
        let inputs = materials(root)?;
        let mut binding = json!({"schema":"lean-actions-shards-v1","mathlib":revision,"os":system,
            "arch":arch,"config":configuration(root, log)?,"execution":inputs.execution()?});
        if state == Path::new("complete") {
            binding["runtime"] = json!(inputs.runtime()?);
        } else {
            resume(root, &mut binding, log)?;
        }
        Ok(binding)
    }

    pub(crate) fn observe(root: &Path, state: &Path) -> Result<(Fields, Value)> {
        // Identity reports the observer's terminating newline. The plan caller
        // prints stderr directly, and decode errors originate outside the guard.
        let (fields, commit) = with_binding(root, state, |root, binding, log| {
            let commit = head(root, log)?;
            let Value::Object(fields) = binding else {
                unreachable!()
            };
            Ok((fields, commit))
        })
        .map_err(|e| format!("{e}\n"))?;
        let reference = env::var_os("GITHUB_REF").unwrap_or_default();
        let run = get("GITHUB_RUN_ID");
        let attempt = get("GITHUB_RUN_ATTEMPT");
        let reference = match reference.into_string() {
            Ok(value) => value,
            Err(raw) => crate::legacy_seed::runtime::decode_owner_ref(
                &fields,
                &commit,
                &environment_value(raw.as_encoded_bytes())?,
                &run,
                &attempt,
            )?,
        };
        let owner = json!({"commit":commit,"ref":reference,"run":run,"attempt":attempt});
        Ok((fields, owner))
    }
}
