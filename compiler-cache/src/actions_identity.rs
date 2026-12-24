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

// The caller splits at every slash, including leading, trailing and
// consecutive separators. The manifest permits '*' within a component.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (part.len() > 0
        && !(part.len() == 1 && part@[0] == 46)
        && !(part.len() == 2 && part@[0] == 46 && part@[1] == 46)
        && forall|j:int| 0 <= j < part.len() ==> {
            let b = #[trigger] part@[j];
            48 <= b <= 57 || 65 <= b <= 90 || 97 <= b <= 122
                || b == 95 || b == 46 || b == 42 || b == 45
        })
))]
fn registration_component(part: &[u8]) -> bool {
    if part.is_empty()
        || (part.len() == 1 && part[0] == ('.' as u8))
        || (part.len() == 2 && part[0] == ('.' as u8) && part[1] == ('.' as u8))
    {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= part.len(), forall|j:int| 0 <= j < i ==> {
            let b = #[trigger] part@[j];
            48 <= b <= 57 || 65 <= b <= 90 || 97 <= b <= 122
                || b == 95 || b == 46 || b == 42 || b == 45
        },
        decreases part.len() - i,
    ))]
    while i < part.len() {
        let b = part[i];
        if !((('0' as u8) <= b && b <= ('9' as u8))
            || (('A' as u8) <= b && b <= ('Z' as u8))
            || (('a' as u8) <= b && b <= ('z' as u8))
            || b == ('_' as u8)
            || b == ('.' as u8)
            || b == ('*' as u8)
            || b == ('-' as u8))
        {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(errors => ensures
    errors.0 == (name.len() == 0),
    errors.1 == (exists|i:int| 0 <= i < name.len() && name@[i] == 0),
    !(errors.0 && errors.1),
))]
fn inventory_command_errors(name: &[u8]) -> (bool, bool) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= name.len(), forall|j:int| 0 <= j < i ==> name@[j] != 0,
        decreases name.len() - i,
    ))]
    while i < name.len() {
        if name[i] == 0 {
            return (false, true);
        }
        i += 1;
    }
    (name.is_empty(), false)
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
    pub(crate) fn environment_value(value: &[u8]) -> Result<String> {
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
        let bytes = text.as_bytes();
        let quote = if bytes.contains(&b'\'') && !bytes.contains(&b'"') {
            '"'
        } else {
            '\''
        };
        let mut result = String::from(quote);
        for chunk in bytes.utf8_chunks() {
            quote_part(&mut result, chunk.valid(), quote);
            for byte in chunk.invalid() {
                write!(result, "\\udc{byte:02x}").unwrap();
            }
        }
        result.push(quote);
        result
    }

    fn quote_part(result: &mut String, part: &str, quote: char) {
        use unicode_general_category::{GeneralCategory::*, get_general_category};
        for c in part.chars() {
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
    }

    // Keep the observer's exception and exact argv, without inventing a traceback
    // or running a failed command twice. Never include the child environment.
    pub(crate) fn command_error(command: &Command, status: ExitStatus, paths: &[&str]) -> String {
        use std::os::unix::process::ExitStatusExt;
        let argv = std::iter::once(command.get_program())
            .chain(command.get_args())
            .map(|arg| {
                let text = quoted(arg);
                if paths.iter().any(|p| arg == OsStr::new(p)) {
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

    fn os_error(error: std::io::Error) -> (&'static str, String) {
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
        (kind, reason)
    }

    fn capture(log: &mut Vec<u8>, command: &mut Command) -> Result<std::process::Output> {
        let output = command_output(command).map_err(|e| file_error(command.get_program(), e))?;
        log.extend_from_slice(&output.stderr);
        Ok(output)
    }

    // check_output(text=True) decodes stdout even when the child failed.
    // Byte-mode inventory queries must check the status before parsing JSON.
    pub(crate) fn run_text(log: &mut Vec<u8>, command: &mut Command) -> Result<String> {
        let output = capture(log, command)?;
        decode_command(command, output)
    }

    pub(crate) fn decode_command(
        command: &Command,
        output: std::process::Output,
    ) -> Result<String> {
        let text = decode_text(output.stdout)?;
        if !output.status.success() {
            return Err(command_error(command, output.status, &[]).into());
        }
        Ok(text)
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
        let output = capture(log, command)?;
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
        // The observer passes the literal colon-separated value to mise,
        // including any colons already present in the checkout path.
        let mut trusted = profile.as_os_str().to_owned();
        trusted.push(":");
        trusted.push(config);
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
            .env("MISE_TRUSTED_CONFIG_PATHS", trusted)
            .env("MISE_ACTIVATE_AGGRESSIVE", "1")
            .stdin(Stdio::null())
            .stdout(writer.try_clone()?)
            .stderr(writer);
        #[cfg(test)]
        if let Some(reply) = mock_output(&command, &[]) {
            // The mock supplies both streams in pipe order on stderr.
            let output = reply.map_err(|e| file_error(command.get_program(), e))?;
            assert!(output.stdout.is_empty());
            log.extend_from_slice(&output.stderr);
            if !output.status.success() {
                return Err(command_error(&command, output.status, &[]).into());
            }
            return Ok(());
        }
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

    pub(crate) fn install_guard(root: &Path) -> Result<Option<File>> {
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
                let errno = rustix::io::Errno::WOULDBLOCK;
                let code = errno.raw_os_error();
                let message = errno.to_string();
                let text = message
                    .strip_suffix(&format!(" (os error {code})"))
                    .unwrap_or(&message);
                Err(format!(
                    "BlockingIOError: [Errno {code}] {text}\n\n\
                     The above exception was the direct cause of the following exception:\n\n\
                     OSError: tools installation guard is busy"
                )
                .into())
            }
            Err(std::fs::TryLockError::Error(e)) => Err(e.into()),
        }
    }

    pub(crate) mod json_input {
        use super::Result;
        use std::borrow::Cow;
        fn unicode_error(
            codec: &str,
            bytes: &[u8],
            start: usize,
            len: usize,
            reason: &str,
        ) -> String {
            let detail = if len == 1 {
                format!("byte 0x{:02x} in position {start}", bytes[start])
            } else {
                format!("bytes in position {start}-{}", start + len - 1)
            };
            format!("UnicodeDecodeError: '{codec}' codec can't decode {detail}: {reason}")
        }

        // Keep one character per decoded word for diagnostics. Only the byte
        // decoder knows which markers stand for raw (not JSON-escaped) words.
        pub(crate) struct Text<'a> {
            value: Cow<'a, str>,
            raw: Vec<(usize, u16)>,
        }

        impl std::ops::Deref for Text<'_> {
            type Target = str;
            fn deref(&self) -> &str {
                &self.value
            }
        }

        fn surrogate(decoded: &mut String, raw: &mut Vec<(usize, u16)>, word: u16) {
            raw.push((decoded.len(), word));
            decoded.push(MARKER);
        }

        // json.loads(bytes) recognizes a BOM and the zero bytes of a UTF-16/32 prefix.
        pub(crate) fn text(bytes: &[u8]) -> Result<Text<'_>> {
            let mut decoded = String::new();
            let mut raw = Vec::new();
            let (width, little, data) = match bytes {
                [0, 0, 0xfe, 0xff, rest @ ..] => (4, false, rest),
                [0xff, 0xfe, 0, 0, rest @ ..] => (4, true, rest),
                [0xfe, 0xff, rest @ ..] => (2, false, rest),
                [0xff, 0xfe, rest @ ..] => (2, true, rest),
                [0, 0, _, _, ..] => (4, false, bytes),
                [_, 0, 0, 0, ..] => (4, true, bytes),
                [0, _, _, _, ..] | [0, _] => (2, false, bytes),
                [_, 0, _, _, ..] | [_, 0] => (2, true, bytes),
                _ => {
                    let utf8 = bytes.strip_prefix(&[0xef, 0xbb, 0xbf]).unwrap_or(bytes);
                    let mut rest = utf8;
                    loop {
                        let error = match std::str::from_utf8(rest) {
                            Ok(s) if raw.is_empty() => {
                                return Ok(Text {
                                    value: Cow::Borrowed(s),
                                    raw,
                                });
                            }
                            Ok(s) => {
                                decoded.push_str(s);
                                return Ok(Text {
                                    value: Cow::Owned(decoded),
                                    raw,
                                });
                            }
                            Err(error) => error,
                        };
                        let (prefix, bad) = rest.split_at(error.valid_up_to());
                        if let [0xed, hi @ 0xa0..=0xbf, lo @ 0x80..=0xbf, tail @ ..] = bad {
                            decoded.push_str(std::str::from_utf8(prefix)?);
                            let word = 0xd000 | (u16::from(hi & 63) << 6) | u16::from(lo & 63);
                            surrogate(&mut decoded, &mut raw, word);
                            rest = tail;
                            continue;
                        }
                        let start = utf8.len() - bad.len();
                        let reason = match error.error_len() {
                            None => "unexpected end of data",
                            Some(_) if matches!(utf8[start], 0xc2..=0xf4) => {
                                "invalid continuation byte"
                            }
                            Some(_) => "invalid start byte",
                        };
                        let len = error.error_len().unwrap_or(utf8.len() - start);
                        let mut message = unicode_error("utf-8", utf8, start, len, reason);
                        if utf8.len() != bytes.len() {
                            message.push_str("\ndecoding with 'utf-8-sig' codec failed");
                        }
                        return Err(message.into());
                    }
                }
            };
            let failure = |start, len, reason: &str| {
                let codec = match (width, little) {
                    (2, true) => "utf-16-le",
                    (2, false) => "utf-16-be",
                    (_, true) => "utf-32-le",
                    (_, false) => "utf-32-be",
                };
                let mut message = unicode_error(codec, bytes, start, len, reason);
                if data.len() == bytes.len() {
                    message.push_str(&format!("\ndecoding with '{codec}' codec failed"));
                }
                message
            };
            if width == 2 {
                let words = data.chunks_exact(2).map(|pair| {
                    let word = [pair[0], pair[1]];
                    if little {
                        u16::from_le_bytes(word)
                    } else {
                        u16::from_be_bytes(word)
                    }
                });
                for ch in char::decode_utf16(words) {
                    match ch {
                        Ok(ch) => decoded.push(ch),
                        Err(e) => surrogate(&mut decoded, &mut raw, e.unpaired_surrogate()),
                    }
                }
            } else {
                for (i, chunk) in data.chunks_exact(4).enumerate() {
                    let word = chunk.try_into()?;
                    let scalar = if little {
                        u32::from_le_bytes(word)
                    } else {
                        u32::from_be_bytes(word)
                    };
                    match char::try_from(scalar) {
                        Ok(ch) => decoded.push(ch),
                        Err(_) if scalar <= 0x10ffff => {
                            surrogate(&mut decoded, &mut raw, scalar as u16);
                        }
                        Err(_) => {
                            let start = bytes.len() - data.len() + i * 4;
                            return Err(
                                failure(start, 4, "code point not in range(0x110000)").into()
                            );
                        }
                    }
                }
            }
            if !data.len().is_multiple_of(width) {
                let rest = data.len() % width;
                return Err(failure(bytes.len() - rest, rest, "truncated data").into());
            }
            Ok(Text {
                value: Cow::Owned(decoded),
                raw,
            })
        }

        // Raw surrogate words cannot combine with adjacent JSON escapes.
        // Quote the marker in both spellings so real names cannot alias words.
        pub(crate) const MARKER: char = '\u{e000}';

        fn escaped_word(input: &str) -> Option<u16> {
            let digits = input.strip_prefix(r"\u")?.get(..4)?;
            digits
                .bytes()
                .all(|b| b.is_ascii_hexdigit())
                .then(|| u16::from_str_radix(digits, 16).ok())
                .flatten()
        }

        fn quote_words(
            mut input: &str,
            mut raw: &[(usize, u16)],
            positions: bool,
        ) -> Option<String> {
            use std::fmt::Write;
            let size = input.len();
            let mut found = false;
            let mut out = String::with_capacity(input.len());
            while let Some(i) = input.find(['\\', MARKER]) {
                out.push_str(&input[..i]);
                input = &input[i..];
                if let Some(rest) = input.strip_prefix(MARKER) {
                    if positions {
                        out.push(MARKER);
                    } else if let Some((&(_, word), next)) = raw
                        .split_first()
                        .filter(|((offset, _), _)| *offset == size - input.len())
                    {
                        write!(out, "{MARKER}{word:04x}").expect("writing to a String");
                        found = true;
                        raw = next;
                    } else {
                        out.push_str("\u{e000}e000");
                    }
                    input = rest;
                    continue;
                }
                if input.starts_with(r"\\") {
                    out.push_str(r"\\");
                    input = &input[2..];
                    continue;
                }
                let Some(word) = escaped_word(input) else {
                    out.push('\\');
                    input = &input[1..];
                    continue;
                };
                let high = matches!(word, 0xd800..=0xdbff);
                if high && matches!(escaped_word(&input[6..]), Some(0xdc00..=0xdfff)) {
                    out.push_str(&input[..12]);
                    input = &input[12..];
                    continue;
                }
                if matches!(word, 0xd800..=0xe000) {
                    found |= word != 0xe000;
                    if positions {
                        out.push_str(r"\u0000");
                    } else {
                        write!(out, "{MARKER}{word:04x}").expect("writing to a String");
                    }
                } else {
                    out.push_str(&input[..6]);
                }
                input = &input[6..];
            }
            if !found {
                return None;
            }
            out.push_str(input);
            Some(out)
        }

        pub(crate) fn display_path(name: &str, quoted: bool) -> String {
            if !quoted {
                return name.to_owned();
            }
            let mut parts = name.split(MARKER);
            let mut shown = parts.next().unwrap_or_default().to_owned();
            for part in parts {
                if let Some(rest) = part.strip_prefix("e000") {
                    shown.push(MARKER);
                    shown.push_str(rest);
                } else {
                    shown.push_str(r"\u");
                    shown.push_str(part);
                }
            }
            shown
        }

        pub(crate) fn plain(value: &str) -> Text<'_> {
            Text {
                value: Cow::Borrowed(value),
                raw: Vec::new(),
            }
        }

        pub(crate) fn parse<T>(
            text: &Text<'_>,
            read: impl Fn(&str) -> serde_json::Result<T>,
        ) -> serde_json::Result<(T, bool)> {
            let input = &*text.value;
            let raw = &text.raw;
            let quoted = if raw.is_empty() {
                match read(input) {
                    Ok(value) => return Ok((value, false)),
                    Err(error) if error.is_data() => return Err(error),
                    Err(error) => quote_words(input, raw, false).ok_or(error)?,
                }
            } else {
                quote_words(input, raw, false).expect("raw words have markers")
            };
            read(&quoted).map(|value| (value, true)).map_err(|error| {
                if error.is_data() {
                    return error;
                }
                // Keep the original UTF-8 byte positions when locating a later
                // syntax error. Mask an unpaired escape with a six-byte escape
                // only for this diagnostic. Raw words already occupy one scalar.
                let at = quote_words(input, raw, true);
                serde_json::from_str::<serde_json::Value>(at.as_deref().unwrap_or(input))
                    .err()
                    .unwrap_or(error)
            })
        }
    }

    fn inventory(bytes: &[u8]) -> Result<(Value, bool)> {
        let text = json_input::text(bytes)?;
        Ok(json_input::parse(&text, |s| {
            let (wire, _) = observer_numbers(s);
            serde_json::from_str::<Value>(&wire)
        })
        .map_err(|e| diagnostic(&text, e, "invalid inventory string"))?)
    }

    // A JSON path keeps its original spelling in the digest. Only the
    // filesystem lookup converts Python's surrogateescape words to bytes.
    pub(crate) fn inventory_path(name: &str, escaped: bool) -> Option<PathBuf> {
        if !escaped || !name.contains(json_input::MARKER) {
            return Some(name.into());
        }
        let mut pieces = name.split(json_input::MARKER);
        let mut bytes = pieces.next()?.as_bytes().to_vec();
        for piece in pieces {
            let (digits, tail) = piece.split_at_checked(4)?;
            match u16::from_str_radix(digits, 16).ok()? {
                0xe000 => bytes.extend_from_slice("\u{e000}".as_bytes()),
                word @ 0xdc80..=0xdcff => bytes.push(word as u8),
                // pathlib.is_file and is_symlink return False for names
                // which cannot be encoded by the filesystem codec.
                _ => return None,
            }
            bytes.extend_from_slice(tail.as_bytes());
        }
        Some(OsStr::from_bytes(&bytes).into())
    }

    // Python rejects NUL before exec. With an empty name, its PATH
    // search finds the directory that supplied mise and fails with EACCES.
    fn inventory_command(text: &str) -> Result<&str> {
        let name = text.trim_end_matches('\n');
        match super::inventory_command_errors(name.as_bytes()) {
            (_, true) => Err("ValueError: embedded null byte".into()),
            (true, _) => Err("PermissionError: [Errno 13] Permission denied: ''".into()),
            _ => Ok(name),
        }
    }

    #[test]
    fn inventory_command_preserves_lookup_errors_and_valid_path_bytes() {
        for input in ["", "\n", "\n\n"] {
            assert_eq!(
                inventory_command(input).unwrap_err().to_string(),
                "PermissionError: [Errno 13] Permission denied: ''"
            );
        }
        for input in ["\0", "bad\0path\n", "bad\0"] {
            assert_eq!(
                inventory_command(input).unwrap_err().to_string(),
                "ValueError: embedded null byte"
            );
        }
        assert_eq!(inventory_command(" 路 径 \n\n").unwrap(), " 路 径 ");
    }

    pub(crate) fn inventory_directory<'a>(data: &'a Value, key: &str) -> Result<&'a str> {
        let kind = match field(data, key)? {
            Value::String(s) => return Ok(s),
            Value::Null => "NoneType",
            Value::Bool(_) => "bool",
            Value::Array(_) => "list",
            Value::Object(_) => "dict",
            Value::Number(n) if n.is_f64() => "float",
            Value::Number(_) => "int",
        };
        Err(format!("TypeError: argument should be a str or an os.PathLike object where __fspath__ returns a str, not '{kind}'").into())
    }

    pub(crate) fn interface_binding(
        root: &Path,
        log: &mut Vec<u8>,
    ) -> Result<Option<(Value, bool)>> {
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
                let text = run_text(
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
                inventory_command(&text)?.into()
            }
        };
        let (data, escaped) =
            inventory(&run(log, Command::new(binary).current_dir(root).arg(root))?)?;
        if matches!(&data, Value::Null | Value::Bool(false))
            || data.as_object().is_some_and(Map::is_empty)
            || data.as_array().is_some_and(Vec::is_empty)
            || data.as_str() == Some("")
            || data.as_f64() == Some(0.0)
        {
            return Ok(None);
        }
        Ok(Some((data, escaped)))
    }

    fn interface(root: &Path, log: &mut Vec<u8>) -> Result<(PathBuf, bool)> {
        let Some((data, escaped)) = interface_binding(root, log)? else {
            return Ok(("tools/lean-inspector-interface".into(), false));
        };
        let directory = Path::new(inventory_directory(&data, "config_dir")?);
        Ok((
            directory
                .components()
                .filter(|part| *part != std::path::Component::CurDir)
                .collect(),
            escaped,
        ))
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
        syntax_error(input, offset, invalid_string)
    }

    fn syntax_error(input: &str, offset: usize, invalid_string: &str) -> String {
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
            if offset < input.len() && serde_json::from_str::<serde::de::IgnoredAny>(input).is_ok()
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

    // Path.read_text decodes the entire file before translating newlines.
    pub(crate) fn decode_text(bytes: Vec<u8>) -> Result<String> {
        let text = String::from_utf8(bytes).map_err(|error| {
            let err = error.utf8_error();
            let bytes = error.as_bytes();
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
        Ok(if text.contains('\r') {
            text.replace("\r\n", "\n").replace('\r', "\n")
        } else {
            text
        })
    }

    fn json_text(path: &Path) -> Result<String> {
        let text = read_text(path)?;
        if text.starts_with('\u{feff}') {
            return Err(json_error("", "Unexpected UTF-8 BOM (decode using utf-8-sig)").into());
        }
        Ok(text)
    }

    fn text_json(path: &Path) -> Result<Value> {
        let text = json_text(path)?;
        Ok(serde_json::from_str(&text)
            .map_err(|e| diagnostic(&text, e, "ValueError: invalid dependency input string"))?)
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
        let (interface, escaped) = interface(root, log)?;
        let mut paths = vec![PathBuf::from("lean-toolchain")];
        for dir in [
            PathBuf::new(),
            "Reg".into(),
            "tools/lean-inspector".into(),
            "tools/lean-inspector-reg".into(),
            interface,
        ] {
            for file in ["lakefile.lean", "lakefile.toml", "lake-manifest.json"] {
                paths.push(dir.join(file));
            }
        }
        let mut config = Fields::new();
        for relative in paths {
            let name = relative.to_str().ok_or("invalid Lake config path")?;
            let Some(lookup) = inventory_path(name, escaped) else {
                continue;
            };
            let path = root.join(&lookup);
            if path.is_symlink() {
                let display = json_input::display_path(name, escaped);
                return Err(format!("ValueError: Lake config is a symlink: {display}").into());
            }
            if path.is_file() {
                config.insert(name.to_owned(), file_hash(&path)?);
            }
        }
        if escaped {
            let wire = serde_json::to_string(&config)?.replace(json_input::MARKER, r"\u");
            let ascii = crate::observer_io::ascii_json(&wire);
            return Ok(format!("{:x}", Sha256::digest(ascii)));
        }
        hash(&Value::Object(config))
    }

    // Only the outer exception uses str(error). Both parts of the
    // original chain remain observable even when frames are omitted.
    fn registration_error(error: Box<dyn std::error::Error>) -> String {
        let cause = error.to_string();
        let reason = cause
            .split_once(": ")
            .map_or(cause.as_str(), |(_, text)| text);
        format!(
            "{cause}\n\nThe above exception was the direct cause of the following exception:\n\n\
            lean_actions.CachePathRegistrationError: cache path registration Meta/ci-cache-paths.json: {reason}"
        )
    }

    fn filemap_error(text: &str, error: toml::de::Error) -> String {
        let mut at = error
            .span()
            .map_or(text.len(), |span| text.floor_char_boundary(span.start));
        let message = error.message();
        let before = &text[..at];
        let line = before.rsplit('\n').next().unwrap_or_default().trim_start();
        let bad_key = "Invalid initial character for a key part";
        let detail;
        let reason = match message.lines().next().unwrap_or_default() {
            "invalid array" => {
                let last = before
                    .lines()
                    .rev()
                    .map(|s| s.split('#').next().unwrap().trim_end())
                    .find(|s| !s.is_empty())
                    .unwrap_or_default();
                if last.ends_with(['[', ',']) {
                    "Invalid value"
                } else {
                    "Unclosed array"
                }
            }
            "invalid inline table" if before.trim_end().ends_with('{') => bad_key,
            "invalid inline table" if text[at..].starts_with(',') => {
                at += 1;
                bad_key
            }
            "invalid inline table" => "Unclosed inline table",
            "invalid key" if line.is_empty() => "Invalid statement",
            "invalid key" => bad_key,
            "invalid table header" if &text[at..] == "[" => {
                at += 1;
                bad_key
            }
            _ if message.contains("expected newline") => {
                "Expected newline or end of document after a statement"
            }
            _ if message.contains("duplicate key") => {
                let key = message.split('`').nth(1).unwrap_or_default();
                let rest = text[at..].lines().next().unwrap_or_default();
                if rest.starts_with('[') {
                    at += rest.find(']').unwrap_or(rest.len());
                    detail = format!("Cannot declare ({},) twice", quoted(key.as_ref()));
                    &detail
                } else if message.ends_with('`') && !message.contains(" in table ") {
                    at += rest.find('}').unwrap_or(rest.len());
                    at = text[..at].trim_end().len();
                    detail = format!("Duplicate inline table key {}", quoted(key.as_ref()));
                    &detail
                } else {
                    at += rest.split('#').next().unwrap().trim_end().len();
                    "Cannot overwrite a value"
                }
            }
            "invalid table header" if line.starts_with("[[") => {
                "Expected ']]' at the end of an array declaration"
            }
            "invalid table header" => "Expected ']' at the end of a table declaration",
            "invalid basic string" if text[at..].starts_with('\n') => r"Illegal character '\n'",
            "invalid basic string" => "Unterminated string",
            "invalid literal string" => "Expected \"'\"",
            "invalid escape sequence" => r"Unescaped '\' in a string",
            "expected `.`, `=`" => "Expected '=' after a key in a key/value pair",
            _ => "Invalid value",
        };
        if at == text.len() {
            return format!("{reason} (at end of document)");
        }
        let before = &text[..at];
        let line = before.matches('\n').count() + 1;
        let column = before.rsplit('\n').next().unwrap().chars().count() + 1;
        format!("{reason} (at line {line}, column {column})")
    }

    fn filemap_type(value: &toml::Value) -> &'static str {
        match value {
            toml::Value::String(_) => "str",
            toml::Value::Integer(_) => "int",
            toml::Value::Float(_) => "float",
            toml::Value::Boolean(_) => "bool",
            toml::Value::Array(_) => "list",
            toml::Value::Table(_) => "dict",
            toml::Value::Datetime(d) if d.date.is_none() => "datetime.time",
            toml::Value::Datetime(d) if d.time.is_none() => "datetime.date",
            toml::Value::Datetime(_) => "datetime.datetime",
        }
    }

    fn check_filemap(root: &Path, manifest: &str) -> Result<()> {
        let text = read_text(&root.join("Meta/FILEMAP.toml"))?;
        if text.starts_with('\u{feff}') {
            return Err("tomllib.TOMLDecodeError: Invalid statement (at line 1, column 1)".into());
        }
        let filemap: toml::Table = toml::from_str(&text)
            .map_err(|e| format!("tomllib.TOMLDecodeError: {}", filemap_error(&text, e)))?;
        let rows: &[toml::Value] = match filemap.get("files") {
            None => &[],
            Some(toml::Value::Array(rows)) => rows,
            // Iterating a string or table yields strings.
            Some(toml::Value::String(s)) if s.is_empty() => &[],
            Some(toml::Value::Table(t)) if t.is_empty() => &[],
            Some(toml::Value::String(_) | toml::Value::Table(_)) => {
                return Err("AttributeError: 'str' object has no attribute 'get'".into());
            }
            Some(v) => {
                return Err(
                    format!("TypeError: '{}' object is not iterable", filemap_type(v)).into(),
                );
            }
        };
        let mut matches = 0;
        for row in rows {
            let table = row.as_table().ok_or_else(|| {
                format!(
                    "AttributeError: '{}' object has no attribute 'get'",
                    filemap_type(row)
                )
            })?;
            if table.get("pattern").and_then(toml::Value::as_str) == Some(manifest) {
                matches += 1;
            }
        }
        if matches != 1 {
            return Err("ValueError: manifest must have one literal FILEMAP entry".into());
        }
        Ok(())
    }

    // json.loads calls object_pairs_hook after each complete object, even
    // inside ignored fields. Keep insertion order for invalid path repr.
    enum Registration {
        Object(Vec<(String, Self)>),
        Array(Vec<Self>),
        Atom(Value),
        NumberRepr(String),
    }

    impl<'de> serde::Deserialize<'de> for Registration {
        fn deserialize<D: serde::Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
            d.deserialize_any(RegistrationReader)
        }
    }

    struct RegistrationReader;
    impl<'de> serde::de::Visitor<'de> for RegistrationReader {
        type Value = Registration;

        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("cache path registration")
        }
        fn visit_map<M: serde::de::MapAccess<'de>>(
            self,
            mut map: M,
        ) -> std::result::Result<Registration, M::Error> {
            let mut entries = Vec::new();
            while let Some(entry) = map.next_entry::<String, Registration>()? {
                entries.push(entry);
            }
            let mut keys = BTreeSet::new();
            for (key, _) in &entries {
                if !keys.insert(key) {
                    return Err(serde::de::Error::custom(format!(
                        "ValueError: duplicate field: {key}"
                    )));
                }
            }
            Ok(Registration::Object(entries))
        }
        fn visit_seq<S: serde::de::SeqAccess<'de>>(
            self,
            mut seq: S,
        ) -> std::result::Result<Registration, S::Error> {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element()? {
                items.push(item);
            }
            Ok(Registration::Array(items))
        }
        fn visit_str<E>(self, s: &str) -> std::result::Result<Registration, E> {
            Ok(Registration::Atom(s.into()))
        }
        fn visit_i64<E>(self, n: i64) -> std::result::Result<Registration, E> {
            Ok(Registration::Atom(n.into()))
        }
        fn visit_u64<E>(self, n: u64) -> std::result::Result<Registration, E> {
            Ok(Registration::Atom(n.into()))
        }
        fn visit_f64<E>(self, n: f64) -> std::result::Result<Registration, E> {
            Ok(Registration::Atom(n.into()))
        }
        fn visit_bool<E>(self, b: bool) -> std::result::Result<Registration, E> {
            Ok(Registration::Atom(b.into()))
        }
        fn visit_unit<E>(self) -> std::result::Result<Registration, E> {
            Ok(Registration::Atom(Value::Null))
        }
    }

    // serde handles strings, numeric syntax and the full document. Preserve
    // Python-only or lossy numbers for repr in the visitor's encounter order.
    // Inventory only observes type and truthiness. A padded numeric token
    // preserves both and keeps offsets stable. Registration restores the repr
    // before schema and path checks, including nested numbers.
    fn observer_numbers(input: &str) -> (String, Vec<Option<&str>>) {
        let mut wire = input.to_owned();
        let mut numbers = Vec::new();
        let mut rest = input;
        let separators = [' ', '\t', '\r', '\n', '[', ']', '{', '}', ',', ':'];
        loop {
            rest = rest.trim_start_matches(separators);
            if rest.is_empty() {
                break;
            }
            if rest.starts_with('"') {
                let mut string =
                    serde_json::Deserializer::from_str(rest).into_iter::<serde::de::IgnoredAny>();
                if !matches!(string.next(), Some(Ok(_))) {
                    break;
                }
                rest = &rest[string.byte_offset()..];
                continue;
            }
            let end = rest.find(separators).unwrap_or(rest.len());
            let token = &rest[..end];
            let start = input.len() - rest.len();
            rest = &rest[end..];
            let repr = match token {
                "NaN" => "nan",
                "Infinity" => "inf",
                "-Infinity" => "-inf",
                "-0" => "0",
                "true" | "false" | "null" => continue,
                _ if serde_json::from_str::<serde::de::IgnoredAny>(token).is_err() => break,
                _ if !token.contains(['.', 'e', 'E']) && token.parse::<i64>().is_err() => token,
                _ if token.parse::<f64>().is_ok_and(f64::is_infinite) => {
                    if token.starts_with('-') {
                        "-inf"
                    } else {
                        "inf"
                    }
                }
                _ => {
                    numbers.push(None);
                    continue;
                }
            };
            let token = match repr {
                "0" => "0",
                "inf" | "-inf" | "nan" => "2.0",
                _ => "2",
            };
            wire.replace_range(start..start + end, &format!("{token:<end$}"));
            numbers.push(Some(repr));
        }
        (wire, numbers)
    }

    impl Registration {
        fn restore_numbers<'a>(&mut self, numbers: &mut impl Iterator<Item = Option<&'a str>>) {
            match self {
                Self::Object(fields) => fields
                    .iter_mut()
                    .for_each(|(_, v)| v.restore_numbers(numbers)),
                Self::Array(items) => items.iter_mut().for_each(|v| v.restore_numbers(numbers)),
                Self::Atom(Value::Number(_)) => {
                    if let Some(Some(repr)) = numbers.next() {
                        *self = Self::NumberRepr(repr.to_owned());
                    }
                }
                _ => {}
            }
        }

        fn get(&self, key: &str) -> Option<&Self> {
            let Self::Object(entries) = self else {
                return None;
            };
            entries.iter().find(|(k, _)| k == key).map(|(_, v)| v)
        }

        fn repr(&self, escaped: bool) -> String {
            let string = |name: &str| {
                if !escaped || !name.contains(json_input::MARKER) {
                    return quoted(name.as_ref());
                }
                // Keep a literal backslash-u distinct from an unpaired word.
                let mut pieces = name.split(json_input::MARKER);
                let mut result = String::new();
                let quote = if name.contains('\'') && !name.contains('"') {
                    '"'
                } else {
                    '\''
                };
                result.push(quote);
                let first = pieces.next().unwrap_or_default();
                quote_part(&mut result, first, quote);
                for piece in pieces {
                    result.push_str(r"\u");
                    quote_part(&mut result, piece, quote);
                }
                result.push(quote);
                result
            };
            match self {
                Self::Object(entries) => {
                    let fields = entries
                        .iter()
                        .map(|(k, v)| format!("{}: {}", string(k), v.repr(escaped)))
                        .collect::<Vec<_>>();
                    format!("{{{}}}", fields.join(", "))
                }
                Self::Array(items) => format!(
                    "[{}]",
                    items
                        .iter()
                        .map(|item| item.repr(escaped))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                Self::NumberRepr(repr) => repr.clone(),
                Self::Atom(Value::String(s)) => string(s),
                Self::Atom(Value::Null) => "None".into(),
                Self::Atom(Value::Bool(b)) => if *b { "True" } else { "False" }.into(),
                Self::Atom(Value::Number(n)) if n.is_f64() => {
                    let number = format!("{:?}", n.as_f64().unwrap());
                    match number.split_once('e') {
                        Some((mantissa, exponent)) => {
                            format!("{mantissa}e{:+03}", exponent.parse::<i32>().unwrap())
                        }
                        None => number,
                    }
                }
                Self::Atom(n) => n.to_string(),
            }
        }

        fn layers(&self) -> Result<&Self> {
            match (self, self.get("schema_version"), self.get("layers")) {
                (
                    Self::Object(fields),
                    Some(Self::Atom(version)),
                    Some(layers @ Self::Object(entries)),
                ) if fields.len() == 2
                    && (version == true || version.as_f64() == Some(1.0))
                    && entries
                        .iter()
                        .all(|(key, _)| matches!(key.as_str(), "dependency" | "project")) =>
                {
                    Ok(layers)
                }
                _ => Err("ValueError: invalid schema or layer".into()),
            }
        }

        fn paths(&self, name: &str, base: &str, escaped: bool) -> Result<BTreeSet<&String>> {
            let paths = match self.get(name) {
                Some(Self::Array(paths)) if !paths.is_empty() => paths,
                _ => return Err(format!("ValueError: missing paths for {name}").into()),
            };
            let mut distinct = BTreeSet::new();
            for value in paths {
                match value {
                    Self::Atom(Value::String(path))
                        if path
                            .split('/')
                            .all(|part| super::registration_component(part.as_bytes()))
                            && (path == base
                                || path.strip_prefix(base).is_some_and(|s| s.starts_with('/'))) =>
                    {
                        distinct.insert(path);
                    }
                    _ => {
                        return Err(format!(
                            "ValueError: invalid path for {name}: {}",
                            value.repr(escaped)
                        )
                        .into());
                    }
                }
            }
            if distinct.len() != paths.len() {
                return Err(format!("ValueError: duplicate paths for {name}").into());
            }
            Ok(distinct)
        }
    }

    // Reopen the manifest for each phase. The project registration can
    // change between binding and installation under the writer lock.
    fn registration_data(root: &Path) -> Result<(Registration, bool)> {
        const FILE: &str = "Meta/ci-cache-paths.json";
        check_filemap(root, FILE)?;
        let text = json_text(&root.join(FILE))?;
        let (wire, numbers) = observer_numbers(&text);
        let (mut manifest, escaped) = json_input::parse(&json_input::plain(&wire), |s| {
            serde_json::from_str::<Registration>(s)
        })
        .map_err(|e| {
            if e.is_data() {
                let location = format!(" at line {} column {}", e.line(), e.column());
                return e.to_string().trim_end_matches(&location).to_owned();
            }
            diagnostic(&text, e, "ValueError: invalid schema or layer")
        })?;
        manifest.restore_numbers(&mut numbers.into_iter());
        Ok((manifest, escaped))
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
        let output = run_text(
            log,
            Command::new("git")
                .current_dir(root)
                .args(["rev-parse", "--verify", "HEAD"]),
        )?;
        // str.strip also treats the ASCII information separators as whitespace.
        Ok(output
            .trim_matches(|c: char| c.is_whitespace() || matches!(c, '\u{1c}'..='\u{1f}'))
            .to_string())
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
        registrations(root).map_err(registration_error)?;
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
        // Identity and plan return the observer's accumulated text on
        // failure. Installation forwards raw bytes, including non-UTF-8
        // command diagnostics, separately from the original failure.
        // Both paths resolve once and consume the binding under the same
        // tools guard, including the complete reader and writer transaction.
        consume_binding(&root, state, &mut log, consume)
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

    fn read_text(path: &Path) -> Result<String> {
        decode_text(read_file(path)?)
    }

    pub(crate) fn file_error(path: &OsStr, error: std::io::Error) -> String {
        let (kind, reason) = os_error(error);
        format!("{kind}: {reason}: {}", quoted(path))
    }

    fn registrations(root: &Path) -> Result<()> {
        let (manifest, escaped) = registration_data(root)?;
        let layers = manifest.layers()?;
        layers.paths("dependency", ".lake/packages", escaped)?;
        layers.paths("project", ".lake/build", escaped)?;
        Ok(())
    }

    // The installation stage asks only for project paths. Resume eligibility
    // previously checked both layers, before the writer was acquired.
    #[cfg(test)]
    pub(crate) fn project_paths(root: &Path) -> Result<Vec<String>> {
        let load = || -> Result<Vec<String>> {
            let (manifest, escaped) = registration_data(root)?;
            let paths = manifest
                .layers()?
                .paths("project", ".lake/build", escaped)?;
            Ok(paths.into_iter().cloned().collect())
        };
        Ok(load().map_err(registration_error)?)
    }

    #[cfg(test)]
    pub(crate) fn stream_error(error: std::io::Error) -> String {
        let (kind, reason) = os_error(error);
        format!("{kind}: {reason}")
    }

    fn consume_binding<T>(
        workspace: &Path,
        state: &Path,
        log: &mut Vec<u8>,
        consume: impl FnOnce(&Path, Value, &mut Vec<u8>) -> Result<T>,
    ) -> Result<T> {
        register(workspace, log)?;
        let _guard = install_guard(workspace)?;
        let observed = binding(workspace, state, log)?;
        consume(workspace, observed, log)
    }

    #[cfg(test)]
    pub(crate) fn with_install_binding<T>(
        root: &Path,
        state: &Path,
        log: &mut Vec<u8>,
        consume: impl FnOnce(&Path, Value, &mut Vec<u8>) -> Result<T>,
    ) -> Result<T> {
        consume_binding(&resolve(root)?, state, log, consume)
    }

    fn command_output(command: &mut Command) -> std::io::Result<std::process::Output> {
        #[cfg(test)]
        if let Some(reply) = mock_output(command, &[]) {
            return reply;
        }
        command.output()
    }

    #[cfg(test)]
    pub(crate) type Responder = fn(&Command, &[u8]) -> std::io::Result<std::process::Output>;

    #[cfg(test)]
    thread_local! {
        // A test can bind a responder for the lifetime of its isolated process.
        pub(crate) static RESPONDER: std::cell::Cell<Option<Responder>> = const { std::cell::Cell::new(None) };
    }

    #[cfg(test)]
    pub(crate) fn mock_output(
        command: &Command,
        input: &[u8],
    ) -> Option<std::io::Result<std::process::Output>> {
        RESPONDER.get().map(|respond| respond(command, input))
    }
}
