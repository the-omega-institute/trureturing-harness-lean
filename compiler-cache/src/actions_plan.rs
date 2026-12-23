//! Preserve the observed restore-plan CLI and the lifetime of its shared guard.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0 == supplied,
    result.1 == (supplied && targets > 0),
))]
fn scope_mode(supplied: bool, targets: usize) -> (bool, bool) {
    (supplied, supplied && targets != 0)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use crate::actions_identity::runtime::{file_error, quoted, with_binding};
    use crate::{actions_index, actions_scope};
    use serde_json::{Value, json};
    use std::collections::BTreeSet;
    use std::error::Error;
    use std::ffi::{OsStr, OsString};
    use std::fmt::Write;
    use std::fs;
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};

    pub(crate) const USAGE: &str =
        "usage: -c [-h] --index INDEX [--target TARGET | --targets-file TARGETS_FILE]";
    const FLAGS: [&str; 4] = ["--help", "--index", "--target", "--targets-file"];

    pub(crate) enum Arguments {
        Help,
        Plan(Options),
    }

    pub(crate) struct Options {
        index: PathBuf,
        file: Option<PathBuf>,
        targets: Vec<OsString>,
    }

    // argparse's Path conversion is lexical. Keep '..' for the filesystem
    // and preserve exactly two leading slashes, even for non-UTF-8 names.
    fn file_path(value: &OsStr) -> PathBuf {
        let bytes = value.as_bytes();
        let mut path = PathBuf::with_capacity(bytes.len());
        if bytes.starts_with(b"//") && !bytes.starts_with(b"///") {
            path.push("//");
        } else if bytes.starts_with(b"/") {
            path.push("/");
        }
        for part in bytes.split(|&b| b == b'/') {
            if !part.is_empty() && part != b"." {
                path.push(OsStr::from_bytes(part));
            }
        }
        if path.as_os_str().is_empty() {
            path.push(".");
        }
        path
    }

    // argparse prints unknown and ambiguous words verbatim. stderr escapes
    // only the undecodable bytes, unlike repr() for an explicit help value.
    fn argument(value: &OsStr) -> String {
        let mut text = String::new();
        for chunk in value.as_bytes().utf8_chunks() {
            text.push_str(chunk.valid());
            for byte in chunk.invalid() {
                write!(text, "\\udc{byte:02x}").expect("writing to a String");
            }
        }
        text
    }

    fn option(word: &OsStr) -> bool {
        use unicode_general_category::{GeneralCategory::DecimalNumber, get_general_category};

        let Some(rest) = word.as_bytes().strip_prefix(b"-") else {
            return false;
        };
        if rest.is_empty() {
            return false;
        }
        // A recognized option with a space in its inline value cannot
        // satisfy the previous option's missing argument.
        if rest.contains(&b' ') {
            let flag = word
                .as_bytes()
                .split(|&b| b == b'=')
                .next()
                .unwrap_or_default();
            return rest.starts_with(b"h") || FLAGS.iter().any(|f| f.as_bytes().starts_with(flag));
        }
        // The observer matches a negative-number prefix (-\.?\d), even
        // when the rest of the filename contains undecodable bytes.
        let number = rest.strip_prefix(b".").unwrap_or(rest);
        !number
            .utf8_chunks()
            .next()
            .and_then(|chunk| chunk.valid().chars().next())
            .is_some_and(|c| get_general_category(c) == DecimalNumber)
    }

    pub(crate) fn parse(args: &[PathBuf]) -> Result<Arguments, String> {
        let mut index = None;
        let mut file = None;
        let mut targets = Vec::new();
        let mut extra = Vec::new();
        let mut words = args.iter().map(|path| path.as_os_str()).peekable();
        while let Some(word) = words.next() {
            if word == "--" {
                extra.push(word);
                extra.extend(words);
                break;
            }
            // Short-option clusters process -h first. An explicit -h=value
            // instead takes the same argument error as --help=value.
            if word.as_bytes().starts_with(b"-h") && !word.as_bytes().starts_with(b"-h=") {
                return Ok(Arguments::Help);
            }
            // Only the option name must be text. Never open the replacement
            // character spelling of a non-UTF-8 index or target file.
            let mut parts = word.as_bytes().splitn(2, |b| *b == b'=');
            let Some(flag) = parts.next().and_then(|s| std::str::from_utf8(s).ok()) else {
                extra.push(word);
                continue;
            };
            let inline = parts.next().map(OsStr::from_bytes);
            let name = if flag == "-h" || FLAGS.contains(&flag) {
                flag
            } else if flag.starts_with("--") {
                let matches: Vec<_> = FLAGS.into_iter().filter(|s| s.starts_with(flag)).collect();
                match matches.as_slice() {
                    [one] => *one,
                    [] => {
                        extra.push(word);
                        continue;
                    }
                    _ => {
                        return Err(format!(
                            "ambiguous option: {} could match {}",
                            argument(word),
                            matches.join(", ")
                        ));
                    }
                }
            } else {
                extra.push(word);
                continue;
            };
            if matches!(name, "-h" | "--help") {
                if let Some(v) = inline {
                    return Err(format!(
                        "argument -h/--help: ignored explicit argument {}",
                        quoted(v)
                    ));
                }
                return Ok(Arguments::Help);
            }
            let value = match inline {
                Some(v) => v,
                None => words
                    .next_if(|s| !option(s))
                    .ok_or_else(|| format!("argument {name}: expected one argument"))?,
            };
            match name {
                "--index" => index = Some(file_path(value)),
                "--target" if file.is_none() => targets.push(value.to_owned()),
                "--targets-file" if targets.is_empty() => file = Some(file_path(value)),
                _ => {
                    let other = if name == "--target" {
                        "--targets-file"
                    } else {
                        "--target"
                    };
                    return Err(format!(
                        "argument {name}: not allowed with argument {other}"
                    ));
                }
            }
        }
        let index = index.ok_or("the following arguments are required: --index")?;
        if !extra.is_empty() {
            return Err(format!(
                "unrecognized arguments: {}",
                argument(&extra.join(OsStr::new(" ")))
            ));
        }
        Ok(Arguments::Plan(Options {
            index,
            file,
            targets,
        }))
    }

    fn read_targets(path: &Path) -> Result<Vec<OsString>, String> {
        let bytes = fs::read(path).map_err(|e| file_error(path.as_os_str(), e))?;
        let text = std::str::from_utf8(&bytes).map_err(|e| {
            let start = e.valid_up_to();
            let first = bytes[start];
            let reason = match e.error_len() {
                None => "unexpected end of data",
                Some(_) if matches!(first, 0xc2..=0xf4) => "invalid continuation byte",
                Some(_) => "invalid start byte",
            };
            let len = e.error_len().unwrap_or(bytes.len() - start);
            let detail = if len == 1 {
                format!("byte 0x{first:02x} in position {start}")
            } else {
                format!("bytes in position {start}-{}", start + len - 1)
            };
            format!("UnicodeDecodeError: 'utf-8' codec can't decode {detail}: {reason}")
        })?;
        Ok(text
            .split(|c: char| c.is_whitespace() || matches!(c, '\u{1c}'..='\u{1f}'))
            .filter(|s| !s.is_empty())
            .map(OsString::from)
            .collect())
    }

    impl Options {
        pub(crate) fn observe(self, root: &Path, state: &Path) -> Result<Value, Box<dyn Error>> {
            // The targets file is relative to the caller, before workspace registration.
            let supplied = self.file.is_some() || !self.targets.is_empty();
            let targets = if let Some(path) = self.file {
                read_targets(&path)?
            } else {
                self.targets
            };
            with_binding(root, state, |workspace, binding, log| {
                let mut record = actions_index::runtime::read(
                    &self.index,
                    &binding,
                    state.to_str().ok_or("invalid state")?,
                )?;
                let (scoped, needs_graph) = super::scope_mode(supplied, targets.len());
                let scope = if needs_graph {
                    Some(actions_scope::runtime::closure(workspace, &targets, log)?)
                } else {
                    scoped.then(BTreeSet::new)
                };
                Ok(
                    json!({"entries":record["entries"].take(),"layout":record["layout"].take(),"scope":scope}),
                )
            })
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn arguments(words: &[&[u8]]) -> Result<Arguments, String> {
            let args: Vec<_> = words
                .iter()
                .map(|s| PathBuf::from(OsStr::from_bytes(s)))
                .collect();
            parse(&args)
        }

        #[test]
        fn only_file_arguments_use_lexical_path_conversion() {
            let Arguments::Plan(plan) = arguments(&[
                b"--index=//x//./a=\xff/.",
                b"--targets-file",
                b"./d//../s\x80/",
            ])
            .unwrap() else {
                panic!("expected plan")
            };
            assert_eq!(plan.index.as_os_str().as_bytes(), b"//x/a=\xff");
            assert_eq!(plan.file.unwrap().as_os_str().as_bytes(), b"d/../s\x80");
            let Arguments::Plan(plan) = arguments(&[
                b"--index",
                b"///i/",
                b"--target=./D5.A=\xff/",
                b"--target",
                b"D5.\x80",
            ])
            .unwrap() else {
                panic!("expected plan")
            };
            assert_eq!(plan.index.as_os_str().as_bytes(), b"/i");
            assert_eq!(plan.targets[0].as_bytes(), b"./D5.A=\xff/");
            assert_eq!(plan.targets[1].as_bytes(), b"D5.\x80");
            assert_eq!(file_path(OsStr::new("")).as_os_str(), ".");
        }

        #[test]
        fn argument_diagnostics_distinguish_raw_bytes_from_unicode() {
            for (word, reason) in [
                (&b"--x=\xff"[..], r"unrecognized arguments: --x=\udcff"),
                (b"--x=\xef\xbf\xbd", "unrecognized arguments: --x=\u{fffd}"),
                (
                    b"--ta=\xff",
                    r"ambiguous option: --ta=\udcff could match --target, --targets-file",
                ),
                (
                    b"--help=a'_\\\xff",
                    r#"argument -h/--help: ignored explicit argument "a'_\\\udcff""#,
                ),
            ] {
                assert_eq!(arguments(&[b"--index=i", word]).err().unwrap(), reason);
            }
            assert_eq!(
                arguments(&[b"--index", b"--target=x \xff"]).err().unwrap(),
                "argument --index: expected one argument"
            );
            assert!(matches!(arguments(&[b"-h\xff"]), Ok(Arguments::Help)));
            let Arguments::Plan(plan) =
                arguments(&[b"--index", b"-1\xff", b"--targets-file", b"-.5\xff"]).unwrap()
            else {
                panic!("expected plan")
            };
            assert_eq!(plan.index.as_os_str().as_bytes(), b"-1\xff");
            assert_eq!(plan.file.unwrap().as_os_str().as_bytes(), b"-.5\xff");
        }

        #[test]
        fn target_file_errors_keep_errno_byte_positions_and_recover() {
            let root = std::env::temp_dir().join(uuid::Uuid::new_v4().to_string());
            fs::create_dir(&root).unwrap();
            let file = root.join("s");
            let Arguments::Plan(plan) = parse(&[
                "--index=i".into(),
                "--targets-file".into(),
                root.join("s/./"),
            ])
            .unwrap() else {
                panic!("expected plan")
            };
            let path = plan.file.unwrap();
            let read = || read_targets(&path);
            assert_eq!(
                read().unwrap_err(),
                format!(
                    "FileNotFoundError: [Errno 2] No such file or directory: {}",
                    quoted(file.as_os_str())
                )
            );
            assert_eq!(
                read_targets(&root).unwrap_err(),
                format!(
                    "IsADirectoryError: [Errno 21] Is a directory: {}",
                    quoted(root.as_os_str())
                )
            );
            for (body, reason) in [
                (&b"\xff"[..], "byte 0xff in position 0: invalid start byte"),
                (
                    b"x\xe2!",
                    "byte 0xe2 in position 1: invalid continuation byte",
                ),
                (
                    b"x\xe2\x82!",
                    "bytes in position 1-2: invalid continuation byte",
                ),
                (
                    b"x\xf0\x9f",
                    "bytes in position 1-2: unexpected end of data",
                ),
            ] {
                fs::write(&file, body).unwrap();
                assert_eq!(
                    read().unwrap_err(),
                    format!("UnicodeDecodeError: 'utf-8' codec can't decode {reason}")
                );
            }
            fs::write(&file, "").unwrap();
            assert!(read().unwrap().is_empty());
            fs::write(&file, "A\u{3000}B\r\nA").unwrap();
            assert_eq!(read().unwrap(), ["A", "B", "A"].map(OsString::from));
            fs::remove_dir_all(root).unwrap();
        }
    }
}
