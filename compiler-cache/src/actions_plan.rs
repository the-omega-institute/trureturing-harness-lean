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

// An empty targets file still selects an explicit scope.
#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!preparation || (complete && !scoped)),
))]
fn preparation_allowed(preparation: bool, complete: bool, scoped: bool) -> bool {
    !(preparation && (!complete || scoped))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use crate::actions_identity::runtime::{file_error, quoted, with_binding};
    use crate::actions_index::runtime::Plan;
    use crate::{actions_index, actions_scope};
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
        #[cfg(test)]
        preparation: Option<PathBuf>,
        #[cfg(test)]
        strict: bool,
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

    fn option(word: &OsStr, flags: &[&str]) -> bool {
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
            return rest.starts_with(b"h") || flags.iter().any(|f| f.as_bytes().starts_with(flag));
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
        parse_flags(args, &FLAGS)
    }

    fn parse_flags(args: &[PathBuf], flags: &[&str]) -> Result<Arguments, String> {
        let mut index = None;
        let mut file = None;
        let mut targets = Vec::new();
        #[cfg(test)]
        let mut preparation = None;
        #[cfg(test)]
        let mut strict = false;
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
            let name = if flag == "-h" || flags.contains(&flag) {
                flag
            } else if flag.starts_with("--") {
                let matches: Vec<_> = flags
                    .iter()
                    .copied()
                    .filter(|s| s.starts_with(flag))
                    .collect();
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
            #[cfg(test)]
            if name == "--require-complete" {
                if let Some(v) = inline {
                    return Err(format!(
                        "argument {name}: ignored explicit argument {}",
                        quoted(v)
                    ));
                }
                strict = true;
                continue;
            }
            let value = match inline {
                Some(v) => v,
                None => words
                    .next_if(|s| !option(s, flags))
                    .ok_or_else(|| format!("argument {name}: expected one argument"))?,
            };
            match name {
                "--index" => index = Some(file_path(value)),
                #[cfg(test)]
                "--preparation" => preparation = Some(file_path(value)),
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
            #[cfg(test)]
            preparation,
            #[cfg(test)]
            strict,
        }))
    }

    #[cfg(test)]
    #[derive(Debug)]
    pub(crate) struct InstallRequest {
        pub(crate) index: PathBuf,
        pub(crate) preparation: Option<PathBuf>,
        pub(crate) strict: bool,
        pub(crate) targets: Option<Vec<OsString>>,
    }

    #[cfg(test)]
    #[derive(Debug, PartialEq)]
    pub(crate) enum InstallError {
        Usage(String),
        Targets(String),
    }

    // None is help. The caller owns the observer's streams and exit status.
    #[cfg(test)]
    pub(crate) fn parse_install(
        args: &[PathBuf],
        complete: bool,
    ) -> Result<Option<InstallRequest>, InstallError> {
        let mut flags = FLAGS.to_vec();
        flags.extend(["--preparation", "--require-complete"]);
        let Arguments::Plan(options) = parse_flags(args, &flags).map_err(InstallError::Usage)?
        else {
            return Ok(None);
        };
        // Read once in the caller's directory before preparation eligibility
        // or any workspace registration, index observation or lock acquisition.
        let targets = match options.file {
            Some(path) => Some(read_targets(&path).map_err(InstallError::Targets)?),
            None => (!options.targets.is_empty()).then_some(options.targets),
        };
        if !super::preparation_allowed(options.preparation.is_some(), complete, targets.is_some()) {
            return Err(InstallError::Usage(
                "preparation requires a complete, unscoped install".into(),
            ));
        }
        Ok(Some(InstallRequest {
            index: options.index,
            preparation: options.preparation,
            strict: options.strict,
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

    pub(crate) fn scope(
        root: &Path,
        targets: Option<&[OsString]>,
        log: &mut Vec<u8>,
    ) -> Result<Option<BTreeSet<String>>, Box<dyn Error>> {
        let names = targets.unwrap_or_default();
        let (scoped, needs_graph) = super::scope_mode(targets.is_some(), names.len());
        if needs_graph {
            Ok(Some(actions_scope::runtime::closure(root, names, log)?))
        } else {
            Ok(scoped.then(BTreeSet::new))
        }
    }

    impl Options {
        pub(crate) fn observe(self, root: &Path, state: &Path) -> Result<Plan, Box<dyn Error>> {
            // The targets file is relative to the caller, before workspace registration.
            let supplied = self.file.is_some() || !self.targets.is_empty();
            let targets = if let Some(path) = self.file {
                read_targets(&path)?
            } else {
                self.targets
            };
            with_binding(root, state, |workspace, binding, log| {
                let record = actions_index::runtime::read(
                    &self.index,
                    &binding,
                    state.to_str().ok_or("invalid state")?,
                )?;
                let scope = scope(workspace, supplied.then_some(targets.as_slice()), log)?;
                record.plan(scope)
            })
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn argv(words: &[&[u8]]) -> Vec<PathBuf> {
            words
                .iter()
                .map(|s| PathBuf::from(OsStr::from_bytes(s)))
                .collect()
        }

        fn arguments(words: &[&[u8]]) -> Result<Arguments, String> {
            parse(&argv(words))
        }

        #[test]
        fn install_flags_preserve_bytes_and_do_not_extend_restore_plan() {
            let args = argv(&[
                b"--index=old",
                b"--prep",
                b"old",
                b"--req",
                b"--ind=//i/./a=\xff/",
                b"--preparation=./p//../q= \x80/",
                b"--require-complete",
            ]);
            let request = parse_install(&args, true).unwrap().unwrap();
            assert_eq!(request.index.as_os_str().as_bytes(), b"//i/a=\xff");
            assert_eq!(
                request.preparation.unwrap().as_os_str().as_bytes(),
                b"p/../q= \x80"
            );
            assert!(request.strict);
            assert_eq!(request.targets, None);
            assert_eq!(
                parse(&args).err().unwrap(),
                r"unrecognized arguments: --prep old --req --preparation=./p//../q= \udc80/ --require-complete"
            );
            let args = argv(&[b"--index", b"--prep=a b"]);
            assert!(matches!(parse(&args), Ok(Arguments::Plan(_))));
            assert_eq!(
                parse_install(&args, true).unwrap_err(),
                InstallError::Usage("argument --index: expected one argument".into())
            );
            let args = argv(&[
                b"--index=i",
                b"--target=D5.\xff",
                b"--target=",
                b"--target=D5.\xff",
            ]);
            let request = parse_install(&args, false).unwrap().unwrap();
            assert_eq!(request.preparation, None);
            assert!(!request.strict);
            assert_eq!(
                request.targets.unwrap(),
                [
                    OsStr::from_bytes(b"D5.\xff"),
                    OsStr::new(""),
                    OsStr::from_bytes(b"D5.\xff")
                ]
            );
        }

        #[test]
        fn install_help_and_syntax_errors_precede_target_reads() {
            let parse = |words: &[&[u8]]| parse_install(&argv(words), true);
            assert!(
                parse(&[b"--targets-file=missing", b"--prep=p", b"-h"])
                    .unwrap()
                    .is_none()
            );
            for (args, reason) in [
                (
                    &[&b"--require-complete"[..]][..],
                    "the following arguments are required: --index",
                ),
                (
                    &[b"--index=i", b"--prep", b"--req"],
                    "argument --preparation: expected one argument",
                ),
                (
                    &[b"--req=\xff"],
                    r"argument --require-complete: ignored explicit argument '\udcff'",
                ),
                (
                    &[b"--require-complete="],
                    "argument --require-complete: ignored explicit argument ''",
                ),
                (
                    &[b"--index=i", b"--require-complete", b"false"],
                    "unrecognized arguments: false",
                ),
                (
                    &[b"--index=i", b"--tar=x"],
                    "ambiguous option: --tar=x could match --target, --targets-file",
                ),
                (
                    &[b"--index=i", b"--targets-file=missing", b"--target="],
                    "argument --target: not allowed with argument --targets-file",
                ),
                (
                    &[b"--index=i", b"--target=x", b"--targets-file=missing"],
                    "argument --targets-file: not allowed with argument --target",
                ),
                (
                    &[b"--index=i", b"--targets-file=missing", b"--bad"],
                    "unrecognized arguments: --bad",
                ),
            ] {
                assert_eq!(parse(args).unwrap_err(), InstallError::Usage(reason.into()));
            }
        }

        #[test]
        fn read_targets_before_preparation_and_preserve_an_empty_scope() {
            let path = std::env::temp_dir().join(uuid::Uuid::new_v4().to_string());
            let mut args = argv(&[b"--index=i", b"--preparation=", b"--targets-file"]);
            args.push(path.clone());
            let conflict =
                || InstallError::Usage("preparation requires a complete, unscoped install".into());
            for complete in [false, true] {
                assert_eq!(
                    parse_install(&args, complete).unwrap_err(),
                    InstallError::Targets(format!(
                        "FileNotFoundError: [Errno 2] No such file or directory: {}",
                        quoted(path.as_os_str())
                    ))
                );
                fs::write(&path, b"x\xf0\x9f").unwrap();
                assert_eq!(parse_install(&args, complete).unwrap_err(), InstallError::Targets(
                    "UnicodeDecodeError: 'utf-8' codec can't decode bytes in position 1-2: unexpected end of data".into()));
                fs::write(&path, " \r\n").unwrap();
                assert_eq!(parse_install(&args, complete).unwrap_err(), conflict());
                let mut scoped = args.clone();
                scoped.remove(1);
                assert_eq!(
                    parse_install(&scoped, complete).unwrap().unwrap().targets,
                    Some(vec![])
                );
                fs::write(&path, "A\u{3000}B\r\nA").unwrap();
                let request = parse_install(&scoped, complete).unwrap().unwrap();
                fs::remove_file(&path).unwrap();
                assert_eq!(
                    request.targets.unwrap(),
                    ["A", "B", "A"].map(OsString::from)
                );
                assert_eq!(
                    parse_install(
                        &argv(&[b"--index=i", b"--prep=p", b"--target=D5"]),
                        complete
                    )
                    .unwrap_err(),
                    conflict()
                );
            }
            assert_eq!(parse_install(&args[..2], false).unwrap_err(), conflict());
            let request = parse_install(&args[..2], true).unwrap().unwrap();
            assert_eq!(request.preparation.as_deref(), Some(Path::new(".")));
            assert_eq!(request.targets, None);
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
