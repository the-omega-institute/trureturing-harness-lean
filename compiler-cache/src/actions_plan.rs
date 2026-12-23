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
    use crate::{actions_identity, actions_index, actions_scope};
    use serde_json::{Value, json};
    use std::collections::BTreeSet;
    use std::error::Error;
    use std::ffi::{OsStr, OsString};
    use std::fs;
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};

    pub(crate) const USAGE: &str =
        "usage: -c [-h] --index INDEX [--target TARGET | --targets-file TARGETS_FILE]";

    pub(crate) enum Arguments {
        Help,
        Plan(Options),
    }

    pub(crate) struct Options {
        index: PathBuf,
        file: Option<PathBuf>,
        targets: Vec<OsString>,
    }

    // argparse accepts single negative numeric tokens as values.
    fn option(word: &str) -> bool {
        let Some(rest) = word.strip_prefix('-') else {
            return false;
        };
        if rest.is_empty() || rest.contains(' ') {
            return false;
        }
        let digits = |s: &str| s.bytes().all(|c| c.is_ascii_digit());
        !digits(rest)
            && !rest
                .split_once('.')
                .is_some_and(|(a, b)| digits(a) && !b.is_empty() && digits(b))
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
            // Only the option name must be text. Never open the replacement
            // character spelling of a non-UTF-8 index or target file.
            let mut parts = word.as_bytes().splitn(2, |b| *b == b'=');
            let flag = OsStr::from_bytes(parts.next().unwrap()).to_string_lossy();
            let flag = flag.as_ref();
            let inline = parts.next().map(OsStr::from_bytes);
            let options = ["--help", "--index", "--target", "--targets-file"];
            let name = if flag == "-h" || options.contains(&flag) {
                flag
            } else if flag.starts_with("--") {
                let matches: Vec<_> = options
                    .into_iter()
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
                            word.to_string_lossy(),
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
                        "argument -h/--help: ignored explicit argument '{}'",
                        v.to_string_lossy()
                    ));
                }
                return Ok(Arguments::Help);
            }
            let value = match inline {
                Some(v) => v,
                None => words
                    .next_if(|s| !option(&s.to_string_lossy()))
                    .ok_or_else(|| format!("argument {name}: expected one argument"))?,
            };
            match name {
                "--index" => index = Some(PathBuf::from(value)),
                "--target" if file.is_none() => targets.push(value.to_owned()),
                "--targets-file" if targets.is_empty() => file = Some(PathBuf::from(value)),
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
                extra.join(OsStr::new(" ")).to_string_lossy()
            ));
        }
        Ok(Arguments::Plan(Options {
            index,
            file,
            targets,
        }))
    }

    impl Options {
        pub(crate) fn observe(self, root: &Path, state: &Path) -> Result<Value, Box<dyn Error>> {
            // The targets file is relative to the caller, before workspace registration.
            let supplied = self.file.is_some() || !self.targets.is_empty();
            let targets = if let Some(path) = self.file {
                let text = fs::read_to_string(&path).map_err(|e| {
                    let name = actions_scope::runtime::quoted(path.as_os_str());
                    if e.kind() == std::io::ErrorKind::NotFound {
                        format!("No such file or directory: {name}")
                    } else {
                        format!("{e}: {name}")
                    }
                })?;
                text.split(|c: char| c.is_whitespace() || matches!(c, '\u{1c}'..='\u{1f}'))
                    .filter(|s| !s.is_empty())
                    .map(OsString::from)
                    .collect()
            } else {
                self.targets
            };
            actions_identity::runtime::with_binding(root, state, |workspace, binding, log| {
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
}
