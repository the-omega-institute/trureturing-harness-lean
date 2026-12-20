//! Source and local manifest checks for Make's public cache publisher.
#[path = "preflight_journal.rs"]
mod journal;

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use crate::publication_policy::{
        PublicPreflight, commit_id, public_preflight, resolved_mathlib,
    };
    use rustix::fs::OFlags;
    use serde::{Deserialize, Serialize};
    use serde_json::Value;
    use signal_hook::consts::{SIGINT, SIGTERM};
    use signal_hook::iterator::Signals;
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, File, OpenOptions};
    use std::io::{self, BufRead, Read, Write};
    use std::os::unix::fs::OpenOptionsExt;
    use std::path::{Path, PathBuf};
    use std::process::ExitCode;

    use super::journal::{exit_code, runtime as journal};
    pub(crate) use journal::{Journal, error_kind};

    #[derive(Deserialize)]
    struct Package {
        name: Vec<u8>,
        revision: Vec<u8>,
    }

    fn first(reference: &OsStr, source: &OsStr) -> PublicPreflight {
        let destination = env::var_os("STRATALINT_CACHE_REPO")
            .unwrap_or_else(|| "the-omega-institute/trureturing".into());
        public_preflight(
            destination
                .as_encoded_bytes()
                .eq_ignore_ascii_case(b"the-omega-institute/trureturing"),
            !reference.is_empty() || !source.is_empty(),
            false,
            false,
            false,
        )
    }

    fn assess(packages: Option<&[Package]>) -> PublicPreflight {
        let valid = packages.is_some_and(|rows| {
            let names: Vec<_> = rows.iter().map(|row| row.name.as_slice()).collect();
            resolved_mathlib(&names).is_some_and(|i| commit_id(&rows[i].revision))
        });
        public_preflight(true, false, true, packages.is_some(), valid)
    }

    fn description(result: PublicPreflight) -> &'static str {
        match result {
            PublicPreflight::WrongDestination => {
                "public production preflight requires the shared destination"
            }
            PublicPreflight::ExplicitSource => {
                "explicit source parameters require verification mode"
            }
            PublicPreflight::ReadManifest => "read-manifest",
            PublicPreflight::MalformedPackages => "manifest packages must be an array of objects",
            PublicPreflight::InvalidMathlib => {
                "manifest requires exactly one mathlib package with a resolved 40-hex revision"
            }
            PublicPreflight::SharedPublication => {
                "shared Lean cache publication requires Cache Release Publish"
            }
        }
    }

    // Retain the published policy protocol for clients of the internal command.
    fn decide(reference: &OsStr, source: &OsStr) -> Result<(), Box<dyn std::error::Error>> {
        let result = first(reference, source);
        if matches!(result, PublicPreflight::ReadManifest) {
            println!("read-manifest");
            io::stdout().flush()?;
            let mut line = String::new();
            io::stdin().lock().read_line(&mut line)?;
            let packages: Option<Vec<Package>> = serde_json::from_str(&line)?;
            println!("{}", description(assess(packages.as_deref())));
        } else {
            println!("{}", description(result));
        }
        Ok(())
    }

    struct Failure {
        kind: &'static str,
        reason: String,
    }

    impl Failure {
        fn invalid(reason: impl Into<String>) -> Self {
            Self {
                kind: "ValueError",
                reason: reason.into(),
            }
        }

        fn io(error: io::Error, path: &Path) -> Self {
            let kind = journal::error_kind(&error);
            let reason = match error.raw_os_error() {
                Some(code) => {
                    let message = error.to_string();
                    let message = message.split(" (os error ").next().unwrap_or(&message);
                    format!("[Errno {code}] {message}: '{}'", path.display())
                }
                None => error.to_string(),
            };
            Self { kind, reason }
        }
    }

    pub(crate) fn selection_guard(root: &Path) -> Result<Option<File>, Box<dyn std::error::Error>> {
        guard(root).map_err(|error| error.reason.into())
    }

    fn guard(root: &Path) -> Result<Option<File>, Failure> {
        let config = env::var_os("TRURETURING_REG_CONFIG_DIR")
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| root.join(".config/mise/conf.d"));
        if !crate::publication_policy::guard_public_install(
            root.join("Meta/tools-release.json").is_file(),
            config.join("reg-workspace.toml").is_file(),
        ) {
            return Ok(None);
        }
        let build = root.join("build");
        let cache = build.join("tools-releases");
        for path in [&build, &cache] {
            if path.is_symlink() {
                return Err(Failure::invalid(format!(
                    "unexpected symbolic link at {}",
                    path.display()
                )));
            }
            if let Err(error) = fs::create_dir(path) {
                if error.kind() != io::ErrorKind::AlreadyExists || !path.is_dir() {
                    return Err(Failure::io(error, path));
                }
            }
        }
        let path = cache.join("install.lock");
        let lock = OpenOptions::new()
            .append(true)
            .create(true)
            .custom_flags((OFlags::NOFOLLOW | OFlags::NONBLOCK).bits() as i32)
            .open(&path)
            .map_err(|e| Failure::io(e, &path))?;
        if !lock
            .metadata()
            .map_err(|e| Failure::io(e, &path))?
            .is_file()
        {
            return Err(Failure::invalid("expected a regular install.lock"));
        }
        match lock.try_lock_shared() {
            Ok(()) => Ok(Some(lock)),
            Err(fs::TryLockError::WouldBlock) => Err(Failure {
                kind: "OSError",
                reason: "tools installation guard is busy".into(),
            }),
            Err(fs::TryLockError::Error(e)) => Err(Failure::io(e, &path)),
        }
    }

    fn packages(manifest: &Value) -> Option<Vec<Package>> {
        manifest
            .get("packages")?
            .as_array()?
            .iter()
            .map(|item| {
                let row = item.as_object()?;
                let field = |key: &str| {
                    row.get(key)
                        .and_then(Value::as_str)
                        .unwrap_or_default()
                        .as_bytes()
                        .to_vec()
                };
                Some(Package {
                    name: field("name"),
                    revision: field("rev"),
                })
            })
            .collect()
    }

    // The CLI reports character offsets. serde_json columns count UTF-8 bytes.
    fn malformed(text: &str, error: serde_json::Error) -> Failure {
        let offset = if error.is_eof() {
            text.len()
        } else {
            let start = text
                .split_inclusive('\n')
                .take(error.line().saturating_sub(1))
                .map(str::len)
                .sum::<usize>();
            text.floor_char_boundary(start + error.column().saturating_sub(1))
        };
        let prefix = &text[..offset];
        let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
        let column = prefix
            .rsplit('\n')
            .next()
            .unwrap_or_default()
            .chars()
            .count()
            + 1;
        let position = prefix.chars().count();
        let message = error.to_string();
        let problem = if message.starts_with("key must be a string")
            || (error.is_eof() && prefix.trim_end().ends_with('{'))
        {
            Some("Expecting property name enclosed in double quotes")
        } else if message.starts_with("expected value")
            || message.starts_with("EOF while parsing a value")
        {
            Some("Expecting value")
        } else if message.starts_with("trailing characters") {
            Some("Extra data")
        } else if message.starts_with("expected `:`") {
            Some("Expecting ':' delimiter")
        } else if message.starts_with("expected `,`") {
            Some("Expecting ',' delimiter")
        } else {
            None
        };
        Failure {
            kind: "JSONDecodeError",
            reason: match problem {
                Some(problem) => {
                    format!("{problem}: line {line} column {column} (char {position})")
                }
                None => message,
            },
        }
    }

    fn inspect(
        root: &Path,
        reference: &OsStr,
        source: &OsStr,
        canceled: &mut impl FnMut() -> bool,
    ) -> Result<PublicPreflight, Failure> {
        let root = match fs::canonicalize(root) {
            Ok(path) => path,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                std::path::absolute(root).map_err(|e| Failure::io(e, root))?
            }
            Err(e) => return Err(Failure::io(e, root)),
        };
        let _lock = guard(&root)?;
        let result = first(reference, source);
        if !matches!(result, PublicPreflight::ReadManifest) {
            return Ok(result);
        }
        let path = root.join("lake-manifest.json");
        let mut file = OpenOptions::new()
            .read(true)
            .custom_flags(OFlags::NONBLOCK.bits() as i32)
            .open(&path)
            .map_err(|e| Failure::io(e, &path))?;
        if !file
            .metadata()
            .map_err(|e| Failure::io(e, &path))?
            .is_file()
        {
            return Err(Failure::invalid("expected a regular lake-manifest.json"));
        }
        let mut raw = Vec::new();
        let mut chunk = [0u8; 65536];
        loop {
            if canceled() {
                return Err(Failure::invalid("interrupted"));
            }
            let size = file.read(&mut chunk).map_err(|e| Failure::io(e, &path))?;
            if size == 0 {
                break;
            }
            raw.extend_from_slice(&chunk[..size]);
        }
        let text = std::str::from_utf8(&raw).map_err(|e| Failure {
            kind: "UnicodeDecodeError",
            reason: e.to_string(),
        })?;
        let manifest: Value = serde_json::from_str(text).map_err(|e| malformed(text, e))?;
        Ok(assess(packages(&manifest).as_deref()))
    }

    pub fn run(args: &[OsString], internal: bool) -> ExitCode {
        if internal {
            let [reference, source] = args else {
                return ExitCode::from(2);
            };
            return match decide(reference, source) {
                Ok(()) => ExitCode::SUCCESS,
                Err(error) => {
                    eprintln!("{error}");
                    ExitCode::from(2)
                }
            };
        }
        let [root, reference, source] = args else {
            eprintln!("public-production-preflight requires REPOSITORY SOURCE_REF SOURCE_COMMIT");
            return ExitCode::from(2);
        };
        let mut signals = match Signals::new([SIGINT, SIGTERM]) {
            Ok(signals) => signals,
            Err(error) => {
                eprintln!("{error}");
                return ExitCode::from(2);
            }
        };
        let journal = journal::Journal::start();
        let mut first_signal = None;
        let mut canceled = || {
            first_signal = first_signal.or_else(|| signals.pending().next());
            first_signal.is_some()
        };
        let failure = match inspect(Path::new(root), reference, source, &mut canceled) {
            Ok(result) => Failure::invalid(description(result)),
            Err(failure) => failure,
        };
        canceled();
        let code = exit_code(first_signal == Some(SIGINT), first_signal == Some(SIGTERM));
        let (status, kind, reason) = match code {
            130 => ("interrupted", "ReleaseInterrupted", "SIGINT".to_owned()),
            143 => ("interrupted", "ReleaseInterrupted", "SIGTERM".to_owned()),
            _ => ("failed", failure.kind, failure.reason),
        };
        #[derive(Serialize)]
        struct Receipt {
            status: &'static str,
            reason: String,
            #[serde(skip_serializing_if = "Option::is_none")]
            exit_code: Option<u8>,
        }
        let receipt = Receipt {
            status,
            reason,
            exit_code: (code != 2).then_some(code),
        };
        journal.finish(status, kind, code);
        println!(
            "LEAN_CACHE_PUBLISH {}",
            serde_json::to_string(&receipt).unwrap()
        );
        ExitCode::from(code)
    }
}
