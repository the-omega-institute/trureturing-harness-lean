#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A failed Lake preview can still report work to do.
pub enum SerialPreview {
    Done,
    QueryFailed,
    Retry,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == SerialPreview::Retry) <==> has_targets,
    (result == SerialPreview::QueryFailed) <==> (!has_targets && !success),
    (result == SerialPreview::Done) <==> (!has_targets && success),
))]
pub fn serial_preview(success: bool, has_targets: bool) -> SerialPreview {
    if has_targets {
        SerialPreview::Retry
    } else if success {
        SerialPreview::Done
    } else {
        SerialPreview::QueryFailed
    }
}

/// The next preview is permitted only after progress and within the original limit.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (pass <= 200 && made_progress)))]
pub fn serial_continue(pass: u32, made_progress: bool) -> bool {
    pass <= 200 && made_progress
}

#[cfg(not(verus_keep_ghost))]
pub use native::{budget, build, error};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{serial_continue, serial_preview, SerialPreview};
    use std::collections::BTreeSet;
    use std::ffi::{OsStr, OsString};
    use std::fs;
    use std::io::{self, Write};
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    use std::path::Path;

    pub fn error(tree: &Path, reason: &str) -> u8 {
        let mut stdout = io::stdout().lock();
        let _ = write!(
            stdout,
            "SERIAL_LEAN status=error built=0 failed=0 missing=0 tree="
        );
        let _ = stdout.write_all(tree.as_os_str().as_bytes());
        let _ = writeln!(stdout, " reason={reason}");
        2
    }

    pub fn budget(value: Option<&OsStr>) -> Option<&OsStr> {
        let value = value
            .filter(|value| !value.is_empty())
            .unwrap_or(OsStr::new("1200"));
        value
            .as_bytes()
            .iter()
            .all(u8::is_ascii_digit)
            .then_some(value)
    }

    // Match find's default behavior: descend real directories and count any
    // named entry ending in .olean. The initial chdir follows the D5 directory.
    fn cached_stems(dir: &Path, relative: &Path, stems: &mut BTreeSet<Vec<u8>>) {
        let Ok(entries) = fs::read_dir(dir.join(relative)) else {
            return;
        };
        for entry in entries.flatten() {
            let path = relative.join(entry.file_name());
            if let Some(stem) = path.as_os_str().as_bytes().strip_suffix(b".olean") {
                stems.insert(stem.to_vec());
            }
            if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                cached_stems(dir, &path, stems);
            }
        }
    }

    fn missing_sources(root: &Path, git_output: &[u8]) -> Vec<Vec<u8>> {
        let mut cached = BTreeSet::new();
        cached_stems(
            &root.join(".lake/build/lib/lean/D5"),
            Path::new(""),
            &mut cached,
        );
        let mut missing: Vec<_> = git_output
            .split(|byte| *byte == b'\n')
            .filter_map(|line| line.strip_prefix(b"D5/")?.strip_suffix(b".lean"))
            .filter(|stem| !stem.is_empty() && !cached.contains(*stem))
            .collect();
        missing.sort_unstable();
        missing
            .into_iter()
            .map(|stem| [b"D5/".as_slice(), stem, b".lean"].concat())
            .collect()
    }

    fn failure(kind: &str, target: &[u8]) {
        let mut stdout = io::stdout().lock();
        let _ = write!(stdout, "SERIAL_LEAN_FAILED {kind}=");
        let _ = stdout.write_all(target);
        let _ = writeln!(stdout);
    }

    pub fn build(
        root: &Path,
        git_output: &[u8],
        mut attempt: impl FnMut(OsString) -> bool,
        mut preview: impl FnMut() -> io::Result<(bool, Vec<u8>)>,
    ) -> u8 {
        let missing = missing_sources(root, git_output);
        let mut built = 0;
        let mut failed = 0;
        for module in &missing {
            if attempt(OsString::from_vec(module.clone())) {
                built += 1;
            } else {
                failed += 1;
                failure("module", module);
            }
        }

        let mut stale_built = 0;
        for pass in 1.. {
            if !serial_continue(pass, true) {
                failed += 1;
                println!("SERIAL_LEAN_FAILED stale-targets-did-not-converge passes={pass}");
                break;
            }
            let (success, output) = match preview() {
                Ok(output) => output,
                Err(error) => {
                    eprintln!("{error}");
                    return self::error(root, "stale-query-failed");
                }
            };
            // Bash command substitution discards trailing newlines.
            let end = output
                .iter()
                .rposition(|byte| *byte != b'\n')
                .map_or(0, |last| last + 1);
            let output = &output[..end];
            let mut stale = output
                .split(|byte| *byte == b'\n')
                .filter_map(|line| line.strip_prefix(b"- "))
                .filter(|target| !target.is_empty())
                .peekable();
            match serial_preview(success, stale.peek().is_some()) {
                SerialPreview::Done => break,
                SerialPreview::QueryFailed => {
                    let mut stderr = io::stderr().lock();
                    let _ = stderr.write_all(output);
                    let _ = writeln!(stderr);
                    return error(root, "stale-query-failed");
                }
                SerialPreview::Retry => {}
            }
            let before = stale_built;
            for target in stale {
                if attempt(OsString::from_vec(target.to_vec())) {
                    stale_built += 1;
                } else {
                    failed += 1;
                    failure("target", target);
                }
            }
            if !serial_continue(pass, before != stale_built) {
                failed += 1;
                println!("SERIAL_LEAN_FAILED stale-targets-made-no-progress pass={pass}");
                break;
            }
        }

        let status = if failed == 0 { "complete" } else { "partial" };
        let mut stdout = io::stdout().lock();
        let _ = write!(
        stdout,
        "SERIAL_LEAN status={status} built={built} failed={failed} missing={} stale_built={stale_built} tree=",
        missing.len()
    );
        let _ = stdout.write_all(root.as_os_str().as_bytes());
        let _ = writeln!(stdout);
        u8::from(failed != 0)
    }
}
