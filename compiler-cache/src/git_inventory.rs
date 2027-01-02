//! Enumerate Git paths without consulting installed Tools or opening file bodies.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == ((regular || (allow_links && link)) && merged && !duplicate)
))]
fn index_entry(
    regular: bool,
    link: bool,
    allow_links: bool,
    merged: bool,
    duplicate: bool,
) -> bool {
    (regular || (allow_links && link)) && merged && !duplicate
}

#[cfg(not(verus_keep_ghost))]
fn ls_files(patterns: &[&str], tracked: bool) -> std::process::Command {
    let mut git = std::process::Command::new("git");
    // Callers supply their own :(glob) and :(literal) prefixes. Global literal
    // mode would make those prefixes part of the filenames in both passes.
    git.env_remove("GIT_LITERAL_PATHSPECS");
    git.args(["--no-optional-locks", "ls-files", "-z", "--full-name"]);
    if tracked {
        git.arg("--stage");
    } else {
        git.args(["--others", "--exclude-standard"]);
    }
    git.arg("--").args(patterns);
    git
}

#[cfg(not(verus_keep_ghost))]
pub fn inventory(
    patterns: &[&str],
    allow_links: bool,
) -> Result<std::collections::BTreeMap<String, Option<String>>, Box<dyn std::error::Error>> {
    use std::process::Command;

    let prefix = Command::new("git")
        .args(["rev-parse", "--show-prefix"])
        .output()?;
    if !prefix.status.success() || prefix.stdout != b"\n" {
        return Err("report workspace requires the Git checkout root".into());
    }
    let mut paths = std::collections::BTreeMap::new();
    for tracked in [true, false] {
        let output = ls_files(patterns, tracked).output()?;
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr).into_owned().into());
        }
        let rows = std::str::from_utf8(&output.stdout)?;
        if !rows.is_empty() && !rows.ends_with('\0') {
            return Err("git emitted an unterminated entry".into());
        }
        for row in rows.split_terminator('\0') {
            let (path, mode) = if tracked {
                let (meta, path) = row.split_once('\t').ok_or("invalid Git entry")?;
                let mut fields = meta.split(' ');
                let mode = fields.next().unwrap_or_default();
                let merged = fields.nth(1) == Some("0") && fields.next().is_none();
                if !index_entry(
                    matches!(mode, "100644" | "100755"),
                    mode == "120000",
                    allow_links,
                    merged,
                    paths.contains_key(path),
                ) {
                    return Err(format!("unsupported index entry: {path}").into());
                }
                (path, Some(mode.to_owned()))
            } else {
                (row, None)
            };
            if path.contains('\\')
                || path.chars().any(char::is_control)
                || path.split('/').any(|s| matches!(s, "" | "." | ".."))
            {
                return Err("invalid Git path".into());
            }
            paths.entry(path.to_owned()).or_insert(mode);
        }
    }
    Ok(paths)
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn inventory_uses_its_own_pathspecs_for_both_passes() {
    use std::ffi::OsStr;

    let patterns = [":(glob)src/**/*.rs", ":(literal)state/[item]"];
    for tracked in [true, false] {
        let git = ls_files(&patterns, tracked);
        let supplied = git.get_args().skip_while(|arg| *arg != "--").skip(1);
        assert!(supplied.eq(patterns));
        let changes = git.get_envs().collect::<Vec<_>>();
        assert_eq!(changes, [(OsStr::new("GIT_LITERAL_PATHSPECS"), None)]);
    }
}
