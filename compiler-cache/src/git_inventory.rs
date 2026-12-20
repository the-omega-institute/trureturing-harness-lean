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
pub fn inventory(
    patterns: &[&str],
    allow_links: bool,
) -> Result<std::collections::BTreeMap<String, Option<String>>, Box<dyn std::error::Error>> {
    read_entries(patterns, allow_links, false)
}

#[cfg(not(verus_keep_ghost))]
pub fn inspector_inventory(
    patterns: &[&str],
) -> Result<std::collections::BTreeMap<String, Option<String>>, Box<dyn std::error::Error>> {
    read_entries(patterns, true, true)
}

#[cfg(not(verus_keep_ghost))]
fn read_entries(
    patterns: &[&str],
    allow_links: bool,
    inspector: bool,
) -> Result<std::collections::BTreeMap<String, Option<String>>, Box<dyn std::error::Error>> {
    use std::process::Command;

    let prefix = Command::new("git")
        .args(["rev-parse", "--show-prefix"])
        .output()?;
    if inspector && !prefix.status.success() {
        return Err(String::from_utf8_lossy(&prefix.stderr)
            .trim_end()
            .to_owned()
            .into());
    }
    if !prefix.status.success() || prefix.stdout != b"\n" {
        return Err("report workspace requires the Git checkout root".into());
    }
    let mut paths = std::collections::BTreeMap::new();
    for tracked in [true, false] {
        let mut git = Command::new("git");
        git.args(["--no-optional-locks", "ls-files", "-z", "--full-name"]);
        if tracked {
            git.arg("--stage");
        } else {
            git.args(["--others", "--exclude-standard"]);
        }
        let output = git.arg("--").args(patterns).output()?;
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
