#![cfg(not(verus_keep_ghost))]

use crate::command::{git, Result, MANIFEST};
use crate::comparison::{absent, blob, hash, regular};
use serde_json::Value;
use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::Path;

const LOCK: &str = "Meta/tools-release.json";
const FILEMAP: &str = "Meta/FILEMAP.toml";

#[derive(Debug)]
enum LockError {
    Empty,
    ExpectedObject,
}

impl std::fmt::Display for LockError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Empty => "the candidate lock is empty",
            Self::ExpectedObject => "the candidate lock must be a JSON object",
        })
    }
}

impl Error for LockError {}

pub(super) fn status(error: &(dyn Error + 'static)) -> i32 {
    match error.downcast_ref::<LockError>() {
        Some(LockError::Empty) => 4,
        Some(LockError::ExpectedObject) => 5,
        None if error.is::<serde_json::Error>() => 5,
        None => 1,
    }
}

fn valid_revision(value: &str) -> bool {
    value.len() == 40
        && value
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn protocol(bytes: Option<&[u8]>, fallback: &str) -> Result<String> {
    let value = match bytes {
        Some(data) => {
            if data
                .iter()
                .all(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
            {
                return Err(LockError::Empty.into());
            }
            let lock: Value = serde_json::from_slice(data)?;
            if !lock.is_object() && !lock.is_null() {
                return Err(LockError::ExpectedObject.into());
            }
            lock["source_sha"]
                .as_str()
                .ok_or("missing source_sha in candidate lock")?
                .to_owned()
        }
        None => fallback.to_owned(),
    };
    if !valid_revision(&value) {
        return Err("invalid historical protocol revision".into());
    }
    Ok(value)
}

pub(super) fn run(
    repo: &str,
    revision: &str,
    requested: &str,
    directory: &str,
    fallback: &str,
) -> Result<String> {
    if !valid_revision(revision)
        || git(repo, &["rev-parse", "HEAD"], None)? != format!("{revision}\n").as_bytes()
    {
        return Err("the candidate checkout differs from the selected revision".into());
    }
    let listing = String::from_utf8(git(
        repo,
        &["ls-tree", "-z", revision, "--", FILEMAP, MANIFEST, LOCK],
        None,
    )?)?;
    let entries: BTreeMap<_, _> = listing
        .split_terminator('\0')
        .map(|r| {
            r.split_once('\t')
                .map(|(mode, path)| (path, mode))
                .ok_or("invalid selected Git tree")
        })
        .collect::<std::result::Result<_, _>>()?;
    let pinned =
        crate::policy::retain_candidate_lock(!requested.is_empty(), entries.contains_key(LOCK))
            .ok_or("reviewed candidate is missing its aggregate lock")?;
    let root = Path::new(repo);
    if !pinned {
        absent(&root.join(LOCK))?;
    }
    let output = Path::new(directory);
    absent(output)?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let staging = tempfile::tempdir_in(parent)?;
    let mut checksums = String::new();
    let mut lock = None;
    for path in [FILEMAP, MANIFEST]
        .into_iter()
        .chain(pinned.then_some(LOCK))
    {
        let mode = entries
            .get(path)
            .ok_or_else(|| format!("missing candidate input {path}"))?;
        let bytes = blob(repo, revision, path, mode)?;
        if regular(&root.join(path))? != bytes {
            return Err(format!("candidate input differs from its Git blob: {path}").into());
        }
        checksums.push_str(&format!("{}  {path}\n", hash(&bytes)));
        fs::write(
            staging.path().join(Path::new(path).file_name().unwrap()),
            &bytes,
        )?;
        if path == LOCK {
            lock = Some(bytes);
        }
    }
    let selected = protocol(lock.as_deref(), fallback)?;
    fs::write(staging.path().join("overlay.sha256"), checksums)?;
    fs::rename(staging.path(), output)?;
    let aggregate = if pinned { "aggregate=true\n" } else { "" };
    Ok(format!("{aggregate}historical_protocol={selected}\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retains_the_selected_git_bytes_and_publishes_the_complete_directory() {
        let sandbox = tempfile::tempdir().unwrap();
        let repo = sandbox.path().join("candidate");
        fs::create_dir_all(repo.join("Meta")).unwrap();
        let checkout = repo.to_str().unwrap();
        git(checkout, &["init", "-q"], None).unwrap();
        let default = "a7985b1df1fda32edec2877343d7bd0494961163";
        let selected = "a2d75f29ea362eb61e56ac2d3fc2c39ba13e1953";
        let lock = serde_json::json!({"source_sha":selected}).to_string();
        for (name, data) in [
            (FILEMAP, "filemap\n"),
            (MANIFEST, "registration\n"),
            (LOCK, lock.as_str()),
        ] {
            fs::write(repo.join(name), data).unwrap();
        }
        git(checkout, &["add", "--", FILEMAP, MANIFEST, LOCK], None).unwrap();
        let commit = || {
            git(
                checkout,
                &[
                    "-c",
                    "user.name=Test",
                    "-c",
                    "user.email=test@example.invalid",
                    "commit",
                    "-qm",
                    "test inputs",
                ],
                None,
            )
            .unwrap();
            String::from_utf8(git(checkout, &["rev-parse", "HEAD"], None).unwrap())
                .unwrap()
                .trim()
                .to_owned()
        };
        let head = commit();
        let area = sandbox.path().join("bench");
        let output = area.to_str().unwrap();
        let result = run(checkout, &head, &head, output, default).unwrap();
        assert_eq!(
            result,
            format!("aggregate=true\nhistorical_protocol={selected}\n")
        );
        let mut checksum = String::new();
        for path in [FILEMAP, MANIFEST, LOCK] {
            let bytes = fs::read(repo.join(path)).unwrap();
            assert_eq!(
                fs::read(area.join(Path::new(path).file_name().unwrap())).unwrap(),
                bytes
            );
            checksum.push_str(&format!("{}  {path}\n", hash(&bytes)));
        }
        assert_eq!(
            fs::read_to_string(area.join("overlay.sha256")).unwrap(),
            checksum
        );
        assert!(run(checkout, &head, &head, output, default).is_err());
        git(checkout, &["rm", "-q", "--", LOCK], None).unwrap();
        let retired = commit();
        let next = sandbox.path().join("retired");
        let output = next.to_str().unwrap();
        assert!(run(checkout, &retired, &retired, output, default).is_err());
        assert!(!next.exists());
        assert_eq!(
            run(checkout, &retired, "", output, default).unwrap(),
            format!("historical_protocol={default}\n")
        );
        assert!(!next.join("tools-release.json").exists());
    }

    #[test]
    fn selects_the_registered_lock_or_the_ordinary_retired_protocol() {
        for (reviewed, tracked, expected) in [
            (true, true, Some(true)),
            (true, false, None),
            (false, true, Some(true)),
            (false, false, Some(false)),
        ] {
            assert_eq!(
                crate::policy::retain_candidate_lock(reviewed, tracked),
                expected
            );
        }
        let sha = "a7985b1df1fda32edec2877343d7bd0494961163";
        assert_eq!(protocol(None, sha).unwrap(), sha);
        let lock = serde_json::json!({"source_sha":sha}).to_string();
        assert_eq!(protocol(Some(lock.as_bytes()), "unused").unwrap(), sha);
        for (bytes, code) in [
            ("", 4),
            ("{", 5),
            ("[]", 5),
            ("{}", 1),
            ("null", 1),
            (r#"{"source_sha":"HEAD"}"#, 1),
        ] {
            assert_eq!(
                status(protocol(Some(bytes.as_bytes()), sha).unwrap_err().as_ref()),
                code
            );
        }
    }
}
