#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum RestoreDecision {
    MissingMatch,
    WrongPartition,
    MissingDirectory,
    Accepted,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    RestoreDecision::MissingMatch => !succeeded || !has_key,
    RestoreDecision::WrongPartition => succeeded && has_key && !same_partition,
    RestoreDecision::MissingDirectory => succeeded && has_key && same_partition && !directory,
    RestoreDecision::Accepted => succeeded && has_key && same_partition && directory,
}))]
pub fn restore_decision(
    succeeded: bool,
    has_key: bool,
    same_partition: bool,
    directory: bool,
) -> RestoreDecision {
    if !succeeded || !has_key {
        RestoreDecision::MissingMatch
    } else if !same_partition {
        RestoreDecision::WrongPartition
    } else if !directory {
        RestoreDecision::MissingDirectory
    } else {
        RestoreDecision::Accepted
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::run;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{restore_decision, RestoreDecision};
    use crate::{Result, Snapshot};
    use cap_fs_ext::DirExt;
    use cap_std::{ambient_authority, fs::Dir};
    use cap_tempfile::TempFile;
    use serde_json::Value;
    use std::{env, io, io::Write, path::Path};

    const RECORD: &str = "dependency-restored.json";

    fn child(parent: &Dir, name: &str) -> io::Result<Option<Dir>> {
        match parent.open_dir_nofollow(name) {
            Ok(dir) => Ok(Some(dir)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        }
    }

    fn ensure_child(parent: &Dir, name: &str) -> io::Result<Dir> {
        match parent.create_dir(name) {
            Ok(()) => (),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => (),
            Err(e) => return Err(e),
        }
        parent.open_dir_nofollow(name)
    }

    fn read_record(dir: &Dir, name: &str) -> Option<Value> {
        if !dir.symlink_metadata(name).ok()?.is_file() {
            return None;
        }
        serde_json::from_reader(dir.open(name).ok()?).ok()
    }

    fn matches_env(record: &Value, field: &str, value: Option<String>) -> bool {
        record.get(field) == Some(&value.into())
    }

    fn adopted(cache: &Dir, root: &Path) -> bool {
        let Some(value) = read_record(cache, "pr-adopted.json") else {
            return false;
        };
        let checkout =
            env::var("STRATALINT_CACHE_CHECKED_OUT_SHA").or_else(|_| env::var("GITHUB_SHA"));
        value
            .get("repository")
            .and_then(Value::as_str)
            .is_some_and(|p| root.to_str() == Some(p))
            && matches_env(&value, "run", env::var("GITHUB_RUN_ID").ok())
            && matches_env(&value, "attempt", env::var("GITHUB_RUN_ATTEMPT").ok())
            && matches_env(&value, "checkout", checkout.ok())
            && matches_env(&value, "ref", env::var("GITHUB_REF").ok())
            && value["artifact"].as_u64().is_some_and(|id| id > 0)
            && value["merged"].is_boolean()
    }

    fn json_line(fields: &[(&str, &str)]) -> String {
        let fields = fields
            .iter()
            .map(|(key, value)| format!("{}: {}", Value::from(*key), Value::from(*value)))
            .collect::<Vec<_>>();
        format!("{{{}}}", fields.join(", "))
    }

    fn receipt(layer: &str, status: &str, extra: &[(&str, &str)]) {
        let mut fields = vec![("layer", layer), ("status", status)];
        fields.extend_from_slice(extra);
        fields.sort_unstable_by_key(|item| item.0);
        println!("LEAN_ACTIONS_CACHE {}", json_line(&fields));
    }

    fn write_record(dir: &Dir, name: &str, fields: &[(&str, &str)]) -> io::Result<()> {
        let mut file = TempFile::new(dir)?;
        writeln!(file.as_file_mut(), "{}", json_line(fields))?;
        file.replace(name)
    }

    fn discard_packages(lake: &Dir) -> io::Result<()> {
        match lake.symlink_metadata("packages") {
            Ok(meta) if meta.is_dir() => lake.remove_dir_all("packages"),
            Ok(_) => lake.remove_file("packages"),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(e),
        }
    }

    fn matched_key(key: &str, prefix: &str) -> bool {
        let Some((run, attempt)) = key.strip_prefix(prefix).and_then(|s| s.split_once('-')) else {
            return false;
        };
        [run, attempt]
            .iter()
            .all(|part| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit()))
    }

    pub fn run(root: &Path, key: &str, outcome: &str) -> Result<()> {
        if !matches!(
            outcome,
            "" | "success" | "failure" | "cancelled" | "skipped"
        ) {
            return Err("invalid Actions dependency restore outcome".into());
        }
        let root = root.canonicalize()?;
        let snapshot = Snapshot::read(&root)?;
        let repo = Dir::open_ambient_dir(&root, ambient_authority())?;
        let build = child(&repo, "build")?;
        let cache = build
            .as_ref()
            .map(|dir| child(dir, "lean-cache"))
            .transpose()?
            .flatten();
        if let Some(cache) = &cache {
            if adopted(cache, &root) {
                receipt(
                    "project",
                    "preparation-retained",
                    &[("reason", "validated PR artifact already adopted")],
                );
                return Ok(());
            }
            match cache.remove_file(RECORD) {
                Ok(()) => (),
                Err(e) if e.kind() == io::ErrorKind::NotFound => (),
                Err(e) => return Err(e.into()),
            }
        }
        if matches!(outcome, "" | "skipped") {
            receipt(
                "dependency",
                "miss",
                &[("reason", "Actions supplied no cache")],
            );
            return Ok(());
        }

        let lake = child(&repo, ".lake")?;
        let packages = lake
            .as_ref()
            .and_then(|dir| dir.open_dir_nofollow("packages").ok());
        let same_partition = matched_key(key, &snapshot.prefix);
        let decision = restore_decision(
            outcome == "success",
            !key.is_empty(),
            same_partition,
            packages.is_some(),
        );
        let result = match decision {
            RestoreDecision::MissingMatch => Err(io::Error::other(
                "Actions restore did not succeed or supplied no matched cache",
            )),
            RestoreDecision::WrongPartition => Err(io::Error::other(
                "Actions seed is outside the selected partition",
            )),
            RestoreDecision::MissingDirectory => Err(io::Error::other(
                "native Actions cache directory is unavailable",
            )),
            RestoreDecision::Accepted => {
                let lake = lake.as_ref().expect("open packages has a parent");
                write_record(
                    lake,
                    ".stratalint-lean-cache-stamp.json",
                    &[
                        ("schema", "stratalint-lean-cache-v2"),
                        ("mathlib_revision", &snapshot.revision),
                        ("os", snapshot.system),
                        ("arch", snapshot.arch),
                    ],
                )
            }
        };
        if let Err(reason) = result {
            if let Some(lake) = &lake {
                discard_packages(lake)?;
            }
            receipt("dependency", "miss", &[("reason", &reason.to_string())]);
            return Ok(());
        }

        if let Some(record) = packages
            .as_ref()
            .and_then(|dir| read_record(dir, ".stratalint-actions-inputs.json"))
        {
            if let Some(digest) = record["inputs_sha256"].as_str().filter(|s| {
                s.len() == 64
                    && s.bytes()
                        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            }) {
                // The digest permits a later save to reuse the snapshot. A missing marker still leaves a usable restore.
                let _ = ensure_child(&repo, "build")
                    .and_then(|dir| ensure_child(&dir, "lean-cache"))
                    .and_then(|dir| {
                        write_record(
                            &dir,
                            RECORD,
                            &[
                                ("snapshot_key", &snapshot.key),
                                ("matched_key", key),
                                ("inputs_sha256", digest),
                            ],
                        )
                    });
            }
        }
        let partition = format!(
            "{}/{}-{}",
            snapshot.revision, snapshot.system, snapshot.arch
        );
        receipt(
            "dependency",
            "restored",
            &[
                ("key", key),
                ("partition", &partition),
                ("transport", "actions-native"),
            ],
        );
        Ok(())
    }
}
