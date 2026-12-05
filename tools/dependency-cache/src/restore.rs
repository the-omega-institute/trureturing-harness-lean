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

// Filename and entry type are observed in an opened report directory.
#[cfg_attr(verus_keep_ghost, verus_spec(remove => ensures remove == (
    file_or_link && ((stratalint && raw_report) || (!stratalint && (report_archive || inputs))))))]
fn remove_report(
    stratalint: bool,
    raw_report: bool,
    report_archive: bool,
    inputs: bool,
    file_or_link: bool,
) -> bool {
    file_or_link
        && if stratalint {
            raw_report
        } else {
            report_archive || inputs
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures selected == (no_shards && no_resume)))]
fn select_project_layer(no_shards: bool, no_resume: bool) -> bool {
    no_shards && no_resume
}

enum HandoffMode {
    AutoOrLegacy,
    Complete,
    Partial,
    None,
    ParallelOrRelease,
    Unknown,
}

enum HandoffDecision {
    Proceed,
    Reject,
    UnknownMode,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (matches!(result, HandoffDecision::UnknownMode) == (no_resume && matches!(mode, HandoffMode::Unknown))),
    (matches!(result, HandoffDecision::Proceed) == (if no_resume {
        match mode {
            HandoffMode::AutoOrLegacy => true,
            HandoffMode::Complete => shards && complete,
            HandoffMode::Partial => shards && incomplete && partial_sentinel,
            HandoffMode::None | HandoffMode::ParallelOrRelease => !has_build,
            HandoffMode::Unknown => false,
        }
    } else {
        resume_count && matches!(mode, HandoffMode::None | HandoffMode::Partial)
    }))
))]
fn handoff_decision(
    mode: HandoffMode,
    no_resume: bool,
    resume_count: bool,
    shards: bool,
    complete: bool,
    incomplete: bool,
    partial_sentinel: bool,
    has_build: bool,
) -> HandoffDecision {
    use HandoffDecision::*;
    let valid = if !no_resume {
        resume_count && matches!(mode, HandoffMode::None | HandoffMode::Partial)
    } else {
        match mode {
            HandoffMode::AutoOrLegacy => true,
            HandoffMode::Complete => shards && complete,
            HandoffMode::Partial => shards && incomplete && partial_sentinel,
            HandoffMode::None | HandoffMode::ParallelOrRelease => !has_build,
            HandoffMode::Unknown => return UnknownMode,
        }
    };
    if valid {
        Proceed
    } else {
        Reject
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{from_args, release_handoff};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{
        handoff_decision, remove_report, restore_decision, select_project_layer, HandoffDecision,
        HandoffMode, RestoreDecision,
    };
    use crate::{Result, Snapshot};
    use cap_fs_ext::DirExt;
    use cap_std::{ambient_authority, fs::Dir};
    use cap_tempfile::TempFile;
    use serde_json::Value;
    use std::{
        env,
        ffi::{OsStr, OsString},
        fs::OpenOptions,
        io,
        io::Write,
        path::Path,
    };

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
        // The Actions receipt and record format uses ASCII JSON, including surrogate pairs.
        let mut ascii = String::new();
        for unit in format!("{{{}}}", fields.join(", ")).encode_utf16() {
            if unit < 0x7f {
                ascii.push(unit as u8 as char);
            } else {
                use std::fmt::Write;
                write!(ascii, "\\u{unit:04x}").expect("writing to a string");
            }
        }
        ascii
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

    fn discard(lake: &Dir, name: &str) -> io::Result<()> {
        match lake.symlink_metadata(name) {
            Ok(meta) if meta.is_dir() => lake.remove_dir_all(name),
            Ok(_) => lake.remove_file(name),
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

    struct Action<'a> {
        key: &'a str,
        outcome: &'a str,
    }

    impl<'a> Action<'a> {
        fn parse(layer: &str, key: &'a OsStr, outcome: &'a OsStr) -> Result<Self> {
            let key = key
                .to_str()
                .ok_or("expected UTF-8 Actions restore inputs")?;
            let outcome = outcome
                .to_str()
                .ok_or("expected UTF-8 Actions restore inputs")?;
            if !matches!(
                outcome,
                "" | "success" | "failure" | "cancelled" | "skipped"
            ) {
                return Err(format!("invalid Actions {layer} restore outcome").into());
            }
            Ok(Self { key, outcome })
        }
    }

    fn positive_decimal(value: &str) -> bool {
        value
            .as_bytes()
            .first()
            .is_some_and(|b| matches!(b, b'1'..=b'9'))
            && value.bytes().all(|b| b.is_ascii_digit())
    }

    pub fn release_handoff(
        root: &Path,
        include_dependency: bool,
    ) -> Result<std::process::ExitCode> {
        use crate::variable;
        use std::process::ExitCode;
        let handoff = variable("HANDOFF");
        let available = variable("AVAILABLE");
        let complete = variable("COMPLETE");
        let resumed = variable("RESUMED");
        let mode = match handoff.as_str() {
            "auto" | "legacy" => HandoffMode::AutoOrLegacy,
            "complete" => HandoffMode::Complete,
            "partial" => HandoffMode::Partial,
            "none" => HandoffMode::None,
            "parallel" | "release" => HandoffMode::ParallelOrRelease,
            _ => HandoffMode::Unknown,
        };
        let build = root.join(".lake/build");
        let no_resume = resumed == "0";
        let sentinel = no_resume
            && matches!(mode, HandoffMode::Partial)
            && build
                .join("lib/lean/D5/S0/Tower/GoldenGapWord.olean")
                .metadata()
                .is_ok_and(|m| m.len() > 0);
        let has_build = no_resume
            && matches!(mode, HandoffMode::None | HandoffMode::ParallelOrRelease)
            && build.exists();
        match handoff_decision(
            mode,
            no_resume,
            positive_decimal(&resumed),
            positive_decimal(&available),
            complete == "true",
            complete == "false",
            sentinel,
            has_build,
        ) {
            HandoffDecision::Proceed => (),
            HandoffDecision::Reject => return Ok(ExitCode::FAILURE),
            HandoffDecision::UnknownMode => {
                eprintln!("LEAN_RELEASE_HANDOFF_ERROR invalid seed mode");
                return Ok(ExitCode::from(2));
            }
        }
        println!("LEAN_RELEASE_HANDOFF seed={handoff} available={available} complete={complete} resumed={resumed}");
        let dependency_key = variable("DEPENDENCY_KEY");
        let dependency_outcome = variable("DEPENDENCY_OUTCOME");
        let dependency = if include_dependency {
            Some(Action::parse(
                "dependency",
                dependency_key.as_ref(),
                dependency_outcome.as_ref(),
            )?)
        } else {
            None
        };
        let project_key = variable("PROJECT_KEY");
        let project_outcome = variable("PROJECT_OUTCOME");
        let project = if select_project_layer(available == "0", no_resume) {
            Some(Action::parse(
                "project",
                project_key.as_ref(),
                project_outcome.as_ref(),
            )?)
        } else {
            None
        };
        if dependency.is_some() || project.is_some() {
            restore(root, dependency, project)?;
        }
        if complete == "true" {
            // Shard completeness sets the flag after the native restore, including adopted preparations.
            let output = variable("GITHUB_ENV");
            if let Err(error) = OpenOptions::new()
                .create(true)
                .append(true)
                .open(output)
                .and_then(|mut file| file.write_all(b"STRATALINT_ACTIONS_CACHE_SEEDED=1\n"))
            {
                eprintln!("cannot append the complete seed flag: {error}");
                return Ok(ExitCode::FAILURE);
            }
        }
        Ok(ExitCode::SUCCESS)
    }

    pub fn from_args(
        root: &Path,
        key: &OsStr,
        outcome: &OsStr,
        remaining: &[OsString],
    ) -> Result<()> {
        let dependency = Action::parse("dependency", key, outcome)?;
        let project = match remaining {
            [] => None,
            [key_flag, key, outcome_flag, outcome]
                if key_flag == "--project-key" && outcome_flag == "--project-outcome" =>
            {
                Some(Action::parse("project", key, outcome)?)
            }
            _ => return Err("expected --project-key KEY --project-outcome OUTCOME".into()),
        };
        restore(root, Some(dependency), project)
    }

    fn restore(
        root: &Path,
        dependency: Option<Action<'_>>,
        project: Option<Action<'_>>,
    ) -> Result<()> {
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
        }
        if let Some(action) = dependency {
            if let Some(cache) = &cache {
                match cache.remove_file(RECORD) {
                    Ok(()) => (),
                    Err(e) if e.kind() == io::ErrorKind::NotFound => (),
                    Err(e) => return Err(e.into()),
                }
            }
            restore_layer(&repo, &snapshot, Layer::Dependency, action)?;
        }
        if let Some(action) = project {
            let accepted = restore_layer(&repo, &snapshot, Layer::Project, action)?;
            let flag = format!("STRATALINT_ACTIONS_CACHE_SEEDED={}\n", u8::from(accepted));
            if let Some(path) = env::var_os("GITHUB_ENV").filter(|p| !p.is_empty()) {
                OpenOptions::new()
                    .append(true)
                    .create(true)
                    .open(path)?
                    .write_all(flag.as_bytes())?;
            }
            print!("{flag}");
        }
        Ok(())
    }

    enum Layer {
        Dependency,
        Project,
    }

    fn restore_layer(
        repo: &Dir,
        snapshot: &Snapshot,
        layer: Layer,
        action: Action<'_>,
    ) -> Result<bool> {
        let (name, target, generation) = match layer {
            Layer::Dependency => ("dependency", "packages", "dependency-v4"),
            Layer::Project => ("project", "build", "project-push"),
        };
        let prefix = snapshot.prefix(generation);
        let requested = snapshot.key(&prefix);
        let mut fields = Vec::new();
        if matches!(layer, Layer::Project) {
            fields.extend([("requested_key", requested.as_str()), ("key", action.key)]);
        }
        if matches!(action.outcome, "" | "skipped") {
            fields.push(("reason", "Actions supplied no cache"));
            receipt(name, "miss", &fields);
            return Ok(false);
        }

        let lake = child(repo, ".lake")?;
        let directory = lake
            .as_ref()
            .and_then(|dir| dir.open_dir_nofollow(target).ok());
        let decision = restore_decision(
            action.outcome == "success",
            !action.key.is_empty(),
            matched_key(action.key, &prefix),
            directory.is_some(),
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
                let dir = directory.as_ref().expect("accepted directory");
                match layer {
                    Layer::Dependency => stamp_dependency(
                        repo,
                        lake.as_ref().expect("parent of accepted directory"),
                        dir,
                        snapshot,
                        &requested,
                        action.key,
                    ),
                    Layer::Project => discard_retired_reports(dir),
                }
            }
        };
        if let Err(reason) = result {
            if let Some(lake) = &lake {
                discard(lake, target)?;
            }
            let message = reason.to_string();
            fields.push(("reason", &message));
            receipt(name, "miss", &fields);
            return Ok(false);
        }

        if matches!(layer, Layer::Dependency) {
            fields.push(("key", action.key));
        }
        let partition = format!(
            "{}/{}-{}",
            snapshot.revision, snapshot.system, snapshot.arch
        );
        fields.extend([
            ("partition", partition.as_str()),
            ("transport", "actions-native"),
        ]);
        receipt(name, "restored", &fields);
        Ok(true)
    }

    fn discard_retired_reports(build: &Dir) -> io::Result<()> {
        for name in ["stratalint", "lean-inspector"] {
            let metadata = match build.symlink_metadata(name) {
                Ok(meta) => meta,
                Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                Err(e) => return Err(e),
            };
            if !metadata.is_dir() {
                continue;
            }
            let reports = build.open_dir_nofollow(name)?;
            for entry in reports.entries()? {
                let entry = entry?;
                let filename = entry.file_name();
                let bytes = filename.as_encoded_bytes();
                let kind = entry.file_type()?;
                if remove_report(
                    name == "stratalint",
                    bytes.starts_with(b"raw-lean-report.json"),
                    bytes.starts_with(b"report.zip"),
                    bytes == b"inputs.json",
                    kind.is_file() || kind.is_symlink(),
                ) {
                    reports.remove_file(filename)?;
                }
            }
        }
        Ok(())
    }

    fn stamp_dependency(
        repo: &Dir,
        lake: &Dir,
        packages: &Dir,
        snapshot: &Snapshot,
        requested: &str,
        key: &str,
    ) -> io::Result<()> {
        write_record(
            lake,
            ".stratalint-lean-cache-stamp.json",
            &[
                ("schema", "stratalint-lean-cache-v2"),
                ("mathlib_revision", &snapshot.revision),
                ("os", snapshot.system),
                ("arch", snapshot.arch),
            ],
        )?;
        if let Some(record) = read_record(packages, ".stratalint-actions-inputs.json") {
            if let Some(digest) = record["inputs_sha256"].as_str().filter(|s| {
                s.len() == 64
                    && s.bytes()
                        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            }) {
                // The digest permits a later save to reuse the snapshot. A missing marker still leaves a usable restore.
                let _ = ensure_child(repo, "build")
                    .and_then(|dir| ensure_child(&dir, "lean-cache"))
                    .and_then(|dir| {
                        write_record(
                            &dir,
                            RECORD,
                            &[
                                ("snapshot_key", requested),
                                ("matched_key", key),
                                ("inputs_sha256", digest),
                            ],
                        )
                    });
            }
        }
        Ok(())
    }
}
