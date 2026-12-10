#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod policy;
mod restore;

#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::env;
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::fs::{self, OpenOptions};
#[cfg(not(verus_keep_ghost))]
use std::io::Write;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, ExitCode};

#[cfg(not(verus_keep_ghost))]
const MANIFEST: &str = "Meta/ci-cache-paths.json";
#[cfg(not(verus_keep_ghost))]
const DEPENDENCY: &str = ".lake/packages";
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Registration {
    schema_version: serde_json::Value,
    layers: Layers,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Layers {
    dependency: Option<Box<serde_json::value::RawValue>>,
    project: Option<Box<serde_json::value::RawValue>>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Filemap {
    files: Vec<toml::Table>,
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn valid_archive_path(path: &str, base: &str) -> bool {
    path.strip_prefix(base)
        .is_some_and(|suffix| policy::archive_root_boundary(suffix.as_bytes()))
        && path.bytes().all(policy::archive_path_byte)
        && path.split('/').all(|part| !matches!(part, "" | "." | ".."))
}

#[cfg(not(verus_keep_ghost))]
fn checked_paths(mut paths: Vec<String>, base: &str) -> Result<Vec<String>> {
    if paths.is_empty() {
        return Err(format!("missing archive paths under {base}").into());
    }
    for path in &paths {
        if !valid_archive_path(path, base) {
            return Err(format!("invalid archive path under {base}: {path}").into());
        }
    }
    paths.sort();
    if paths.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(format!("duplicate archive path under {base}").into());
    }
    Ok(paths)
}

#[cfg(not(verus_keep_ghost))]
struct ArchivePaths {
    dependency: Option<Vec<String>>,
    project: Option<Vec<String>>,
}

#[cfg(not(verus_keep_ghost))]
fn archive_paths(root: &Path, mode: policy::ProjectKeys) -> Result<ArchivePaths> {
    let map: Filemap = toml::from_str(&fs::read_to_string(root.join("Meta/FILEMAP.toml"))?)?;
    let entries = map
        .files
        .iter()
        .filter(|row| row.get("pattern").and_then(toml::Value::as_str) == Some(MANIFEST));
    if entries.count() != 1 {
        return Err("cache path manifest must have one literal FILEMAP entry".into());
    }
    registered_paths(&fs::read(root.join(MANIFEST))?, mode)
}

#[cfg(not(verus_keep_ghost))]
fn registered_paths(contents: &[u8], mode: policy::ProjectKeys) -> Result<ArchivePaths> {
    let (check_project, emit_project) = policy::project_outputs(mode);
    if check_project {
        let document: std::collections::BTreeMap<String, &serde_json::value::RawValue> =
            serde_json::from_slice(contents)?;
        if !document
            .get("layers")
            .is_some_and(|raw| raw.get().starts_with('{'))
        {
            return Err("expected a cache registration object with a layers object".into());
        }
    }
    let registration: Registration = serde_json::from_slice(contents)?;
    let version = registration.schema_version;
    let schema_one = if check_project {
        // The host's full registration reader compares the decoded JSON value to 1.
        version.as_f64() == Some(1.0) || version.as_bool() == Some(true)
    } else {
        version.as_u64() == Some(1)
    };
    if !schema_one {
        return Err("expected cache path schema 1".into());
    }
    let dependency = if policy::selects_dependency(mode) {
        let raw = registration
            .layers
            .dependency
            .ok_or("missing dependency paths")?;
        Some(checked_paths(serde_json::from_str(raw.get())?, DEPENDENCY)?)
    } else {
        None
    };
    let project = if check_project {
        let raw = registration.layers.project.ok_or("missing project paths")?;
        let paths = checked_paths(serde_json::from_str(raw.get())?, ".lake/build")?;
        emit_project.then_some(paths)
    } else {
        None
    };
    Ok(ArchivePaths {
        dependency,
        project,
    })
}

#[cfg(not(verus_keep_ghost))]
fn revision(value: &str) -> bool {
    value.len() == 40
        && value
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

#[cfg(not(verus_keep_ghost))]
fn mathlib(root: &Path) -> Result<String> {
    let manifest: serde_json::Value =
        serde_json::from_slice(&fs::read(root.join("lake-manifest.json"))?)?;
    let packages = manifest["packages"]
        .as_array()
        .ok_or("manifest needs a package list")?;
    if !packages.iter().all(serde_json::Value::is_object) {
        return Err("invalid Lake package".into());
    }
    let mut matches = packages.iter().filter(|p| p["name"] == "mathlib");
    let rev = matches
        .next()
        .and_then(|p| p["rev"].as_str())
        .filter(|s| revision(s));
    if matches.next().is_some() {
        return Err("ambiguous mathlib dependency".into());
    }
    Ok(rev.ok_or("missing resolved mathlib revision")?.to_owned())
}

#[cfg(not(verus_keep_ghost))]
fn variable(key: &str) -> String {
    env::var(key).unwrap_or_default()
}

#[cfg(not(verus_keep_ghost))]
fn save_allowed() -> bool {
    let event = variable("GITHUB_EVENT_NAME");
    let reference = variable("GITHUB_REF");
    let branch = reference == "refs/heads/dev"
        || reference
            .strip_prefix("refs/heads/integration-")
            .is_some_and(|tail| {
                !tail.is_empty()
                    && tail
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b"._/-".contains(&b))
            });
    let commit = variable("STRATALINT_CACHE_SOURCE_COMMIT");
    let bound = variable("STRATALINT_CACHE_SOURCE_VALIDATED") == "true"
        && reference == variable("STRATALINT_CACHE_SOURCE_REF")
        && revision(&commit)
        && commit.bytes().any(|b| b != b'0')
        && commit == variable("STRATALINT_CACHE_CHECKED_OUT_SHA");
    policy::save_allowed(
        variable("STRATALINT_CACHE_WRITES") == "true",
        variable("STRATALINT_CHECK_SUCCEEDED") == "true",
        branch,
        event == "push",
        variable("GITHUB_REF_PROTECTED") == "true",
        event == "workflow_dispatch",
        bound,
    )
}

#[cfg(not(verus_keep_ghost))]
fn decimal(key: &str) -> Result<String> {
    let raw = variable(key);
    if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("expected decimal {key}").into());
    }
    Ok(raw)
}

#[cfg(not(verus_keep_ghost))]
struct Snapshot {
    revision: String,
    system: &'static str,
    arch: &'static str,
    suffix: String,
}

#[cfg(not(verus_keep_ghost))]
impl Snapshot {
    fn read(root: &Path) -> Result<Self> {
        let revision = mathlib(root)?;
        let run = decimal("GITHUB_RUN_ID")?;
        let attempt = decimal("GITHUB_RUN_ATTEMPT")?;
        let system = match env::consts::OS {
            "macos" => "darwin",
            os => os,
        };
        let arch = match env::consts::ARCH {
            "aarch64" => "arm64",
            "x86_64" => "x64",
            arch => arch,
        };
        Ok(Self {
            revision,
            system,
            arch,
            suffix: format!("{run}-{attempt}"),
        })
    }

    fn prefix(&self, generation: &str) -> String {
        format!(
            "lean-{generation}-{}-{}-{}-",
            self.revision, self.system, self.arch
        )
    }

    fn key(&self, prefix: &str) -> String {
        format!("{prefix}{}", self.suffix)
    }
}

#[cfg(not(verus_keep_ghost))]
fn keys(root: &Path, mode: policy::ProjectKeys) -> Result<()> {
    let snapshot = Snapshot::read(root)?;
    let Snapshot {
        revision: rev,
        system,
        arch,
        ..
    } = &snapshot;
    let paths = archive_paths(root, mode)
        .map_err(|error| format!("cache path registration {MANIFEST}: {error}"))?;
    let platform = format!("{system}-{arch}");
    let elan_prefix = format!("elan-pinned-{platform}");
    let elan = Command::new("chrono-cache")
        .arg("file-key")
        .arg("--host-root")
        .arg(root)
        .arg(&elan_prefix)
        .arg("lean-toolchain")
        .output()?;
    if !elan.status.success() {
        return Err(String::from_utf8_lossy(&elan.stderr).into_owned().into());
    }
    let elan = std::str::from_utf8(&elan.stdout)?
        .strip_suffix('\n')
        .ok_or("missing file-key result")?;
    let digest = elan
        .strip_prefix(&format!("{elan_prefix}-"))
        .ok_or("unexpected file-key prefix")?;
    if digest.len() != 64
        || !digest
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return Err("invalid file-key digest".into());
    }
    let mut fields = format!("mathlib_revision={rev}\nos={system}\narch={arch}\npartition={rev}/{platform}\nsave_allowed={}\nrelease_prefix=lean-cache-v2-{rev}-{platform}-\nelan_key={elan}\n", save_allowed());
    let layers = [
        ("dependency", "dependency-v4", DEPENDENCY, paths.dependency),
        ("project", "project-push", ".lake/build", paths.project),
    ];
    for (layer, generation, path, selection) in &layers {
        if selection.is_some() {
            let prefix = snapshot.prefix(generation);
            let key = snapshot.key(&prefix);
            fields.push_str(&format!(
                "{layer}_restore_prefix={prefix}\n{layer}_key={key}\n{layer}_path={path}\n"
            ));
        }
    }
    let mut actions = fields.clone();
    let mut stdout = fields;
    for (layer, _, _, selection) in layers {
        let Some(paths) = selection else { continue };
        let joined = paths.join("\n");
        let delimiter = format!("STRATALINT_{:x}", Sha256::digest(joined.as_bytes()));
        actions.push_str(&format!(
            "{layer}_archive_path<<{delimiter}\n{joined}\n{delimiter}\n"
        ));
        stdout.push_str(&format!(
            "{layer}_archive_path={}\n",
            serde_json::to_string(&paths)?
        ));
    }
    if let Some(path) = env::var_os("GITHUB_OUTPUT").filter(|p| !p.is_empty()) {
        OpenOptions::new()
            .append(true)
            .create(true)
            .open(path)?
            .write_all(actions.as_bytes())?;
    }
    print!("{stdout}");
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let res = match args.as_slice() {
        [command, flag, root, options @ ..] if command == "keys" && flag == "--repository" => {
            let mode = match options {
                [] => policy::ProjectKeys::Omit,
                [option] if option == "--check-project-paths" => policy::ProjectKeys::CheckPaths,
                [option] if option == "--with-project" => policy::ProjectKeys::Emit,
                [flag, layer] if flag == "--layer" => match layer.to_str() {
                    Some("project") => policy::ProjectKeys::Only,
                    Some("dependency") => policy::ProjectKeys::Omit,
                    _ => {
                        eprintln!("invalid choice for --layer (expected dependency or project)");
                        return ExitCode::from(2);
                    }
                },
                _ => {
                    eprintln!("usage: trureturing-dependency-cache keys --repository DIR [--check-project-paths|--with-project|--layer LAYER]");
                    return ExitCode::from(2);
                }
            };
            keys(Path::new(root), mode).map(|()| ExitCode::SUCCESS)
        }
        [command, flag, root, key_flag, key, outcome_flag, outcome, project @ ..]
            if command == "restore" && flag == "--repository" && key_flag == "--dependency-key"
                && outcome_flag == "--dependency-outcome" => {
                    restore::from_args(Path::new(root), key, outcome, project).map(|()| ExitCode::SUCCESS)
                }
        [command, flag, root] if command == "release-handoff" && flag == "--repository" => {
            restore::release_handoff(Path::new(root))
        }
        _ => Err("usage: trureturing-dependency-cache release-handoff --repository DIR, keys --repository DIR [--check-project-paths|--with-project|--layer LAYER], or restore --repository DIR --dependency-key KEY --dependency-outcome OUTCOME [--project-key KEY --project-outcome OUTCOME]".into()),
    };
    match res {
        Ok(code) => code,
        Err(e) => {
            eprintln!("CI_INPUT_FAILED {e}");
            ExitCode::from(2)
        }
    }
}

// Cargo exercises the executable's actual parser with the same accepted and
// rejected inputs that the command-boundary suite passes to the binary.
#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn command_suite() -> &'static str {
    include_str!("../../../tests/dependency_cache_keys.py")
}

#[cfg(test)]
mod admission_tests {
    use super::*;

    #[test]
    fn project_reads_only_its_selected_paths() {
        let project = r#""project":[".lake/build/z",".lake/build/a"]"#;
        for other in [
            "",
            r#","dependency":[".lake/packages"]"#,
            r#","dependency":1e400"#,
        ] {
            let document = format!(r#"{{"schema_version":1,"layers":{{{project}{other}}}}}"#);
            let selected =
                registered_paths(document.as_bytes(), policy::ProjectKeys::Only).unwrap();
            assert!(selected.dependency.is_none());
            assert_eq!(
                selected.project.unwrap(),
                [".lake/build/a", ".lake/build/z"]
            );
        }
    }

    #[test]
    fn project_rejects_bad_registration_shapes_and_paths() {
        for document in [
            r#"[1,{"project":[".lake/build"]}]"#,
            r#"{"schema_version":1,"layers":[null,[".lake/build"]]}"#,
            r#"{"schema_version":1,"layers":{"project":[".lake/packages"]}}"#,
            r#"{"schema_version":1,"layers":{"project":[".lake/build"],"project":[".lake/build"]}}"#,
            r#"{"schema_version":1,"layers":{"dependency":[".lake/packages"]}}"#,
            r#"{"schema_version":1,"layers":{"project":[".lake/build"],"judge":[]}}"#,
        ] {
            assert!(registered_paths(document.as_bytes(), policy::ProjectKeys::Only).is_err());
        }
    }

    #[test]
    fn command_suite_exercises_parser_boundaries() {
        let suite = command_suite();
        let literal = |name: &str| {
            suite
                .lines()
                .find_map(|line| line.strip_prefix(name))
                .expect("missing CLI fixture")
        };
        let accepted: String = serde_json::from_str(literal("ACCEPTED_INPUT = ")).unwrap();
        let rejected: Vec<String> = serde_json::from_str(literal("REJECTED_INPUTS = ")).unwrap();
        let accepts = |value: &str| valid_archive_path(value, DEPENDENCY);
        assert!(accepts(&accepted), "expected acceptance of {accepted:?}");
        assert!(!rejected.is_empty());
        for value in rejected {
            assert!(!accepts(&value), "expected rejection of {value:?}");
        }
    }
}
