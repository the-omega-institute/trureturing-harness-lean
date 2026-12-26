//! Produce module archives under the prebuilt supervisor. Only return captured
//! coordinates for aggregation if both independent observations agree.
#![cfg(not(verus_keep_ghost))]
use crate::receipt::{Result, Snapshot};
use crate::{discovery, inventory, lake, policy, scope, writer};
use rustix::system::uname;
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{Read, Seek, Write};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::process::Command;

// Compare the capture with the validated request. Equal before/after replies
// alone would admit a reader that consistently omitted a required file.
fn complete(request: &Value, reply: &Value) -> bool {
    let Some(files) = reply["files"].as_object() else {
        return false;
    };
    let Some(environment) = reply["execution"]["environment"].as_object() else {
        return false;
    };
    let sources = |key: &str| {
        request["scope"][key]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|row| row["source_path"].as_str())
    };
    let members: BTreeSet<_> = sources("modules").collect();
    let paths: BTreeSet<_> = sources("dependencies")
        .chain(
            request["config_inputs"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Value::as_str),
        )
        .collect();
    let selected = request["utilities"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|row| {
            row["modulePath"]
                .as_str()
                .is_some_and(|name| members.contains(name))
        });
    let Some(utilities) = reply["utilities"].as_array() else {
        return false;
    };
    let Some(keys) = request["execution"]["environment"].as_array() else {
        return false;
    };
    utilities.iter().eq(selected)
        && environment.len() == keys.len()
        && keys.iter().all(|k| {
            k.as_str()
                .and_then(|name| environment.get(name))
                .is_some_and(Value::is_string)
        })
        && files.len() == paths.len()
        && files.iter().all(|(name, digest)| {
            paths.contains(name.as_str())
                && digest
                    .as_str()
                    .is_some_and(|v| policy::lower_hex(v.as_bytes(), 64))
        })
}

pub(super) struct Inputs {
    host: PathBuf,
    selector: PathBuf,
    scope: PathBuf,
    utility: PathBuf,
}

impl Inputs {
    pub(super) fn load(dir: &Path, observed: &mut Snapshot) -> Result<Self> {
        if !dir.is_absolute() || dir.canonicalize()? != dir {
            return Err("expected physical discovery directory".into());
        }
        let inputs = Self {
            host: std::env::current_dir()?.canonicalize()?,
            selector: discovery::selector()?,
            scope: dir.join("selected-modules.json"),
            utility: dir.join("utility-input.json"),
        };
        observed.track(&inputs.scope)?;
        observed.track(&inputs.utility)?;
        observed.track(&inputs.selector)?;
        Ok(inputs)
    }

    pub(super) fn selector(&self) -> &Path {
        &self.selector
    }

    // Reopen both files and expand the current registration on every capture.
    // The supplied input directory stays private to the caller throughout.
    pub(super) fn capture(&self, roots: &str) -> Result<Value> {
        self.capture_with_utilities(roots).map(|(value, _)| value)
    }

    // Direct extraction needs the full first document from this same
    // observation. The installed capture returns only member utilities.
    pub(super) fn capture_with_utilities(&self, roots: &str) -> Result<(Value, Value)> {
        let inventory = inventory::load(&self.host)?;
        let scope = scope::validated_against(&inventory, roots, &writer::read_scope(&self.scope)?)?;
        let mut data = Vec::new();
        writer::read_scope(&self.utility)?.read_to_end(&mut data)?;
        let utilities = lake::parse(&data)?;
        writer::validate_utilities(&utilities, &json!([]))?;
        let ordered = utilities
            .as_array()
            .ok_or("expected a utility array")?
            .windows(2)
            .all(|w| w[0]["modulePath"].as_str() < w[1]["modulePath"].as_str());
        if !ordered {
            return Err("invalid discovery utility order".into());
        }
        let execution = inventory
            .execution
            .ok_or("scoped report execution inputs must be registered")?;
        let os = uname();
        let platform = json!({"system":os.sysname().to_str()?,"machine":os.machine().to_str()?});
        let mut request = json!({
            "scope": scope,
            "config_inputs": inventory.config,
            "utilities": utilities,
            "execution": execution,
            "platform": platform
        });
        let mut input = tempfile::tempfile()?;
        serde_json::to_writer(&mut input, &request)?;
        input.write_all(b"\n")?;
        input.rewind()?;
        let result = Command::new(&self.selector)
            .args(["--capture-inputs", "--"])
            .arg(&self.host)
            .stdin(input)
            .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
            .output()?;
        if !result.status.success() {
            let message = String::from_utf8_lossy(&result.stderr);
            return Err(if message.trim().is_empty() {
                "scoped input error".into()
            } else {
                message.trim().into()
            });
        }
        let value = lake::parse(&result.stdout)?;
        // The pinned reader owns hashing and environment observations.
        // Require its scoped envelope even if both invocations returned junk.
        if value.as_object().is_none_or(|m| m.len() != 6)
            || value["schema"] != "stratalint-scoped-lean-report-v2"
            || value["report_format"] != "stratalint-raw-lean-report-v4"
            || value["scope"] != request["scope"]
            || value["execution"].as_object().is_none_or(|m| m.len() != 4)
            || value["execution"]["platform"] != platform
            || value["execution"]["toolchain"] != request["execution"]["toolchain"]
            || value["execution"]["tools"] != request["execution"]["tools"]
            || !complete(&request, &value)
        {
            return Err("invalid scoped input capture".into());
        }
        Ok((value, request["utilities"].take()))
    }
}

pub(super) fn run(raw: &OsStr, dir: &Path, work: &Path) -> Result<i32> {
    build(raw, dir, work, None, || Ok(()))
}

pub(super) fn build(
    raw: &OsStr,
    dir: &Path,
    work: &Path,
    lake: Option<&Path>,
    before_build: impl FnOnce() -> Result<()>,
) -> Result<i32> {
    let roots = raw.to_str().ok_or("invalid scope roots")?;
    if !work.is_absolute() || work.try_exists()? || work.is_symlink() {
        return Err("expected physical discovery and new absolute work paths".into());
    }
    let mut observed = Snapshot::default();
    let inputs = Inputs::load(dir, &mut observed)?;
    let mut command = discovery::prebuilt(&inputs.host, lake)?;
    let before = inputs.capture(roots)?;
    before_build()?;
    observed.unchanged()?;
    fs::DirBuilder::new().mode(0o700).create(work)?;
    let logs = work.canonicalize()?;
    let mut selected = File::create_new(logs.join("selected-modules.json"))?;
    std::io::copy(&mut writer::read_scope(&inputs.scope)?, &mut selected)?;
    command
        .args(["build", ":moduleReports"])
        .env("STRATALINT_INSPECTOR_SCOPE_FILE", &inputs.scope)
        .env("STRATALINT_INSPECTOR_UTILITY_INPUT", &inputs.utility);
    for (key, name) in [
        ("STRATALINT_INSPECTOR_MODULE_WORK", "module-work.jsonl"),
        ("STRATALINT_INSPECTOR_ACTIVITY", "native-work.jsonl"),
        ("STRATALINT_INSPECTOR_PHASES", "native-phases.jsonl"),
    ] {
        let path = logs.join(name);
        File::create_new(&path)?;
        command.env(key, path);
    }
    let code = discovery::phase("report", &logs, &mut command)?;
    if code != 0 {
        return Ok(code);
    }
    observed.unchanged()?;
    let after = inputs.capture(roots)?;
    if !policy::accept_capture(code, observed.unchanged().is_ok(), before == after) {
        return Err("scoped inputs changed during report production".into());
    }
    let mut saved = tempfile::NamedTempFile::new_in(&logs)?;
    serde_json::to_writer(&mut saved, &before)?;
    saved.write_all(b"\n")?;
    saved.persist_noclobber(logs.join("captured-inputs.json"))?;
    Ok(0)
}
