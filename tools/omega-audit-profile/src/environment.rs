use crate::{policy, Plan, Result};
use serde::Deserialize;
use std::{
    collections::BTreeSet,
    ffi::OsStr,
    fs,
    io::{self, BufRead, BufReader, Write},
    path::Path,
};

#[derive(Deserialize)]
struct ScheduledUnit {
    module: String,
    kind: String,
    backend: Option<String>,
}

pub(super) fn run(plan: &Path, assignment: &Path, allowance: &OsStr, targets: &Path) -> Result<()> {
    let seconds: u64 = allowance
        .to_str()
        .ok_or("invalid worker allowance")?
        .parse()?;
    let plan: Plan = serde_json::from_slice(&fs::read(plan)?)?;
    let keys: Vec<String> = serde_json::from_slice(&fs::read(assignment)?)?;
    let mut modules = BTreeSet::new();
    let mut cached = false;
    for key in &keys {
        let raw = plan
            .compiler_dag
            .units
            .get(key)
            .ok_or_else(|| format!("unknown scheduled unit {key}"))?;
        let unit: ScheduledUnit = serde_json::from_str(raw.get())?;
        if !cached {
            let audit = unit.kind == "audit";
            let backend = if audit {
                ""
            } else {
                unit.backend
                    .as_deref()
                    .ok_or("missing scheduled unit backend")?
            };
            cached = policy::uses_omega_cache(audit, backend.as_bytes());
        }
        let root = unit.module.split('.').next().unwrap_or_default();
        if policy::is_project_root(root.as_bytes()) {
            modules.insert(unit.module);
        }
    }
    let parent = targets
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut file = tempfile::NamedTempFile::new_in(parent)?;
    for module in &modules {
        writeln!(file, "{module}")?;
    }
    file.persist(targets)?;
    let mut output = io::stdout().lock();
    writeln!(output, "seconds={seconds}")?;
    writeln!(output, "install-release={}", !keys.is_empty())?;
    writeln!(output, "use-omega-cache={cached}")?;
    if !modules.is_empty() {
        writeln!(output, "targets-file={}", targets.display())?;
    }
    Ok(())
}

pub(super) fn compiler_version(path: &Path) -> Result<()> {
    if !path.is_file() {
        return Ok(());
    }
    let file = match fs::File::open(path) {
        Ok(file) => file,
        Err(_) => return Ok(()),
    };
    // The workflow reads one newline-terminated field with Bash read -r.
    let mut line = Vec::new();
    if BufReader::new(file).read_until(b'\n', &mut line).is_err() || line.pop() != Some(b'\n') {
        return Ok(());
    }
    line.retain(|&byte| byte != 0);
    let is_field_byte = |byte: &u8| !matches!(byte, b' ' | b'\t');
    if let (Some(first), Some(last)) = (
        line.iter().position(is_field_byte),
        line.iter().rposition(is_field_byte),
    ) {
        let version = &line[first..=last];
        let (prefix, revision) = version.split_at(version.len().min("lean-modules-".len()));
        if policy::compiler_cache_version(prefix, revision) {
            writeln!(
                io::stdout().lock(),
                "compiler-version={}",
                std::str::from_utf8(version)?
            )?;
        }
    }
    Ok(())
}
