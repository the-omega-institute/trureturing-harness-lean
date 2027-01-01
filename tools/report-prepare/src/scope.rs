//! Check Lake's response inside the caller's writer lifetime. The Inspector
//! owns target selection and Lake owns the dependency closure.
#![cfg(not(verus_keep_ghost))]

use crate::inventory::{self, Object};
use crate::policy::{complete_membership, Member};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Seek};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

pub(crate) struct Workspace {
    pub reg: PathBuf,
    pub private: bool,
}

// The supervisor supplies this path and owns it through the callback's last
// reader. Its name alone grants no writer or installation authority. Keep
// host/tools depth so relative imports and shared Lake output resolve to host.
pub(crate) fn workspace(host: &Path) -> io::Result<Workspace> {
    let Some(raw) = std::env::var_os("TRURETURING_REPORT_WORKSPACE") else {
        return Ok(Workspace {
            reg: host.join("tools/lean-inspector-reg"),
            private: false,
        });
    };
    let workspace = PathBuf::from(raw);
    let invalid = || io::Error::other("expected a physical private report workspace");
    let parent = workspace.parent().ok_or_else(invalid)?;
    let absolute = workspace.is_absolute();
    let named = workspace.file_name() == Some(std::ffi::OsStr::new("lean-inspector-reg"));
    let located = parent.parent() == Some(host);
    let private = parent
        .file_name()
        .is_some_and(|name| name.to_string_lossy().starts_with(".lean-build-"));
    let directories = absolute
        && named
        && located
        && private
        && parent.symlink_metadata()?.is_dir()
        && workspace.symlink_metadata()?.is_dir();
    let physical =
        directories && parent.canonicalize()? == parent && workspace.canonicalize()? == workspace;
    if !crate::policy::private_report_workspace(
        absolute,
        named,
        located,
        private,
        directories,
        physical,
    ) {
        return Err(invalid());
    }
    Ok(Workspace {
        reg: workspace,
        private: true,
    })
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Scope {
    roots: Vec<String>,
    modules: Vec<Object<Row>>,
    dependencies: Vec<Object<Row>>,
}

#[derive(Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Row {
    module: String,
    source_path: String,
    imports: Vec<String>,
}

fn invalid(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

pub(crate) fn module_name(name: &str) -> bool {
    name.split('.').all(|segment| {
        let mut bytes = segment.bytes();
        matches!(bytes.next(), Some(b'a'..=b'z' | b'A'..=b'Z' | b'_'))
            && bytes.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\''))
    })
}

pub(crate) fn ordered(items: &[String]) -> bool {
    items.windows(2).all(|pair| pair[0] < pair[1])
}

fn rows(input: &[Object<Row>]) -> io::Result<BTreeMap<&str, &Row>> {
    if input.is_empty() {
        return Err(invalid("empty scoped membership"));
    }
    let mut paths = BTreeSet::new();
    let mut names = BTreeMap::new();
    for row in input {
        let name = row.module.as_str();
        if !module_name(name)
            || names
                .last_key_value()
                .is_some_and(|(last, _)| *last >= name)
            || !paths.insert(&row.source_path)
            || !ordered(&row.imports)
        {
            return Err(invalid("invalid scoped source or import order"));
        }
        names.insert(name, &row.0);
    }
    Ok(names)
}

pub(crate) fn roots(request: &str) -> io::Result<BTreeSet<&str>> {
    let roots: BTreeSet<_> = request
        .split(|c: char| c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c))
        .filter(|s| !s.is_empty())
        .collect();
    if roots.is_empty() || !roots.iter().all(|r| module_name(r)) {
        return Err(invalid("invalid scope roots"));
    }
    Ok(roots)
}

fn check(inventory: &inventory::Inventory, request: &str, scope: &Scope) -> io::Result<()> {
    let roots = roots(request)?;
    if !roots
        .iter()
        .copied()
        .eq(scope.roots.iter().map(String::as_str))
    {
        return Err(invalid("scoped roots do not match the independent request"));
    }

    let modules = rows(&scope.modules)?;
    let dependencies = rows(&scope.dependencies)?;
    let names: BTreeSet<_> = roots
        .iter()
        .chain(modules.keys())
        .chain(dependencies.keys())
        .copied()
        .collect();
    let mut members = Vec::with_capacity(names.len());
    for name in names {
        let report = modules.get(name);
        let dependency = dependencies.get(name);
        let path = inventory.modules.get(name);
        members.push(Member {
            requested: roots.contains(name),
            registered: path.is_some(),
            report: report.is_some(),
            dependency: dependency.is_some(),
            same_row: report == dependency,
            registered_path: report.is_some_and(|r| Some(&r.source_path) == path),
        });
    }
    if !complete_membership(&members) {
        return Err(invalid(
            "incomplete or inconsistent registered report membership",
        ));
    }
    // Every report row now has an identical dependency row.
    for row in dependencies.values() {
        inventory.check_source(&row.source_path)?;
    }
    Ok(())
}

// The pinned selector decides which imports to omit. Check the wire contract,
// explicit roots and target namespace before exposing any Lake arguments.
fn check_targets(scope: &Scope, output: &[u8]) -> io::Result<Vec<String>> {
    let targets: Vec<String> = serde_json::from_slice(output)?;
    let contains = |name: &str| {
        scope
            .dependencies
            .binary_search_by(|r| r.module.as_str().cmp(name))
            .is_ok()
    };
    let runtime = contains("LeanInformationAuditInterface.Contract.Catalog")
        || contains("LeanInformationAuditInterface.Contract.Registration");
    if !ordered(&targets)
        || !targets.iter().all(|t| {
            t.strip_prefix('+').is_some_and(|name| {
                contains(name) || (runtime && name == "LeanInformationAudit.TemplateEnrollment")
            })
        })
        || !scope
            .roots
            .iter()
            .all(|r| targets.binary_search(&format!("+{r}")).is_ok())
    {
        return Err(invalid(
            "invalid preparation targets from the scope selector",
        ));
    }
    Ok(targets)
}

pub(super) fn validated(
    host: &Path,
    request: &str,
    input: &std::fs::File,
) -> io::Result<Object<Scope>> {
    validated_against(&inventory::load(host)?, request, input)
}

pub(super) fn validated_against(
    inventory: &inventory::Inventory,
    request: &str,
    input: &std::fs::File,
) -> io::Result<Object<Scope>> {
    let scope: Object<Scope> = serde_json::from_reader(io::BufReader::new(input))?;
    check(inventory, request, &scope)?;
    Ok(scope)
}

pub(crate) fn select(
    host: &Path,
    request: &str,
    selector: &mut Command,
    mut input: std::fs::File,
) -> io::Result<(std::process::Output, Vec<String>)> {
    let scope = validated(host, request, &input)?;
    input.rewind()?;
    let result = selector
        .arg("--preparation-targets")
        .current_dir(host)
        .stdin(input)
        .stderr(Stdio::inherit())
        .output()?;
    let targets = if result.status.success() {
        check_targets(&scope, &result.stdout)?
    } else {
        Vec::new()
    };
    Ok((result, targets))
}
