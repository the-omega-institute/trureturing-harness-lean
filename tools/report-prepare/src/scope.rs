//! Check Lake's response inside the caller's writer lifetime. The Inspector
//! owns target selection and Lake owns the dependency closure.
#![cfg(not(verus_keep_ghost))]

use crate::inventory::{self, Object};
use crate::policy::{complete_membership, Member};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::io::{self, Seek, Write};
use std::os::fd::AsFd;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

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

pub fn run(host: &Path, request: &OsStr) -> io::Result<i32> {
    let request = request
        .to_str()
        .ok_or_else(|| invalid("invalid scope roots"))?;
    let selector = std::env::var_os("STRATALINT_LEAN_SCOPE_SELECTOR")
        .map(PathBuf::from)
        .filter(|path| path.is_absolute())
        .ok_or_else(|| invalid("an absolute STRATALINT_LEAN_SCOPE_SELECTOR is required"))?;
    // Use the very same bytes for validation and handoff. A file avoids a
    // blocked pipe if the selector fails without consuming a large request.
    let mut input = tempfile::tempfile()?;
    io::copy(&mut io::stdin().lock(), &mut input)?;
    input.rewind()?;
    let (result, _) = select(host, request, &mut Command::new(selector), input)?;
    if !result.status.success() {
        return Ok(crate::prepare::code(result.status));
    }
    // Stdout silently ignores EBADF, even on flush. A read-only output
    // descriptor must fail the handoff instead of claiming success.
    let output = io::stdout().as_fd().try_clone_to_owned()?;
    std::fs::File::from(output).write_all(&result.stdout)?;
    Ok(0)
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
