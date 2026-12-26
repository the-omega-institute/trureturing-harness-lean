//! Scope discovery under the caller's existing prebuilt reader lock.
#![cfg(not(verus_keep_ghost))]

use crate::receipt::{Result, Session};
use crate::{compiler, discovery, inventory::Inventory, lake, policy, scope, writer};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

// Keep the ordered flags and compiler inputs in the session. Only the
// report graph uses the sorted unique names from the compiled imports.
pub(super) type Header = ((bool, Vec<compiler::Import>), (Option<String>, [String; 6]));
type Reply = (Value, Option<PathBuf>, Option<Header>);

fn resolve(
    session: &mut Session,
    name: &str,
    required: bool,
    row: Reply,
) -> Result<Option<(PathBuf, BTreeSet<String>)>> {
    let (location, source, header) = row;
    let member = location["workspace"]
        .as_bool()
        .ok_or("missing workspace membership")?;
    let target = location["target"]
        .as_bool()
        .ok_or("missing workspace target selection")?;
    let olean = location["olean"].as_str().map(PathBuf::from);
    let declared = location["source"].as_str().map(PathBuf::from);
    session.observe_location(name, location)?;
    use policy::Resolution;
    match policy::resolve_module(
        required,
        member,
        target,
        olean.is_some(),
        source.is_some() && declared.is_some(),
        header.is_some(),
    ) {
        Resolution::Skip => return Ok(None),
        Resolution::Reject => {
            return Err(format!("missing prepared target or stale compiled imports: {name}").into())
        }
        Resolution::Traverse => (),
    }
    let source = source.ok_or("missing source")?;
    let declared = declared.ok_or("missing module declaration")?;
    let olean = olean.ok_or("missing compiled module")?;
    if !source.is_absolute()
        || !source.is_file()
        || declared.canonicalize()? != source
        || !olean.is_file()
    {
        return Err(format!("invalid compiled module paths: {name}").into());
    }
    session.track(&source)?;
    if declared != source {
        session.track(&declared)?;
    }
    session.track(&olean)?;
    let header = header.ok_or("missing compiled header")?;
    let ((_, imports), (platform, config)) = &header;
    if !platform
        .iter()
        .chain(config)
        .all(|item| lake::valid_hash(item))
        || imports.iter().any(|(dep, ..)| dep.is_empty())
    {
        return Err(format!("invalid scope header: {name}").into());
    }
    let names = imports.iter().map(|(dep, ..)| dep.clone()).collect();
    session.scoped.insert(name.to_owned(), header);
    Ok(Some((source, names)))
}

fn closure(
    session: &mut Session,
    roots: &[&str],
    inventory: &Inventory,
    utilities: &Value,
    inputs: &Value,
) -> Result<Value> {
    // The paired utility parser already checked these field types. Multiple
    // claims may apply to a registered path. Root inputs are a map by path.
    let mut claims = BTreeMap::<&str, BTreeSet<&str>>::new();
    for row in utilities.as_array().ok_or("missing utilities")? {
        claims
            .entry(row["modulePath"].as_str().ok_or("missing module path")?)
            .or_default()
            .insert(row["claimModule"].as_str().ok_or("missing claim")?);
    }
    let mut extra = BTreeMap::new();
    for row in inputs.as_array().ok_or("missing root inputs")? {
        extra.insert(
            row["modulePath"].as_str().ok_or("missing module path")?,
            row["inputModules"].as_array().ok_or("missing modules")?,
        );
    }
    let mut required: BTreeSet<_> = roots.iter().map(|s| s.to_string()).collect();
    let mut pending: BTreeSet<_> = required.clone();
    let mut excluded = BTreeSet::new();
    let mut dependencies = BTreeMap::new();
    while !pending.is_empty() {
        let requests: Vec<_> = std::mem::take(&mut pending)
            .into_iter()
            .filter_map(|name| {
                let force = required.contains(&name);
                policy::query_module(
                    session.scoped.contains_key(&name),
                    force,
                    excluded.contains(&name),
                )
                .then_some((name, force))
            })
            .collect();
        for batch in requests.chunks(128) {
            let rows: Vec<Reply> =
                serde_json::from_value(session.query(json!(["scope-modules", batch]))?)?;
            if !policy::scope_batch(batch.len(), rows.len()) {
                return Err("incomplete compiled scope reply".into());
            }
            for ((name, force), reply) in batch.iter().zip(rows) {
                let Some((source, imports)) = resolve(session, name, *force, reply)? else {
                    excluded.insert(name.clone());
                    continue;
                };
                // External packages may themselves import project modules.
                pending.extend(imports.iter().cloned());
                let Ok(relative) = source.strip_prefix(&session.root) else {
                    continue;
                };
                if relative.starts_with(".lake") {
                    continue;
                }
                let path = relative.to_str().ok_or("invalid source path")?;
                if inventory.modules.contains_key(name) {
                    let mut require = |dep: &str| {
                        required.insert(dep.to_owned());
                        pending.insert(dep.to_owned());
                    };
                    for dep in claims.get(path).into_iter().flatten() {
                        require(dep);
                    }
                    if roots.binary_search(&name.as_str()).is_ok() {
                        for dep in extra.get(path).into_iter().flat_map(|rows| rows.iter()) {
                            require(dep.as_str().ok_or("invalid root input")?);
                        }
                    }
                }
                dependencies.insert(
                    name.clone(),
                    json!({"module":name,"source_path":path,"imports":imports}),
                );
            }
        }
    }
    if !required
        .iter()
        .all(|name| session.scoped.contains_key(name))
    {
        return Err("missing required compiled target".into());
    }
    let modules: Vec<_> = dependencies
        .iter()
        .filter(|(name, _)| inventory.modules.contains_key(*name))
        .map(|(_, row)| row)
        .collect();
    Ok(
        json!({"roots":roots,"modules":modules,"dependencies":dependencies.values().collect::<Vec<_>>() }),
    )
}

fn local_phase<T>(name: &str, logs: &Path, task: impl FnOnce() -> Result<T>) -> Result<T> {
    writeln!(
        io::stderr(),
        "LEAN_INSPECTOR_PHASE phase={name} status=started"
    )?;
    File::create_new(logs.join(format!("{name}.stderr.log")))?;
    let result = task();
    writeln!(
        File::create_new(logs.join(format!("{name}.exit.log")))?,
        "{}",
        i32::from(result.is_err())
    )?;
    let value = result?;
    writeln!(
        io::stderr(),
        "LEAN_INSPECTOR_PHASE phase={name} status=completed exit=0"
    )?;
    Ok(value)
}

// The caller owns the open session and the private directory. Retain
// the same observations for any later capture before completing the read.
pub(super) fn discover(session: &mut Session, roots: &[&str], dir: &Path) -> Result<i32> {
    session.track(&session.root.join(crate::inventory::DECLARATION))?;
    let inventory = discovery::registered(&session.root, roots)?;
    let logs = dir.join("logs");
    let mut cmd = Command::new(discovery::tool("TRURETURING_COMPILER_PUBLICATION")?);
    cmd.env_remove("STRATALINT_INSPECTOR_SCOPE_FILE")
        .env_remove("STRATALINT_INSPECTOR_UTILITY_INPUT")
        .args([
            "lean-utility-input",
            "--with-scope",
            "--targets",
            &roots.join(" "),
        ]);
    let code = discovery::phase("utility", &logs, &mut cmd)?;
    if code != 0 {
        return Ok(code);
    }
    let pair = logs.join("utility.stdout.log");
    let utility = dir.join("utility-input.json");
    let input = logs.join("utility-scope.stdout.log");
    let (utilities, inputs) = local_phase("utility-scope", &logs, || {
        let documents = writer::utility_input(&writer::read_scope(&pair)?, &utility, Some(&input))?;
        fs::remove_file(&pair)?;
        io::copy(
            &mut writer::read_scope(&utility)?,
            &mut File::create_new(&pair)?,
        )?;
        Ok(documents)
    })?;
    session.track(&utility)?;
    session.track(&input)?;
    let selection = dir.join("selected-modules.json");
    local_phase("scope", &logs, || {
        File::create_new(logs.join("scope.stdout.log"))?;
        let rows = closure(session, roots, &inventory, &utilities, &inputs)?;
        discovery::save(&selection, &rows)
    })?;
    session.track(&selection)?;
    scope::validated(
        &session.root,
        &roots.join(" "),
        &writer::read_scope(&selection)?,
    )?;
    Ok(0)
}

pub(super) fn run(raw: &OsStr, destination: &Path, direct: bool) -> Result<i32> {
    let roots = discovery::parse_roots(raw)?;
    discovery::check_destination(destination)?;
    // Keep the shared candidate guard through reader collection and rename.
    let mut guard = None;
    let mut session = Session::read_only()?;
    discovery::in_private_dir(destination, |dir| {
        let code = discover(&mut session, &roots, dir)?;
        if code == 0 {
            if direct {
                crate::direct::prepare(
                    &mut session,
                    &roots.join(" "),
                    dir,
                    destination,
                    &mut guard,
                )?;
            }
            session.finish_read()?;
        }
        Ok(code)
    })
}
