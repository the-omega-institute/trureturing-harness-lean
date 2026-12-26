//! Ordered extraction inputs in the admitted reader session. A classification
//! key alone grants no authority to reuse a projection or a report.
#![cfg(not(verus_keep_ghost))]
use crate::receipt::{Result, Session};
use crate::{compiler, facts, inventory, lake, module_inputs::Input, publication};
use rustix::fs::FileType;
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;

const BASE: &str = ".lake/build/lean-inspector";
const FORMAT: &str = ".lake/build/lean-inspector/report-format";
pub(super) const ALGORITHM: &str = "stratalint-judge-input-types-v2";

#[derive(Serialize)]
struct Pending {
    module: String,
    classification: Value,
    #[serde(skip_serializing_if = "Option::is_none")]
    live: Option<crate::projection::Hit>,
    // The classified registry, if required, goes between these two fields.
    report_prefix: Vec<Value>,
    report_format: Value,
}

fn traces(session: &mut Session, modules: Vec<Input>) -> Result<Vec<Pending>> {
    if modules.is_empty() {
        return Ok(Vec::new());
    }
    let utility = |name: &str| format!("{BASE}/inputs/{name}.json");
    let mut roots = Vec::new();
    let mut sources = BTreeMap::new();
    let mut files = vec![session.root.join(FORMAT)];
    for m in &modules {
        roots.push(m.name.as_str());
        roots.extend(m.claim.as_deref());
        let source = session.root.join(&m.source);
        files.push(source.clone());
        sources.insert(m.name.as_str(), source);
    }
    files.extend(modules.iter().map(|m| session.root.join(utility(&m.name))));
    let verified = compiler::report(session, &roots, &sources, &files)?;
    let file = |path: &str| {
        let digest = verified.files[&session.root.join(path)];
        json!([path, format!("{digest:016x}")])
    };
    let version = lake::bootstrap(ALGORITHM.as_bytes());
    let nil = json!(["<nil>", format!("{:016x}", lake::fold([]))]);
    let mut pending = Vec::with_capacity(modules.len());
    for m in modules {
        let export = &verified.inputs[&m.name];
        let inputs = json!([nil, export, ["<hash>", version]]);
        let key = lake::input_hash(&inputs)?;
        let pair = json!(["<nil>", [file(&m.source), file(&utility(&m.name))]]);
        let mut report_prefix = vec![nil.clone(), pair, export.clone()];
        if let Some(claim) = m.claim {
            report_prefix.push(verified.inputs[&claim].clone());
        }
        pending.push(Pending {
            module: m.name,
            live: None,
            classification: json!({"inputs":inputs,"depHash":key}),
            report_prefix,
            report_format: file(FORMAT),
        });
    }
    Ok(pending)
}

#[derive(Serialize)]
struct Preparation {
    plan: facts::Plan,
    pending: Vec<Pending>,
}

// Only the staged files are present at capture. Check the names that
// the completed rename will expose, including directory registrations.
fn check_destination(host: &Path, dir: &Path, destination: &Path) -> Result<()> {
    let final_dir = dir
        .parent()
        .ok_or("missing private parent")?
        .join(destination.file_name().ok_or("missing private name")?);
    if !final_dir.starts_with(host) {
        return Ok(());
    }
    let mut dirs = vec![final_dir.clone()];
    let mut files = vec![final_dir.join("direct-inputs.json")];
    let mut pending = vec![dir.to_path_buf()];
    while let Some(parent) = pending.pop() {
        for entry in std::fs::read_dir(parent)? {
            let entry = entry?;
            let path = entry.path();
            let target = final_dir.join(path.strip_prefix(dir)?);
            let kind = entry.file_type()?;
            if kind.is_dir() {
                dirs.push(target);
                pending.push(path);
            } else if kind.is_file() {
                files.push(target);
            } else {
                return Err("unexpected private discovery entry".into());
            }
        }
    }
    inventory::check_outputs(host, &dirs, FileType::Directory, || {
        publication::folds_case(dir)
    })?;
    inventory::check_outputs(host, &files, FileType::RegularFile, || {
        publication::folds_case(dir)
    })?;
    Ok(())
}

pub(super) fn prepare(
    session: &mut Session,
    roots: &str,
    dir: &Path,
    destination: &Path,
    guard: &mut Option<File>,
) -> Result<()> {
    check_destination(&session.root, dir, destination)?;
    let (plan, modules) = facts::capture(roots, dir, true, &mut session.snapshot)?;
    let mut pending = traces(session, modules)?;
    if !pending.is_empty() {
        let base = session.root.join(BASE).canonicalize()?;
        *guard = Some(crate::projection::lock(session, &base)?);
        let discovery = crate::projection::program_digest(session)?;
        for entry in &mut pending {
            entry.live = crate::projection::current(
                &mut session.snapshot,
                &base,
                &entry.module,
                &entry.classification,
                &discovery,
            )?;
            if entry.live.is_none() {
                entry.live = crate::recovery::recover(
                    session,
                    &base,
                    &entry.module,
                    &entry.classification,
                    &discovery,
                )?;
            }
        }
    }
    let mut output = BufWriter::new(File::create_new(dir.join("direct-inputs.json"))?);
    serde_json::to_writer(&mut output, &Preparation { plan, pending })?;
    output.write_all(b"\n")?;
    output.flush()?;
    Ok(())
}
