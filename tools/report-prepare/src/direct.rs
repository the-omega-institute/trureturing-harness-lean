//! Ordered extraction inputs in the admitted reader session. A classification
//! key alone grants no authority to reuse a projection or a report.
#![cfg(not(verus_keep_ghost))]
use crate::receipt::{Result, Session};
use crate::{compiler, facts, lake, module_inputs::Input};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;

const BASE: &str = ".lake/build/lean-inspector";
const FORMAT: &str = ".lake/build/lean-inspector/report-format";
const ALGORITHM: &[u8] = b"stratalint-judge-input-types-v2";

#[derive(Serialize)]
struct Pending {
    module: String,
    classification: Value,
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
    let version = lake::bootstrap(ALGORITHM);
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

pub(super) fn prepare(session: &mut Session, roots: &str, dir: &Path) -> Result<()> {
    let (plan, modules) = facts::capture(roots, dir, true, &mut session.snapshot)?;
    let pending = traces(session, modules)?;
    let mut output = BufWriter::new(File::create_new(dir.join("direct-inputs.json"))?);
    serde_json::to_writer(&mut output, &Preparation { plan, pending })?;
    output.write_all(b"\n")?;
    output.flush()?;
    Ok(())
}
