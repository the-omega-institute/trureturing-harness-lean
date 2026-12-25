//! The byte identities requested by the downstream Omega compiler planner.
use crate::{policy, python_json::Json, Result};
use serde::Deserialize;
use serde_json::value::RawValue;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, io, path::Path};

type Files = BTreeMap<String, String>;
const AGGREGATE: &str = "Meta/tools-release.json";
// The three imports of src/D5Checks/unit_worker.py, their transitive local
// modules, the shared maintenance logger, and the Lean artifact-hash reader.
// Source 82a08a4902c138dc655c0108cff3f356009c8b39; all members also ship in
// compiled-judge-runtime-v0.1.0-alpha.8.pr.164.
const WORKER_INPUTS: &str = include_str!("worker-inputs.txt");

#[derive(Deserialize)]
struct Request {
    host: Box<RawValue>,
    product: Box<RawValue>,
    shared_files: Files,
    overlay_files: Files,
    plan_sources: Files,
    strict_files: Files,
    hosted_files: Files,
    hosted_sources: Files,
    audit_sources: Files,
}

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn file_map(files: Files) -> Json {
    Json::Object(
        files
            .into_iter()
            .map(|(k, v)| (k, Json::String(v)))
            .collect(),
    )
}

fn shared_context(root: &Path, q: &Request, worker_inputs: &str) -> Result<Vec<Json>> {
    let mut files = q.shared_files.clone();
    let host = Json::decode(q.host.get().as_bytes())?;
    let product = Json::decode(q.product.get().as_bytes())?;
    let declared = root.join(AGGREGATE);
    match fs::symlink_metadata(&declared) {
        Ok(_) => {
            files.insert(AGGREGATE.into(), sha(&fs::read(declared)?));
            Ok(vec![host, product, file_map(files)])
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            let mut materials = Files::new();
            for line in worker_inputs.lines() {
                let (expected, path) = line
                    .split_once("  ")
                    .ok_or("invalid worker input registration")?;
                let data = fs::read(root.join(path))
                    .map_err(|err| format!("compiler worker input {path}: {err}"))?;
                let measured = sha(&data);
                if measured != expected {
                    return Err(format!(
                        "compiler worker input differs from its registered source: {path}"
                    )
                    .into());
                }
                materials.insert(path.into(), measured);
            }
            let worker = Json::Array(vec![
                Json::String("omega-compiler-worker-v1".into()),
                file_map(materials),
            ]);
            Ok(vec![host, product, file_map(files), worker])
        }
        Err(e) => Err(e.into()),
    }
}

fn contexts(
    root: &Path,
    q: Request,
    worker_inputs: &str,
) -> Result<BTreeMap<&'static str, String>> {
    let shared = shared_context(root, &q, worker_inputs)?;
    let stages = [
        ("product", shared),
        (
            "reference",
            vec![file_map(q.overlay_files), file_map(q.plan_sources)],
        ),
        ("strict", vec![file_map(q.strict_files)]),
        (
            "hosted",
            vec![file_map(q.hosted_files), file_map(q.hosted_sources)],
        ),
        ("both", vec![file_map(q.audit_sources)]),
    ];
    let mut hashes: Vec<String> = Vec::with_capacity(stages.len());
    let mut contexts = BTreeMap::new();
    for (index, (backend, mut fields)) in stages.into_iter().enumerate() {
        if let Some(parent) = policy::context_parent(index) {
            fields.insert(0, Json::String(hashes[parent].clone()));
        }
        let hash = sha(Json::Array(fields).encode(true).as_bytes());
        hashes.push(hash.clone());
        contexts.insert(backend, hash);
    }
    Ok(contexts)
}

pub fn run(root: &Path) -> Result<()> {
    let q = serde_json::from_reader(io::stdin().lock())?;
    let contexts = contexts(root, q, WORKER_INPUTS)?;
    serde_json::to_writer(io::stdout().lock(), &contexts)?;
    Ok(())
}

#[cfg(test)]
mod tests;
