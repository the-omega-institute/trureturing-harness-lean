//! Batch the identity rows requested by the downstream Omega compiler planner.
use crate::{policy, python_json::Json, Result};
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use sha2::{Digest, Sha256};
use std::io;

#[derive(Deserialize)]
struct Plan {
    toolchain: String,
    units: Vec<(String, String, Box<RawValue>)>,
}

#[derive(Serialize)]
struct Row {
    key: String,
    asset: String,
    fingerprint: String,
    members: [String; 1],
    artifact_kind: &'static str,
}

fn row(toolchain: &str, source: String, hash: String, identity: &RawValue) -> Result<Row> {
    if hash.len() != 64
        || !hash
            .bytes()
            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
    {
        return Err(format!("invalid compiler source digest for {source}").into());
    }
    let identity = Json::decode(identity.get().as_bytes())?;
    let [_, _, module, _, _] = identity.items()? else {
        return Err("expected compiler kind, backend, module, context and options".into());
    };
    let members = [module.string()?.to_owned()];
    let sources = Json::Array(vec![Json::Array(vec![
        Json::String(source),
        Json::String(hash),
    ])])
    .encode(true);
    let context = identity.encode(true);
    let mut sha = Sha256::new();
    for part in
        policy::compiler_unit_frame(toolchain.as_bytes(), sources.as_bytes(), context.as_bytes())
    {
        sha.update(part);
    }
    let fingerprint = format!("{:x}", sha.finalize());
    let asset = format!("compiler-unit-{fingerprint}.tar.gz");
    Ok(Row {
        key: asset.clone(),
        asset,
        fingerprint,
        members,
        artifact_kind: "compiler",
    })
}

pub fn run() -> Result<()> {
    let plan: Plan = serde_json::from_reader(io::stdin().lock())?;
    let toolchain = Json::String(plan.toolchain).encode(true);
    let rows = plan
        .units
        .into_iter()
        .map(|(source, hash, context)| row(&toolchain, source, hash, &context))
        .collect::<Result<Vec<_>>>()?;
    serde_json::to_writer(io::stdout().lock(), &rows)?;
    Ok(())
}
