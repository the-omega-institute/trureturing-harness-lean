//! Bind Report work to its checkout before accepting compiler inputs.
#![cfg(not(verus_keep_ghost))]
use crate::{archives, archives::select_rows, checkout, policy::report_hex};
use serde::Deserialize;
use serde_json::{json, value::RawValue, Value};
use std::io::{self, Read, Write};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const SOURCE: &str = "report checkout differs from its pinned source";
const PLAN: &str = "compiler plan differs from the report checkout";
pub(crate) const INPUTS: &str = "compiler target inputs differ from the report checkout";

#[derive(Deserialize)]
struct Header {
    schema: String,
    kind: String,
    source: String,
    version: String,
    mathlib: String,
    mathlib_version: String,
}

fn plan(root: &RawValue, source: &RawValue, header: &RawValue) -> Result<()> {
    let expected: String = serde_json::from_str(source.get()).map_err(|_| SOURCE)?;
    if !report_hex(expected.as_bytes(), 40) {
        return Err(SOURCE.into());
    }
    let row: Header = serde_json::from_str(header.get()).map_err(|_| PLAN)?;
    let root: String = serde_json::from_str(root.get()).map_err(|_| PLAN)?;
    verify(&root, &expected, row, archives::publication)
}

pub(crate) fn verify_plan(root: &str, source: &str, plan: &Value) -> Result<()> {
    verify_plan_with(root, source, plan, archives::publication)
}

pub(crate) fn verify_plan_with(
    root: &str,
    source: &str,
    plan: &Value,
    publication: impl FnOnce(Value) -> Result<Value>,
) -> Result<()> {
    verify(
        root,
        source,
        Header::deserialize(plan).map_err(|_| PLAN)?,
        publication,
    )
}

fn verify(
    root: &str,
    expected: &str,
    row: Header,
    publication: impl FnOnce(Value) -> Result<Value>,
) -> Result<()> {
    // Release plans can predate compiler DAGs. The artifact reader checks the DAG separately.
    if !archives::compiler_header(
        expected.as_bytes(),
        row.schema.as_bytes(),
        row.source.as_bytes(),
        row.version.as_bytes(),
        row.kind.as_bytes(),
    ) {
        return Err(PLAN.into());
    }
    publication(json!([
        root,
        expected,
        row.mathlib,
        row.mathlib_version,
        null
    ]))
    .map_err(|_| PLAN)?;
    Ok(())
}

fn dispatch(input: &[u8]) -> Result<()> {
    let parts: Vec<&RawValue> = serde_json::from_slice(input)?;
    let (operation, args) = parts
        .split_first()
        .ok_or("missing report checkout operation")?;
    match (
        serde_json::from_str::<String>(operation.get())?.as_str(),
        args,
    ) {
        ("plan", [root, source, header]) => plan(root, source, header),
        ("targets", [compiler, inventory]) => {
            let planned = select_rows(compiler, &["key", "deps"]).map_err(|_| INPUTS)?;
            let actual =
                select_rows(inventory, &["key", "compiler_input", "deps"]).map_err(|_| INPUTS)?;
            if !checkout::matches(&planned, &actual) {
                return Err(INPUTS.into());
            }
            Ok(())
        }
        _ => Err("invalid report checkout request".into()),
    }
}

pub(crate) fn run() -> Result<()> {
    let mut input = Vec::new();
    io::stdin().lock().read_to_end(&mut input)?;
    dispatch(&input)?;
    let mut output = io::stdout().lock();
    output.write_all(b"true\n")?;
    output.flush()?;
    Ok(())
}
