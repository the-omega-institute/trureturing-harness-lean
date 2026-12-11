#![allow(unexpected_cfgs)]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures code == if complete { 0u8 } else { 2u8 }))]
fn report_exit(complete: bool) -> u8 {
    if complete { 0 } else { 2 }
}

#[cfg(verus_keep_ghost)]
#[path = "../tests/command.rs"]
mod command_contracts;

mod acquire;
mod admission;
mod graph;
mod report;
mod request;

#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::path::PathBuf;
#[cfg(not(verus_keep_ghost))]
use std::process::ExitCode;

#[cfg(not(verus_keep_ghost))]
fn run(root: PathBuf, no_build: bool) -> Value {
    let request = serde_json::from_reader(std::io::stdin().lock())
        .map_err(|e| e.to_string())
        .and_then(request::Request::parse);
    let query = match request {
        Ok(query) => query,
        Err(error) => {
            return json!({"schema":"compiled-dependencies-v1","complete":false,
            "gaps":[{"code":"INVALID_REQUEST","subject":error}]});
        }
    };
    let result = root
        .canonicalize()
        .map_err(acquire::Failure::from)
        .and_then(|root| {
            let (raw, receipt) = acquire::acquire(&root, &query, no_build)?;
            Ok((serde_json::from_value(raw)?, receipt))
        });
    let (raw, receipt) = result.unwrap_or_else(|error| {
        (
            report::Raw::default(),
            json!({"status":"runtime_unavailable","complete":false,"detail":error.to_string()}),
        )
    });
    report::summarize(raw, &query, receipt)
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let Some(root) = args.next() else {
        eprintln!("usage: trureturing-compiled-dependencies ROOT [--no-build]");
        return ExitCode::from(2);
    };
    let no_build = match (args.next(), args.next()) {
        (None, None) => false,
        (Some(flag), None) if flag == "--no-build" => true,
        _ => {
            eprintln!("usage: trureturing-compiled-dependencies ROOT [--no-build]");
            return ExitCode::from(2);
        }
    };
    let report = run(root.into(), no_build);
    println!("{report}");
    ExitCode::from(report_exit(report["complete"] == true))
}
