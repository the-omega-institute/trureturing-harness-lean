mod acquire;
mod admission;
mod graph;
mod report;
mod request;

use serde_json::{Value, json};
use std::path::PathBuf;
use std::process::ExitCode;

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
    if report["complete"] == true {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(2)
    }
}
