#[path = "../policy.rs"]
mod policy;
#[path = "../reg_manifest.rs"]
mod reg_manifest;

use reg_manifest::validate;
use std::io;
use std::process::ExitCode;

fn main() -> ExitCode {
    if std::env::args_os().len() != 1 {
        eprintln!("usage: trureturing-reg-manifest < snapshot.json");
        return ExitCode::from(2);
    }
    match serde_json::from_reader(io::stdin().lock())
        .map_err(Into::into)
        .and_then(validate)
    {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
