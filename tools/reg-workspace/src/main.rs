#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod contributor;
mod materialized;
mod policy;
mod reg_manifest;

mod cli;
#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    cli::run()
}

// Bind the separate Cargo command suite to the same registered source snapshot.
#[cfg(verus_keep_ghost)]
#[path = "../tests/workspace.rs"]
mod command_tests;
