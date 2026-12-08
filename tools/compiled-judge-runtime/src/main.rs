#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod policy;
#[cfg(not(verus_keep_ghost))]
mod recovery;
mod runtime;
#[cfg(not(verus_keep_ghost))]
mod serial;

#[cfg(verus_keep_ghost)]
#[path = "../tests/activation.rs"]
mod activation;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    runtime::main().into()
}
