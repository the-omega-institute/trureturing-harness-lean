#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod policy;
mod recovery;
mod runtime;
#[cfg(verus_keep_ghost)]
mod worker_build;
#[cfg(verus_keep_ghost)]
mod worker_package;
#[cfg(verus_keep_ghost)]
mod worker_package_archive;
#[cfg(verus_keep_ghost)]
mod worker_package_policy;
#[cfg(verus_keep_ghost)]
mod worker_package_source;

#[cfg(verus_keep_ghost)]
#[path = "../tests/activation.rs"]
mod activation;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    runtime::main().into()
}
