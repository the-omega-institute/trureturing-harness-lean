#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod bindonly;
mod oom_guard;
mod policy;
mod runtime;

#[cfg(verus_keep_ghost)]
#[path = "../tests/activation.rs"]
mod activation;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    runtime::main().into()
}
