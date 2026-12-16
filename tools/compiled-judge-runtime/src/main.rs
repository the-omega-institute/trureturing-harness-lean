#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(not(verus_keep_ghost))]
mod archives;
mod bindonly;
#[cfg(not(verus_keep_ghost))]
mod composition;
#[cfg(not(verus_keep_ghost))]
mod frontier;
#[cfg(not(verus_keep_ghost))]
mod inputs;
mod oom_guard;
mod policy;
#[cfg(not(verus_keep_ghost))]
mod report_shard;
#[cfg(not(verus_keep_ghost))]
mod report_source;
#[cfg(not(verus_keep_ghost))]
mod report_trace;
mod runtime;
#[cfg(not(verus_keep_ghost))]
#[path = "../../shared/scoped_install.rs"]
mod scoped_install;

#[cfg(verus_keep_ghost)]
#[path = "../tests/activation.rs"]
mod activation;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    runtime::main().into()
}
