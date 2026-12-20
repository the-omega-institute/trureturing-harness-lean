#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod archives;
mod bindonly;
mod composition;
mod frontier;
mod inputs;
mod inspector_material;
mod inspector_rows;
mod oom_guard;
mod policy;
mod report_inventory;
mod report_ready;
mod report_shard;
mod report_source;
mod report_trace;
mod runtime;
#[path = "../../shared/scoped_install.rs"]
mod scoped_install;

#[cfg(verus_keep_ghost)]
#[path = "../tests/activation.rs"]
mod activation;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    runtime::main().into()
}
