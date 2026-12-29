#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod archives;
mod bindonly;
#[cfg(verus_keep_ghost)]
mod cache_package;
#[cfg(verus_keep_ghost)]
mod cache_profile;
mod composition;
mod frontier;
mod inputs;
mod inspector_directory;
mod inspector_material;
mod inspector_origin;
mod inspector_rows;
#[cfg(verus_keep_ghost)]
mod issued_inputs;
mod lane_distribution;
mod oom_guard;
#[cfg(verus_keep_ghost)]
mod package_runtime;
mod policy;
mod prebuilt;
#[cfg(verus_keep_ghost)]
mod profile_package;
mod reader_git;
mod report_inventory;
mod report_ready;
mod report_shard;
mod report_source;
mod report_trace;
mod runtime;
#[path = "../../shared/scoped_install.rs"]
mod scoped_install;
#[cfg(verus_keep_ghost)]
mod worker_package_archive;
mod workspace;

#[cfg(not(verus_keep_ghost))]
const CLEAR_CACHE_ENV: [&str; 3] = [
    "TRURETURING_CACHE_RUNTIME_HOST",
    "TRURETURING_CACHE_RUNTIME_FILES",
    "TRURETURING_CACHE_RUNTIME_PACKAGE",
];

#[cfg(verus_keep_ghost)]
#[path = "../tests/activation.rs"]
mod activation;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    runtime::main().into()
}
