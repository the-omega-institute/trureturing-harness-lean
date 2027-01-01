#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod archives;
mod bindonly;
mod child_group;
mod composition;
mod frontier;
mod frozen;
#[path = "lake/guard.rs"]
mod guard;
mod inputs;
mod inspector_directory;
mod inspector_material;
mod inspector_origin;
mod inspector_rows;
mod interrupt;
#[cfg(verus_keep_ghost)]
mod issued_inputs;
#[path = "lake/inputs.rs"]
mod lake_inputs;
mod lane_distribution;
mod oom_guard;
#[cfg(verus_keep_ghost)]
mod package_runtime;
#[path = "lake/pins.rs"]
mod pins;
mod policy;
mod prebuilt;
#[cfg(verus_keep_ghost)]
mod profile_package;
mod public_build;
mod reader_git;
mod report_inventory;
mod report_ready;
mod report_shard;
mod report_source;
mod report_trace;
mod runtime;
use runtime::byte_match;
#[cfg(verus_keep_ghost)]
#[path = "../../shared/gzip.rs"]
mod gzip;
#[path = "../../shared/scoped_install.rs"]
mod scoped_install;
#[path = "../../shared/unique_json.rs"]
mod unique_json;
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
    if let Some(result) = frozen::inventory::child() {
        return result
            .unwrap_or_else(|error| {
                eprintln!("frozen interface inventory: {error}");
                1
            })
            .into();
    }
    runtime::main().into()
}
