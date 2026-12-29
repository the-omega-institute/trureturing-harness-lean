//! Six operations for the installed Report worker and its direct callers.
//! The paired package installs this target as trureturing-compiler-publication.
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[path = "../publication_bytes.rs"]
mod publication_bytes;

#[path = "../receipt_selection.rs"]
mod receipt_selection;

#[path = "../publication_io.rs"]
mod publication_io;

#[path = "../publication_files.rs"]
mod publication_files;

#[path = "../git_inventory.rs"]
mod git_inventory;
#[path = "../inspector_batch.rs"]
mod inspector_batch;
#[path = "../inspector_child.rs"]
mod inspector_child;
#[path = "../inspector_chunk.rs"]
mod inspector_chunk;
#[path = "../inspector_compact.rs"]
mod inspector_compact;
#[path = "../../../tools/compiled-judge-runtime/src/inspector_directory.rs"]
mod inspector_directory;
#[path = "../../../tools/compiled-judge-runtime/src/inspector_material.rs"]
mod inspector_material;
#[path = "../inspector_materials.rs"]
mod inspector_materials;
#[path = "../inspector_module.rs"]
mod inspector_module;
#[cfg(test)]
#[path = "../../../tools/compiled-judge-runtime/src/inspector_origin.rs"]
mod inspector_origin;
#[path = "../inspector_prepare.rs"]
mod inspector_prepare;
#[path = "../../../tools/compiled-judge-runtime/src/inspector_rows.rs"]
mod inspector_rows;
#[path = "../inspector_spool.rs"]
mod inspector_spool;
#[path = "../inspector_zip.rs"]
mod inspector_zip;
#[path = "../lean_imports.rs"]
mod lean_imports;
#[path = "../observer_io.rs"]
mod observer_io;
#[path = "../report_command.rs"]
mod report_command;
#[path = "../report_glob.rs"]
mod report_glob;
#[path = "../report_selection.rs"]
mod report_selection;
#[path = "../report_shard_pack.rs"]
mod report_shard_pack;
#[path = "../report_shard_projection.rs"]
mod report_shard_projection;
#[path = "../report_shard_verify.rs"]
mod report_shard_verify;
#[path = "../unique_json.rs"]
mod unique_json;
#[path = "../utility_inputs.rs"]
mod utility_inputs;
#[path = "../utility_snapshot.rs"]
mod utility_snapshot;
#[path = "../utility_workspace.rs"]
mod utility_workspace;

use publication_bytes as publication_policy;
use publication_bytes as policy;
#[cfg(not(verus_keep_ghost))]
use publication_io::{Result, finish, request, unsupported};

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    report_command::runtime::dispatch(&args).unwrap_or_else(|| {
        eprintln!("{}", publication_io::USAGE);
        std::process::ExitCode::FAILURE
    })
}
