mod publication_bytes;

mod receipt_selection;

mod publication_io;

mod publication_files;

mod git_inventory;
mod inspector_batch;
mod inspector_child;
mod inspector_chunk;
mod inspector_compact;
#[path = "../../tools/compiled-judge-runtime/src/inspector_directory.rs"]
mod inspector_directory;
#[path = "../../tools/compiled-judge-runtime/src/inspector_material.rs"]
mod inspector_material;
mod inspector_materials;
mod inspector_module;
#[cfg(test)]
#[path = "../../tools/compiled-judge-runtime/src/inspector_origin.rs"]
mod inspector_origin;
mod inspector_prepare;
#[path = "../../tools/compiled-judge-runtime/src/inspector_rows.rs"]
mod inspector_rows;
mod inspector_spool;
mod inspector_zip;
mod lean_imports;
mod observer_io;
mod report_command;
mod report_glob;
mod report_selection;
mod report_shard_pack;
mod report_shard_projection;
mod report_shard_verify;
mod unique_json;
mod utility_inputs;
mod utility_snapshot;
mod utility_workspace;

use publication_bytes as publication_policy;
use publication_bytes as policy;
#[cfg(not(verus_keep_ghost))]
use publication_io::{Result, finish, request, unsupported};

#[cfg(not(verus_keep_ghost))]
pub fn companion() -> std::process::ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    report_command::runtime::dispatch(&args).unwrap_or_else(|| {
        eprintln!("{}", publication_io::USAGE);
        std::process::ExitCode::FAILURE
    })
}

// The Report command retains its registered producer contract. A compiled
// check has a closed set of Lean sources in a private directory instead.
#[cfg(not(verus_keep_ghost))]
pub mod typed {
    use crate::{inspector_batch, inspector_chunk, inspector_module, report_selection};
    use std::{collections::BTreeSet, fs, path::Path};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    pub fn stream(spool: &std::ffi::OsString) -> std::process::ExitCode {
        crate::inspector_materials::runtime::run(std::slice::from_ref(spool))
    }

    pub fn projection(root: &Path, name: &str) -> Result<()> {
        let projection = inspector_module::runtime::projection(root, name)?;
        if !projection["inputs"]
            .as_array()
            .is_some_and(|v| !v.is_empty())
        {
            return Err(format!("missing typed inputs for {name}").into());
        }
        Ok(())
    }

    pub fn produce(
        root: &Path,
        sources: &BTreeSet<String>,
        rows: Vec<[String; 6]>,
        split: bool,
        mut observe: impl FnMut(bool, Option<&Path>, Option<bool>) -> Result<()>,
    ) -> Result<()> {
        let owner = root.canonicalize()?;
        if rows.iter().any(|r| Path::new(&r[0]) != owner)
            || sources.is_empty()
            || sources.iter().any(|s| {
                !s.ends_with(".lean")
                    || Path::new(s)
                        .components()
                        .any(|c| !matches!(c, std::path::Component::Normal(_)))
            })
        {
            return Err("invalid typed batch owner or sources".into());
        }
        let fingerprint =
            report_selection::runtime::fingerprint(&fs::File::open(&owner)?, &[], sources.clone())?;
        let rows = rows.into_iter().map(Vec::from).collect();
        inspector_batch::runtime::produce_batch(
            rows,
            if split { 1 } else { 100 },
            None,
            inspector_module::runtime::projection,
            &mut |group, check, index| {
                observe(check, index, None)?;
                let result = inspector_chunk::runtime::inspect_inputs(
                    group,
                    check,
                    index,
                    &owner,
                    &fingerprint,
                    sources,
                );
                let observed = observe(check, index, Some(result.is_ok()));
                result.and(observed)
            },
        )
    }
}
