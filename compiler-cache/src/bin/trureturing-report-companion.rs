//! Six operations for the installed Report worker and its direct callers.
//! The paired package installs this target as trureturing-compiler-publication.
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

// Verify the same modules that Cargo links into both consumers.
#[cfg(verus_keep_ghost)]
include!("../lib.rs");

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    trureturing_compiler_cache::companion()
}
