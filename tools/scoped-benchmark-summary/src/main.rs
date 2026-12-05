#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod cgroup;
mod output;
mod policy;
mod summary;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    summary::entry()
}
