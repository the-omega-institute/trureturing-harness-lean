#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(not(verus_keep_ghost))]
mod author;
mod policy;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    author::run()
}
