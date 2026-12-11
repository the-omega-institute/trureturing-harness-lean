#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod author;
mod policy;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    author::run()
}

#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn command_suite() -> &'static str {
    include_str!("../../../tests/generality.py")
}
