#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod command;
mod comparison;
mod filemap;
mod plan;
mod policy;
mod reference;
mod retain;
mod reviewed;

#[cfg(not(verus_keep_ghost))]
fn main() {
    command::entry()
}
