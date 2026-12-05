mod policy;

mod runtime;

#[cfg(verus_keep_ghost)]
#[path = "../tests/lane.rs"]
mod lane;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    runtime::main()
}
