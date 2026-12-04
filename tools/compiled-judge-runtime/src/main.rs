#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(not(verus_keep_ghost))]
mod cache_scope;
mod policy;
mod runtime;

#[cfg(verus_keep_ghost)]
#[path = "../tests/activation.rs"]
mod activation;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    if std::env::args_os().nth(1).as_deref() == Some(std::ffi::OsStr::new("cache-scope")) {
        return cache_scope::main().into();
    }
    runtime::main().into()
}
