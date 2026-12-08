#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(not(verus_keep_ghost))]
mod build_work;
mod policy;
mod runtime;
mod work_policy;

#[cfg(verus_keep_ghost)]
#[path = "../tests/activation.rs"]
mod activation;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    let mut args = std::env::args_os().skip(1);
    if args.next().as_deref() == Some(std::ffi::OsStr::new("record-build-work")) {
        if let Err(error) = build_work::record(&args.collect::<Vec<_>>()) {
            eprintln!("LEAN_BUILD_WORK_UNKNOWN {error}");
            return std::process::ExitCode::from(2);
        }
        return std::process::ExitCode::SUCCESS;
    }
    runtime::main().into()
}
