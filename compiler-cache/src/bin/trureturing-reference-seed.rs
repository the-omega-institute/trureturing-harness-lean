#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[path = "../../../tools/benchmark-checkout/checkout.rs"]
mod checkout;

#[path = "../reference_seed.rs"]
mod reference_seed;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    match reference_seed::run(std::env::args_os().skip(1).collect()) {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("reference seed: {error}");
            std::process::ExitCode::FAILURE
        }
    }
}
