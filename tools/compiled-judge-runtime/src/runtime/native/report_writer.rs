//! Non-prebuilt Report invocation while the writer retains the .lake lock.
use super::*;
use report_admission::Admission;
use report_cache::State;
use report_receipt::Receipt;
use std::io::Write;

fn refused(receipt: &[u8], reason: &str) -> Result<u8> {
    io::stdout().write_all(receipt)?;
    io::stderr().write_all(reason.as_bytes())?;
    Ok(2)
}

pub(super) fn execute(
    admission: &Admission,
    argv: &[OsString],
    mut state: State,
    receipt: Receipt<'_>,
) -> Result<u8> {
    let root = admission.root();
    if let Err(error) = admission.retire(&mut state) {
        let current = Receipt {
            state: Some(&state),
            ..receipt
        };
        return refused(&current.render()?, &format!("{error}\n"));
    }
    let mut current = Receipt {
        state: Some(&state),
        ..receipt
    };
    current.cold_build_consent = match state.consent(root, true, || {
        env::var_os("STRATALINT_ACCEPT_COLD_BUILD").as_deref() == Some(OsStr::new("1"))
    }) {
        Ok(value) => value,
        Err(error) => return refused(&current.render()?, &error.to_string()),
    };
    let bytes = current.render()?;
    if let Err(error) = admission.materialize() {
        return refused(&bytes, &format!("{error}\n"));
    }
    Ok(report_command::run(
        root,
        argv,
        &bytes,
        report_dependencies::fetch_budget(),
    ))
}

pub(super) fn run(
    root: &Path,
    ensure_and_run: impl FnOnce(&Admission) -> Result<u8>,
) -> Result<u8> {
    let signals = report_process::start()?;
    let result = match report_admission::enter(root) {
        Ok(admission) => ensure_and_run(&admission),
        Err(failure) => failure.render(root).and_then(|message| {
            io::stderr().write_all(&message)?;
            Ok(2)
        }),
    };
    if let Some(code) = signals.finish() {
        eprintln!("LEAN_CACHE_INTERRUPTED exit={code}");
        return Ok(code);
    }
    result
}
