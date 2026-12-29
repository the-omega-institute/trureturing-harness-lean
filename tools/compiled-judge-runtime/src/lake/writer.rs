//! Start the shard writer under the physical cache lock. A prebuilt member
//! list still goes through full admission.
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use admission::Admission;
#[cfg(not(verus_keep_ghost))]
use cache::State;
#[cfg(not(verus_keep_ghost))]
use receipt::Receipt;
#[cfg(not(verus_keep_ghost))]
use std::io::Write;

#[cfg(not(verus_keep_ghost))]
fn refused(receipt: &[u8], reason: &str) -> Result<u8> {
    io::stdout().write_all(receipt)?;
    io::stderr().write_all(reason.as_bytes())?;
    Ok(2)
}

#[cfg(not(verus_keep_ghost))]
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
    current.cold_build_consent = match state.consent(root, || {
        env::var_os("STRATALINT_ACCEPT_COLD_BUILD").as_deref() == Some(OsStr::new("1"))
    }) {
        Ok(value) => value,
        Err(error) => return refused(&current.render()?, &error.to_string()),
    };
    let bytes = current.render()?;
    if let Err(error) = admission.materialize() {
        return refused(&bytes, &format!("{error}\n"));
    }
    Ok(command::run(
        admission,
        argv,
        &bytes,
        dependencies::fetch_budget(),
    ))
}

// Issued launchers can still insert a source argument. Consume it here
// without resolving the path or handing this shard back to the managed reader.
#[cfg(not(verus_keep_ghost))]
pub(super) fn shard_reader(args: &[OsString]) -> Option<&[OsString]> {
    let [_, verb, rest @ ..] = args else {
        return None;
    };
    if verb != "with-cache-reader" {
        return None;
    }
    let command = match rest {
        [sep, command @ ..] if sep == "--" => command,
        [key, _, sep, command @ ..] if key == "--donor-repository" && sep == "--" => command,
        _ => return None,
    };
    let (_, prefix) = command.split_last()?;
    (prefix
        == [
            "lake",
            "-d",
            "tools/lean-inspector-reg",
            "script",
            "run",
            "leanInspector/shardModuleReports",
        ])
    .then_some(command)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn shard(root: &Path, argv: &[OsString]) -> u8 {
    let result = (|| -> Result<u8> {
        let signals = crate::interrupt::start(crate::interrupt::record)?;
        let status = run(root, argv);
        let interrupted = signals.finish();
        if let Some(code) = interrupted {
            eprintln!("LEAN_CACHE_INTERRUPTED exit={code}");
        }
        interrupted.map_or(status, Ok)
    })();
    result.unwrap_or_else(|e| {
        eprintln!("LEAN_PRODUCER_FAILED {e}");
        2
    })
}

#[cfg(not(verus_keep_ghost))]
fn run(root: &Path, argv: &[OsString]) -> Result<u8> {
    match admission::enter(root) {
        Ok(admission) => cache::prepare(&admission)?.finish(&admission, argv),
        Err(failure) => failure.render(root).and_then(|message| {
            io::stderr().write_all(&message)?;
            Ok(2)
        }),
    }
}
