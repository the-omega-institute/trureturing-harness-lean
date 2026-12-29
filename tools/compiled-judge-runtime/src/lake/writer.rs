//! Share retirement, probe failure handling and materialization under the
//! physical writer. Only full builds use provisioning and cold consent.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (nonempty && !reserved),
))]
pub(super) fn valid_donor(nonempty: bool, reserved: bool) -> bool {
    nonempty && !reserved
}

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
pub(super) fn admitted(
    admission: &Admission,
    mut state: State,
    receipt: Receipt<'_>,
    full: bool,
    run: impl FnOnce(&[u8]) -> Result<u8>,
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
    current.cold_build_consent = match state.consent(root, full, || {
        env::var_os("STRATALINT_ACCEPT_COLD_BUILD").as_deref() == Some(OsStr::new("1"))
    }) {
        Ok(value) => value,
        Err(error) => return refused(&current.render()?, &error.to_string()),
    };
    let bytes = current.render()?;
    if let Err(error) = admission.materialize() {
        return refused(&bytes, &format!("{error}\n"));
    }
    run(&bytes)
}

// The worker writes prebuilt into members.json. The launcher still sends
// a regular reader command, optionally with its explicit donor repository.
#[cfg(not(verus_keep_ghost))]
pub(super) fn shard_reader(args: &[OsString]) -> Option<(Option<&Path>, &[OsString])> {
    let [_, verb, rest @ ..] = args else {
        return None;
    };
    if verb != "with-cache-reader" {
        return None;
    }
    let (donor, command) = match rest {
        [sep, command @ ..] if sep == "--" => (None, command),
        [key, value, sep, command @ ..] if key == "--donor-repository" && sep == "--" => {
            let text = value.to_str()?;
            if !valid_donor(
                !text.trim().is_empty(),
                matches!(text, "--path" | "--donor-repository" | "--"),
            ) {
                return None;
            }
            (Some(Path::new(value)), command)
        }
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
    .then_some((donor, command))
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn shard(root: &Path, donor: Option<&Path>, argv: &[OsString]) -> u8 {
    let result = (|| -> Result<u8> {
        let signals = crate::interrupt::start(crate::interrupt::record)?;
        let status = run(root, donor, argv);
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
fn run(root: &Path, donor: Option<&Path>, argv: &[OsString]) -> Result<u8> {
    full(
        root,
        donor,
        || Ok(()),
        |bytes| {
            Ok(command::run(
                root,
                argv,
                bytes,
                dependencies::fetch_budget(),
            ))
        },
    )
}

// Both callers select a fixed Lake command. Resolve the donor only after
// validating the preparation request under the physical writer.
#[cfg(not(verus_keep_ghost))]
pub(super) fn full(
    root: &Path,
    donor: Option<&Path>,
    validate: impl FnOnce() -> Result<()>,
    launch: impl FnOnce(&[u8]) -> Result<u8>,
) -> Result<u8> {
    let donor = donor.map(std::path::absolute).transpose()?;
    match admission::enter(root) {
        Ok(admission) => {
            validate()?;
            cache::prepare(&admission, "lake", donor.as_deref())?.finish(&admission, launch)
        }
        Err(failure) => failure.render(root).and_then(|message| {
            io::stderr().write_all(&message)?;
            Ok(2)
        }),
    }
}
