//! Start the shard writer under the checkout guard. A prebuilt member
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

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

// The facets reader passes one opaque request path, including non-UTF-8
// Unix names. Only its seven fixed words and the exact arity select Lake.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (args.len() == 8
        && args@[0]@ == "tools/scripts/worktree/lean-cache-run.sh".spec_bytes()
        && args@[1]@ == "lake".spec_bytes()
        && args@[2]@ == "-d".spec_bytes()
        && args@[3]@ == "tools/lean-inspector-reg".spec_bytes()
        && args@[4]@ == "script".spec_bytes()
        && args@[5]@ == "run".spec_bytes()
        && args@[6]@ == "leanInspector/shardModuleReports".spec_bytes()),
))]
fn shard_command(args: &[&[u8]]) -> bool {
    use crate::byte_match::same_bytes;
    args.len() == 8
        && same_bytes(
            args[0],
            "tools/scripts/worktree/lean-cache-run.sh".as_bytes(),
        )
        && same_bytes(args[1], "lake".as_bytes())
        && same_bytes(args[2], "-d".as_bytes())
        && same_bytes(args[3], "tools/lean-inspector-reg".as_bytes())
        && same_bytes(args[4], "script".as_bytes())
        && same_bytes(args[5], "run".as_bytes())
        && same_bytes(args[6], "leanInspector/shardModuleReports".as_bytes())
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn shard_reader(args: &[OsString]) -> Option<&[OsString]> {
    let words: Vec<_> = args.iter().map(|word| word.as_bytes()).collect();
    shard_command(&words).then(|| &args[1..])
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn shard(root: &Path, argv: &[OsString]) -> u8 {
    with_signals(|| run(root, argv))
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn members(root: &Path, document: &[u8]) -> u8 {
    with_signals(|| {
        // Keep this outside the launcher's PATH stage. A surviving Lake
        // process may open it after the proxy has been killed.
        let directory = tempfile::Builder::new()
            .prefix("module-reports-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()?;
        let file = directory.path().join("members.json");
        fs::write(&file, document)?;
        let command = [
            crate::report_inputs::CACHE_LAUNCHER.into(),
            "lake".into(),
            "-d".into(),
            "tools/lean-inspector-reg".into(),
            "script".into(),
            "run".into(),
            "leanInspector/shardModuleReports".into(),
            file.into_os_string(),
        ];
        let args = shard_reader(&command).ok_or("invalid Report shard command")?;
        let status = run(root, args);
        directory.close()?;
        status
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    interrupted.is_some() ==> code == Ok::<u8, E>(interrupted.unwrap()),
    interrupted.is_none() ==> code == status,
))]
fn completion<E>(
    interrupted: Option<u8>,
    status: std::result::Result<u8, E>,
) -> std::result::Result<u8, E> {
    match interrupted {
        Some(code) => Ok(code),
        None => status,
    }
}

#[cfg(not(verus_keep_ghost))]
fn with_signals(write: impl FnOnce() -> Result<u8>) -> u8 {
    let result = (|| -> Result<u8> {
        let signals = crate::interrupt::start(crate::interrupt::record)?;
        let status = write();
        let interrupted = signals.finish();
        if let Some(code) = interrupted {
            eprintln!("LEAN_CACHE_INTERRUPTED exit={code}");
        }
        completion(interrupted, status)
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

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn recognizes_only_the_bound_shard_commands() {
    use std::os::unix::ffi::OsStringExt;
    let args = [
        "tools/scripts/worktree/lean-cache-run.sh",
        "lake",
        "-d",
        "tools/lean-inspector-reg",
        "script",
        "run",
        "leanInspector/shardModuleReports",
        "request",
    ]
    .map(OsString::from);
    for i in 0..args.len() {
        for word in [OsString::new(), "--".into(), OsString::from_vec(vec![0xfe])] {
            let mut changed = args.clone();
            changed[i] = word;
            if i == args.len() - 1 {
                assert!(std::ptr::eq(shard_reader(&changed).unwrap(), &changed[1..]));
            } else {
                assert_eq!(shard_reader(&changed), None);
            }
        }
    }
    assert_eq!(shard_reader(&args[..7]), None);
    let mut longer = args.to_vec();
    longer.push("extra".into());
    assert_eq!(shard_reader(&longer), None);
}
