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

#[cfg(verus_keep_ghost)]
verus! {
    spec fn shard_at(args: &[&[u8]], start: int) -> bool {
        &&& args.len() == start + 7
        &&& if start == 1 {
            args@[0]@ == "tools/scripts/worktree/lean-cache-run.sh".spec_bytes()
        } else {
            &&& (start == 3 || (start == 5 && args@[2]@ == "--donor-repository".spec_bytes()))
            &&& args@[1]@ == "with-cache-reader".spec_bytes()
            &&& args@[start - 1]@ == "--".spec_bytes()
        }
        &&& args@[start]@ == "lake".spec_bytes()
        &&& args@[start + 1]@ == "-d".spec_bytes()
        &&& args@[start + 2]@ == "tools/lean-inspector-reg".spec_bytes()
        &&& args@[start + 3]@ == "script".spec_bytes()
        &&& args@[start + 4]@ == "run".spec_bytes()
        &&& args@[start + 5]@ == "leanInspector/shardModuleReports".spec_bytes()
    }
}

// The outer admission checks the DLL. The optional source from issued
// launchers and the last (request) argument are opaque, even on Unix.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == if shell {
        if shard_at(args, 1) { Some(1usize) } else { None }
    } else if shard_at(args, 3) { Some(3usize) }
        else if shard_at(args, 5) { Some(5usize) } else { None },
    result matches Some(start) ==> start + 7 == args.len(),
))]
fn shard_start(args: &[&[u8]], shell: bool) -> Option<usize> {
    use crate::byte_match::same_bytes;
    let start = match (shell, args.len()) {
        (true, 8)
            if same_bytes(
                args[0],
                "tools/scripts/worktree/lean-cache-run.sh".as_bytes(),
            ) =>
        {
            1
        }
        (false, 10) => 3,
        (false, 12) if same_bytes(args[2], "--donor-repository".as_bytes()) => 5,
        _ => return None,
    };
    if !shell
        && !(same_bytes(args[1], "with-cache-reader".as_bytes())
            && same_bytes(args[start - 1], "--".as_bytes()))
    {
        return None;
    }
    if same_bytes(args[start], "lake".as_bytes())
        && same_bytes(args[start + 1], "-d".as_bytes())
        && same_bytes(args[start + 2], "tools/lean-inspector-reg".as_bytes())
        && same_bytes(args[start + 3], "script".as_bytes())
        && same_bytes(args[start + 4], "run".as_bytes())
        && same_bytes(
            args[start + 5],
            "leanInspector/shardModuleReports".as_bytes(),
        )
    {
        Some(start)
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn shard_reader(args: &[OsString], shell: bool) -> Option<&[OsString]> {
    let words: Vec<_> = args.iter().map(|word| word.as_bytes()).collect();
    Some(&args[shard_start(&words, shell)?..])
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

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn recognizes_only_the_bound_shard_commands() {
    use std::os::unix::ffi::OsStringExt;
    for (shell, source) in [(false, false), (false, true), (true, false)] {
        let mut args = vec![OsString::from("reader.dll"), "with-cache-reader".into()];
        if source {
            args.extend(["--donor-repository".into(), OsString::from_vec(vec![0xff])]);
        }
        args.push("--".into());
        if shell {
            args = vec!["tools/scripts/worktree/lean-cache-run.sh".into()];
        }
        let start = args.len();
        args.extend([
            "lake".into(),
            "-d".into(),
            "tools/lean-inspector-reg".into(),
            "script".into(),
            "run".into(),
            "leanInspector/shardModuleReports".into(),
            OsString::from_vec(vec![0xfe]),
        ]);
        assert!(shard_reader(&args, !shell).is_none());
        for i in 0..args.len() {
            let opaque = (!shell && i == 0) || (source && i == 3) || i == args.len() - 1;
            for word in [OsString::new(), "--".into(), OsString::from_vec(vec![0xff])] {
                let mut changed = args.clone();
                changed[i] = word;
                if opaque || changed[i] == args[i] {
                    let command = shard_reader(&changed, shell).unwrap();
                    assert!(std::ptr::eq(command, &changed[start..]));
                } else {
                    assert_eq!(shard_reader(&changed, shell), None);
                }
            }
            let mut shortened = args.clone();
            shortened.remove(i);
            assert_eq!(shard_reader(&shortened, shell), None);
            let mut longer = args.clone();
            longer.insert(i, "extra".into());
            assert_eq!(shard_reader(&longer, shell), None);
        }
    }
}
