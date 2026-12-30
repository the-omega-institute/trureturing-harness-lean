use crate::byte_match::same_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

pub enum Entry {
    Run,
    Help,
    Version,
    Usage,
}

#[cfg_attr(verus_keep_ghost, verus_spec(entry => ensures
    (entry == Entry::Run) <==> (args.len() == 2 && args@[0]@ == "--host-root".spec_bytes()
        && args@[1].len() > 0 && (args@[1].len() < 2 || args@[1]@[0] != 45 || args@[1]@[1] != 45)),
    (entry == Entry::Help) <==> (args.len() == 1 && args@[0]@ == "--help".spec_bytes()),
    (entry == Entry::Version) <==> (args.len() == 1 && args@[0]@ == "--version".spec_bytes()),
))]
pub fn entry(args: &[&[u8]]) -> Entry {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("--help");
        reveal_strlit("--version");
        vstd::string::is_ascii_spec_bytes("--help");
        vstd::string::is_ascii_spec_bytes("--version");
    }
    if args.len() == 2 && same_bytes(args[0], "--host-root".as_bytes()) {
        let root = args[1];
        if !root.is_empty() && (root.len() < 2 || root[0] != 45 || root[1] != 45) {
            return Entry::Run;
        }
    }
    if args.len() == 1 && same_bytes(args[0], "--help".as_bytes()) {
        return Entry::Help;
    }
    if args.len() == 1 && same_bytes(args[0], "--version".as_bytes()) {
        return Entry::Version;
    }
    Entry::Usage
}

#[cfg_attr(verus_keep_ghost, verus_spec(charge => ensures
    charge == (budget.len() > 0 && active@ != "1".spec_bytes()),
))]
pub fn charge_capacity(budget: &[u8], active: &[u8]) -> bool {
    !budget.is_empty() && !same_bytes(active, "1".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    code.is_some() ==> result == code.unwrap(),
    code.is_none() && signal.is_some() && signal.unwrap() < 128 ==> result == 128 + signal.unwrap() as int,
    code.is_none() && (signal.is_none() || signal.unwrap() >= 128) ==> result == 1,
))]
pub fn child_status(code: Option<u8>, signal: Option<u8>) -> u8 {
    match (code, signal) {
        (Some(code), _) => code,
        (None, Some(n)) if n < 128 => 128 + n,
        _ => 1,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (if missing { 127int } else { 126int })))]
pub fn launch_failure(missing: bool) -> u8 {
    if missing {
        127
    } else {
        126
    }
}

pub enum Stage {
    Build,
    CompiledJudge,
    TypedCapacity,
}

pub enum Transition {
    Run(Stage),
    Failed(u8),
    Complete,
}

/// Decide what can run after the current stage's observed exit status.
#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    status != 0 ==> next == Transition::Failed(status),
    status == 0 ==> match stage {
        Stage::Build => next == Transition::Run(Stage::CompiledJudge),
        Stage::CompiledJudge => next == Transition::Run(Stage::TypedCapacity),
        Stage::TypedCapacity => next == Transition::Complete,
    },
))]
pub fn advance(stage: Stage, status: u8) -> Transition {
    if status != 0 {
        return Transition::Failed(status);
    }
    match stage {
        Stage::Build => Transition::Run(Stage::CompiledJudge),
        Stage::CompiledJudge => Transition::Run(Stage::TypedCapacity),
        Stage::TypedCapacity => Transition::Complete,
    }
}
