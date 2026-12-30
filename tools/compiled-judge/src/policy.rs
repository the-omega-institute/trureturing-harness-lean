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
    (entry == Entry::Run) <==> (args.len() == 2 && args@[0]@ == "--typed-capacity-root".spec_bytes()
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
    if args.len() == 2 && same_bytes(args[0], "--typed-capacity-root".as_bytes()) {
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

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (dev == root_dev && ino == root_ino && exclusive && owner),
))]
pub fn checkout(
    dev: u64,
    ino: u64,
    root_dev: u64,
    root_ino: u64,
    exclusive: bool,
    owner: bool,
) -> bool {
    dev == root_dev && ino == root_ino && exclusive && owner
}

#[cfg_attr(
    not(verus_keep_ghost),
    derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)
)]
pub enum Side {
    Left,
    Right,
    ConflictRight,
    SharedRight,
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Copy, Debug))]
pub enum Case {
    Alone(Side),
    Compare(Side, bool),
    Collision(bool),
    Retry,
}

#[cfg_attr(verus_keep_ghost, verus_spec(case => ensures
    step == 0 ==> case == Some(Case::Alone(Side::Left)),
    step == 1 ==> case == Some(Case::Alone(Side::Right)),
    step == 2 ==> case == Some(Case::Alone(Side::ConflictRight)),
    3 <= step <= 4 ==> case == Some(Case::Compare(Side::Right, step == 4)),
    5 <= step <= 6 ==> case == Some(Case::Compare(Side::SharedRight, step == 6)),
    7 <= step <= 8 ==> case == Some(Case::Collision(step == 8)),
    step == 9 ==> case == Some(Case::Retry),
    case.is_none() == (step >= 10),
))]
pub fn plan(step: usize) -> Option<Case> {
    match step {
        0 => Some(Case::Alone(Side::Left)),
        1 => Some(Case::Alone(Side::Right)),
        2 => Some(Case::Alone(Side::ConflictRight)),
        3 | 4 => Some(Case::Compare(Side::Right, step == 4)),
        5 | 6 => Some(Case::Compare(Side::SharedRight, step == 6)),
        7 | 8 => Some(Case::Collision(step == 8)),
        9 => Some(Case::Retry),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match case {
        Case::Alone(side) => result == (side, None::<Side>, false, false),
        Case::Compare(side, split) => result == (Side::Left, Some(side), split, false),
        Case::Collision(split) => result == (Side::Left, Some(Side::ConflictRight), split, true),
        Case::Retry => result == (Side::Left, Some(Side::Right), true, false),
    },
))]
pub fn request(case: Case) -> (Side, Option<Side>, bool, bool) {
    match case {
        Case::Alone(side) => (side, None, false, false),
        Case::Compare(side, split) => (Side::Left, Some(side), split, false),
        Case::Collision(split) => (Side::Left, Some(Side::ConflictRight), split, true),
        Case::Retry => (Side::Left, Some(Side::Right), true, false),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (if collision { !success && exit_one && diagnostic && unchanged } else { success }),
))]
pub fn outcome(
    collision: bool,
    success: bool,
    exit_one: bool,
    diagnostic: bool,
    unchanged: bool,
) -> bool {
    if collision {
        !success && exit_one && diagnostic && unchanged
    } else {
        success
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (empty_start && first_ok && populated && inherited && (second_ok != collision)
        && (!collision || preserved)),
))]
pub fn split_trace(
    collision: bool,
    empty_start: bool,
    first_ok: bool,
    populated: bool,
    inherited: bool,
    second_ok: bool,
    preserved: bool,
) -> bool {
    empty_start
        && first_ok
        && populated
        && inherited
        && second_ok != collision
        && (!collision || preserved)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (count == 1 && records && module && source && digest),
))]
pub fn evidence(count: usize, records: bool, module: bool, source: bool, digest: bool) -> bool {
    count == 1 && records && module && source && digest
}

// Each NativeCapacity target registers exactly one source-bound occurrence.
// This is a fixture invariant, not a restriction on ordinary Report modules.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (root && named && inventory && registered),
))]
pub fn occurrence(root: bool, named: bool, inventory: bool, registered: bool) -> bool {
    root && named && inventory && registered
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (declarations > 0 && members > 0),
))]
pub fn populated(declarations: usize, members: usize) -> bool {
    declarations > 0 && members > 0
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

// Only the pinned producer's four arguments are valid via its private alias.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (args.len() == 4 && args@[0]@ == "-I".spec_bytes()
        && args@[1]@ == "tools/lean-inspector/materials.py".spec_bytes()
        && args@[2]@ == "stream".spec_bytes() && args@[3].len() > 0),
))]
pub fn writer(args: &[&[u8]]) -> bool {
    args.len() == 4
        && same_bytes(args[0], "-I".as_bytes())
        && same_bytes(args[1], "tools/lean-inspector/materials.py".as_bytes())
        && same_bytes(args[2], "stream".as_bytes())
        && !args[3].is_empty()
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn planned(i:usize) -> Case {
        if i == 0 { Case::Alone(Side::Left) }
        else if i == 1 { Case::Alone(Side::Right) }
        else if i == 2 { Case::Alone(Side::ConflictRight) }
        else if i <= 4 { Case::Compare(Side::Right, i == 4) }
        else if i <= 6 { Case::Compare(Side::SharedRight, i == 6) }
        else if i <= 8 { Case::Collision(i == 8) }
        else { Case::Retry }
    }
    pub open spec fn failed<S,E,F: Fn(Case,S) -> Result<S,E>>(initial:S, run:F, e:E) -> bool {
        exists|i:usize,prev:S| i < 10 && passed(initial,run,i,prev)
            && #[trigger] run.ensures((planned(i),prev),Err::<S,E>(e))
    }
    pub open spec fn passed<S,E,F: Fn(Case,S) -> Result<S,E>>(initial:S, run:F, end:usize, state:S) -> bool
        decreases end,
    {
        if end == 0 { initial == state } else {
            let i = (end-1) as usize;
            exists|prev:S| passed(initial,run,i,prev)
                && #[trigger] run.ensures((planned(i),prev), Ok::<S,E>(state))
        }
    }
}

// An error must come from the first failed request, with the state produced
// by the complete successful prefix. Only all ten successful calls can pass.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|c:Case,s:S| #[trigger] run.requires((c,s)),
    ensures match result {
        Ok(()) => exists|state:S| #[trigger] passed(initial,run,10,state),
        Err(e) => failed(initial,run,e),
    },
))]
pub fn drive<S, E, F: Fn(Case, S) -> Result<S, E>>(initial: S, run: F) -> Result<(), E> {
    let mut state = initial;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=10, passed(initial,run,i,state),
            forall|c:Case,s:S| #[trigger] run.requires((c,s)),
        decreases 10-i,
    ))]
    while i < 10 {
        let case = plan(i).unwrap();
        #[cfg(verus_keep_ghost)]
        proof! { assert(case == planned(i)); }
        match run(case, state) {
            Ok(next) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((((i+1) as usize)-1) as usize == i);
                    assert(exists|prev:S| passed(initial,run,i,prev)
                        && #[trigger] run.ensures((planned(i),prev),Ok::<S,E>(next)));
                }
                state = next;
            }
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(exists|j:usize,prev:S| j<10 && passed(initial,run,j,prev)
                        && #[trigger] run.ensures((planned(j),prev),Err::<S,E>(e)));
                    assert(failed(initial,run,e));
                }
                return Err(e);
            }
        }
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(label => ensures
    match side {
        Side::Left => label@ == "Left"@,
        Side::Right => label@ == "Right"@,
        Side::ConflictRight => label@ == "ConflictRight"@,
        Side::SharedRight => label@ == "SharedRight"@,
    },
))]
pub fn label(side: Side) -> &'static str {
    match side {
        Side::Left => "Left",
        Side::Right => "Right",
        Side::ConflictRight => "ConflictRight",
        Side::SharedRight => "SharedRight",
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (line@ == "lean-inspector: incomplete_closure:dtr.generated_target:NativeCapacity.shared".spec_bytes()),
))]
pub fn diagnostic(line: &[u8]) -> bool {
    same_bytes(
        line,
        "lean-inspector: incomplete_closure:dtr.generated_target:NativeCapacity.shared".as_bytes(),
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (validated && equivalent && owner && path),
))]
pub fn binding(validated: bool, equivalent: bool, owner: bool, path: bool) -> bool {
    validated && equivalent && owner && path
}

pub enum Compare {
    Single,
    SaveDistinct,
    SaveShared,
    CheckDistinct,
    CheckShared,
    Preserve,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    match case {
        Case::Alone(_) => action == Compare::Single,
        Case::Collision(_) => action == Compare::Preserve,
        Case::Retry => action == Compare::CheckDistinct,
        Case::Compare(side, split) => action == if side == Side::SharedRight {
            if split { Compare::CheckShared } else { Compare::SaveShared }
        } else if split { Compare::CheckDistinct } else { Compare::SaveDistinct },
    },
))]
pub fn comparison(case: Case) -> Compare {
    match case {
        Case::Alone(_) => Compare::Single,
        Case::Collision(_) => Compare::Preserve,
        Case::Compare(Side::SharedRight, true) => Compare::CheckShared,
        Case::Compare(Side::SharedRight, false) => Compare::SaveShared,
        Case::Compare(_, false) => Compare::SaveDistinct,
        Case::Compare(_, true) | Case::Retry => Compare::CheckDistinct,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (present && single_path && absolute && single_root),
))]
pub fn lean_environment(
    present: bool,
    single_path: bool,
    absolute: bool,
    single_root: bool,
) -> bool {
    present && single_path && absolute && single_root
}
