//! Restore the compiler closure. Only the PR current job may seed Lake.
//! Seeds are never counted as exact compiler hits.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(enabled => ensures
    enabled <==> pull && current,
))]
fn seed_job(pull: bool, current: bool) -> bool {
    pull && current
}

#[cfg_attr(verus_keep_ghost,verus_spec(portable => ensures
    portable <==> project && !plugin && !extra && !conditional && !shared,
))]
fn portable(project: bool, plugin: bool, extra: bool, conditional: bool, shared: bool) -> bool {
    project && !plugin && !extra && !conditional && !shared
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
enum Choice {
    Skip,
    Exact,
    Seed,
}

#[cfg_attr(verus_keep_ghost,verus_spec(choice => ensures
    (choice is Exact) <==> keyed && matches,
    (choice is Seed) <==> keyed && !matches && compatible && portable,
    (choice is Skip) <==> !keyed || (!matches && (!compatible || !portable)),
))]
fn choose(keyed: bool, matches: bool, compatible: bool, portable: bool) -> Choice {
    if !keyed {
        Choice::Skip
    } else if matches {
        Choice::Exact
    } else if compatible && portable {
        Choice::Seed
    } else {
        Choice::Skip
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(result => ensures
    result <==> !seeding || reports || fallback,
))]
fn report_hits(seeding: bool, reports: bool, fallback: bool) -> bool {
    !seeding || reports || fallback
}

mod native;
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::run;

// The test module uses private native fixtures in Cargo builds.
#[cfg(verus_keep_ghost)]
mod tests;
