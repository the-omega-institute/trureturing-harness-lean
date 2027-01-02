//! Ordinary Report worker after source setup. Recovery and ordinary
//! publication share the protected readers, storage and settlement rules.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (allowed && role@ == "publish".spec_bytes()),
))]
fn authorized(allowed: bool, role: &[u8]) -> bool {
    allowed && crate::publication_policy::equal_bytes(role, "publish".as_bytes())
}

// A reuse checkpoint only saves local work. A previous writer's confirmation
// can never discharge this worker's unit or physical publication obligations.
#[cfg_attr(verus_keep_ghost, verus_spec(seed => ensures
    seed == (assigned && version && key && files == 3 && current),
))]
fn seeded(assigned: bool, version: bool, key: bool, files: usize, current: bool) -> bool {
    assigned && version && key && files == 3 && current
}

mod command;
mod lane;
#[cfg(not(verus_keep_ghost))]
pub(crate) use command::run;
#[cfg(not(verus_keep_ghost))]
pub(in crate::report_cache) use command::{Inspector, LegacyStage};

#[cfg(any(test, verus_keep_ghost))]
mod tests;
