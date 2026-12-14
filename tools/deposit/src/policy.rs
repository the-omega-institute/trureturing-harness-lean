#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
pub enum Membership {
    Present,
    Absent,
    Failed(i32),
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Membership::Present => status == 0,
    Membership::Absent => status == 1 && !diagnostic,
    Membership::Failed(code) => status != 0 && (status != 1 || diagnostic)
        && code == (if status == 1 { 2 } else { status }),
}))]
pub fn membership(status: i32, diagnostic: bool) -> Membership {
    match status {
        0 => Membership::Present,
        1 if !diagnostic => Membership::Absent,
        1 => Membership::Failed(2),
        code => Membership::Failed(code),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (required || installed)
))]
pub fn use_packaged_ledger(required: bool, installed: bool) -> bool {
    required || installed
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Membership::Present => readable && found && valid,
    Membership::Absent => readable && !found && !valid,
    Membership::Failed(code) => code == 2 && (!readable || found != valid),
}))]
pub fn state_membership(readable: bool, found: bool, valid: bool) -> Membership {
    match (readable, found, valid) {
        (true, true, true) => Membership::Present,
        (true, false, false) => Membership::Absent,
        _ => Membership::Failed(2),
    }
}
