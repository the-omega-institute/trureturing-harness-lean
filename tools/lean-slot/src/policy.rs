#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy)]
pub struct Identity {
    pub device: u64,
    pub inode: u64,
}

#[cfg_attr(verus_keep_ghost, verus_spec(owned => ensures
    owned == (record_matches && created.device == observed.device && created.inode == observed.inode),
))]
pub fn owns(created: Identity, observed: Identity, record_matches: bool) -> bool {
    record_matches && created.device == observed.device && created.inode == observed.inode
}

#[cfg_attr(verus_keep_ghost, verus_spec(admitted => ensures
    admitted == (exclusive_publish && guard_owned && slot_owned),
    admitted ==> guard_owned && slot_owned,
))]
pub fn admits(exclusive_publish: bool, guard_owned: bool, slot_owned: bool) -> bool {
    exclusive_publish && guard_owned && slot_owned
}
