#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum Attempt {
    Installed,
    Retry(u64),
    Exhausted,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires 1 <= current <= limit,
    ensures
        (result == Attempt::Installed) == success,
        (result == Attempt::Exhausted) == (!success && current == limit),
        match result {
            Attempt::Retry(next) => !success && current < next <= limit && next == current + 1,
            _ => true,
        },
))]
pub fn after_attempt(success: bool, current: u64, limit: u64) -> Attempt {
    if success {
        Attempt::Installed
    } else if current < limit {
        Attempt::Retry(current + 1)
    } else {
        Attempt::Exhausted
    }
}
