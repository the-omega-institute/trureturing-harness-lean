#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
pub enum Installation {
    Ready,
    Run,
    Exhausted,
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures match next {
    Installation::Ready => cached || installed,
    Installation::Run => !cached && !installed && remaining > 0,
    Installation::Exhausted => !cached && !installed && remaining == 0,
}))]
pub fn installation(cached: bool, installed: bool, remaining: u64) -> Installation {
    if cached || installed {
        Installation::Ready
    } else if remaining == 0 {
        Installation::Exhausted
    } else {
        Installation::Run
    }
}
