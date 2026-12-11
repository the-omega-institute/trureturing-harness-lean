#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// None for the floor represents a valid decimal larger than any kernel counter.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
  (result <==> free.is_none() || max.is_none() ||
    (floor.is_some() && free.is_some() && free.unwrap() >= floor.unwrap()))))]
pub fn ready(free: Option<u64>, max: Option<u64>, floor: Option<u64>) -> bool {
    match (free, max, floor) {
        (Some(n), Some(_), Some(min)) => n >= min,
        (Some(_), Some(_), None) => false,
        _ => true,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
  (result.is_some() <==> index < capacity && index + 1 < capacity) &&
  (result.is_some() ==> result.unwrap() == index + 1 && result.unwrap() < capacity)))]
pub fn next(index: u64, capacity: u64) -> Option<u64> {
    if index < capacity && index + 1 < capacity {
        Some(index + 1)
    } else {
        None
    }
}
