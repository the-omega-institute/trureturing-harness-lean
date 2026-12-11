#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(report => ensures
    report == (generality == 73 || generality == 69)))]
pub fn instance_or_extremal(generality: u8) -> bool {
    generality == b'I' || generality == b'E'
}

#[cfg_attr(verus_keep_ghost, verus_spec(show => ensures show == (prior < 5)))]
pub fn show_detail(prior: usize) -> bool {
    prior < 5
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed ==
    ((65 <= byte && byte <= 90) || (97 <= byte && byte <= 122)
     || (48 <= byte && byte <= 57) || byte == 95 || byte == 46)))]
pub fn module_byte(byte: u8) -> bool {
    matches!(byte, b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'_' | b'.')
}
