#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Declaration names can contain this marker anywhere, including quoted Lean names.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> bytes@.len() == 9 && bytes@[0] == 40 && bytes@[1] == 112 &&
      bytes@[2] == 114 && bytes@[3] == 105 && bytes@[4] == 118 && bytes@[5] == 97 &&
      bytes@[6] == 116 && bytes@[7] == 101 && bytes@[8] == 41))]
pub fn private_marker(bytes: &[u8]) -> bool {
    bytes.len() == 9
        && bytes[0] == 40u8
        && bytes[1] == 112u8
        && bytes[2] == 114u8
        && bytes[3] == 105u8
        && bytes[4] == 118u8
        && bytes[5] == 97u8
        && bytes[6] == 116u8
        && bytes[7] == 101u8
        && bytes[8] == 41u8
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> completed && rows > 0 && !malformed))]
pub fn publish(completed: bool, rows: usize, malformed: bool) -> bool {
    completed && rows > 0 && !malformed
}
