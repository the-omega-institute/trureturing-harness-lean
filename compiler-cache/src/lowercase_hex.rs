//! Fixed-width ASCII hex for publication and utility atom identifiers.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    value@.len() == width && forall|j: int| 0 <= j < value@.len() ==>
        (48 <= (#[trigger] value@[j]) <= 57 || 97 <= value@[j] <= 102)
)))]
pub fn lowercase_hex(value: &[u8], width: usize) -> bool {
    if value.len() != width {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant value.len() == width, i <= value.len(),
            forall|j: int| 0 <= j < i ==>
                (48 <= (#[trigger] value@[j]) <= 57 || 97 <= value@[j] <= 102),
        decreases value.len() - i,
    ))]
    while i < value.len() {
        let byte = value[i];
        if !matches!(byte, 48..=57 | 97..=102) {
            return false;
        }
        i += 1;
    }
    true
}
