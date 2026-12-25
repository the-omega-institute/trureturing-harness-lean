#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r <==> (regular && (mode & 0o111u32) != 0),
))]
pub fn executable(regular: bool, mode: u32) -> bool {
    regular && mode & 0o111 != 0
}
