//! Byte comparisons and shard names used by both publication entry points.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(equal => ensures equal == (left@ == right@)))]
pub fn equal_bytes(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= left.len(), left.len() == right.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] left@[j]) == right@[j],
        decreases left.len() - i,
    ))]
    while i < left.len() {
        if left[i] != right[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(left@ =~= right@); }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    value@.len() == front@.len() + back@.len()
    && value@.subrange(0, front@.len() as int) == front@
    && value@.subrange(front@.len() as int, value@.len() as int) == back@
)))]
pub(crate) fn joined(value: &[u8], front: &[u8], back: &[u8]) -> bool {
    let boundary = front.len();
    boundary <= value.len()
        && value.len() - boundary == back.len()
        && equal_bytes(&value[0..boundary], front)
        && equal_bytes(&value[boundary..value.len()], back)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    value@.len() == width && forall|j: int| 0 <= j < value@.len() ==>
        (('0' as u8) <= (#[trigger] value@[j]) <= ('9' as u8) || ('a' as u8) <= value@[j] <= ('f' as u8))
)))]
pub fn lowercase_hex(value: &[u8], width: usize) -> bool {
    if value.len() != width {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant value.len() == width, i <= value.len(),
            forall|j: int| 0 <= j < i ==>
                (('0' as u8) <= (#[trigger] value@[j]) <= ('9' as u8) || ('a' as u8) <= value@[j] <= ('f' as u8)),
        decreases value.len() - i,
    ))]
    while i < value.len() {
        let byte = value[i];
        if !(('0' as u8) <= byte && byte <= ('9' as u8)
            || ('a' as u8) <= byte && byte <= ('f' as u8))
        {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (key.len() == 64 && forall|i: int| 0 <= i < key.len() ==>
        (48 <= #[trigger] key@[i] <= 57 || 97 <= key@[i] <= 102)),
))]
pub fn report_digest(key: &[u8]) -> bool {
    lowercase_hex(key, 64)
}

// Match the dot-separated ASCII names that the Report reader restores.
// Shard names also allow digits and hyphens at the start of a component.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (name.len() > 0 && name@[name.len() as int - 1] != 46 &&
        forall|j: int| 0 <= j < name.len() ==> (
            65 <= (#[trigger] name@[j]) <= 90 || 97 <= name@[j] <= 122 ||
            48 <= name@[j] <= 57 || name@[j] == 45 || name@[j] == 95 ||
            (name@[j] == 46 && j > 0 && name@[j - 1] != 46)
        )),
))]
fn shard_name(name: &[u8]) -> bool {
    if name.is_empty() || name[name.len() - 1] == ('.' as u8) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= name.len(), name.len() > 0, name@[name.len() as int - 1] != 46,
            forall|j: int| 0 <= j < i ==> (
                65 <= (#[trigger] name@[j]) <= 90 || 97 <= name@[j] <= 122 ||
                48 <= name@[j] <= 57 || name@[j] == 45 || name@[j] == 95 ||
                (name@[j] == 46 && j > 0 && name@[j - 1] != 46)
            ),
        decreases name.len() - i,
    ))]
    while i < name.len() {
        let b = name[i];
        let component = (('A' as u8) <= b && b <= ('Z' as u8))
            || (('a' as u8) <= b && b <= ('z' as u8))
            || (('0' as u8) <= b && b <= ('9' as u8))
            || b == ('-' as u8)
            || b == ('_' as u8);
        if !(component || (b == ('.' as u8) && i > 0 && name[i - 1] != ('.' as u8))) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn valid_name(name: &str) -> bool {
    shard_name(name.as_bytes())
}
