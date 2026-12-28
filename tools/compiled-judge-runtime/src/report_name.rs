//! Report names use nonempty dot-separated ASCII components. Digits and
//! hyphens may start a component. Ordinary prebuilt diagnostics exclude hyphens.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn valid(name: Seq<u8>) -> bool {
        name.len() > 0 && name[name.len() as int - 1] != 46 &&
            forall|j: int| 0 <= j < name.len() ==> (
                65 <= (#[trigger] name[j]) <= 90 || 97 <= name[j] <= 122 ||
                48 <= name[j] <= 57 || name[j] == 45 || name[j] == 95 ||
                (name[j] == 46 && j > 0 && name[j - 1] != 46)
            )
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == valid(name@)))]
pub(crate) fn shard_name(name: &[u8]) -> bool {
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

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == valid(vstd::utf8::encode_utf8(name@)),
))]
pub(crate) fn valid_name(name: &str) -> bool {
    shard_name(name.as_bytes())
}
