#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Compare raw Unix arguments, including non-UTF-8 inputs.
#[cfg_attr(verus_keep_ghost, verus_spec(equal => ensures equal <==> a@ == b@))]
fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j],
        decreases a.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(a@ =~= b@); }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(found => ensures
    match found {
        Some(i) => args.len() == 1 && i < names.len() && names@[i as int]@ == args@[0]@
            && forall|j: int| 0 <= j < i ==> (#[trigger] names@[j])@ != args@[0]@,
        None => args.len() != 1 || forall|j: int| 0 <= j < names.len() ==> (#[trigger] names@[j])@ != args@[0]@,
    },
))]
pub fn command(args: &[&[u8]], names: &[&[u8]]) -> Option<usize> {
    if args.len() != 1 {
        return None;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant args.len() == 1, i <= names.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] names@[j])@ != args@[0]@,
        decreases names.len() - i,
    ))]
    while i < names.len() {
        if same(names[i], args[0]) {
            return Some(i);
        }
        i += 1;
    }
    None
}
