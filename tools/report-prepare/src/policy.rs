#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Unset and empty producer selections both request the host's default build.
#[cfg_attr(verus_keep_ghost, verus_spec(build => ensures
    build == (selection.len() == 0)))]
pub fn needs_producer_build(selection: &[u8]) -> bool {
    selection.is_empty()
}

/// A full build is explicitly enabled with the single ASCII byte '1'.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (flag.len() == 1 && flag[0] == 49u8)))]
pub fn full_build_enabled(flag: &[u8]) -> bool {
    flag.len() == 1 && flag[0] == 49u8
}

/// The character grammar of package and target names in the adopted program list.
#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == ((65 <= byte <= 90) || (97 <= byte <= 122)
        || (!first && ((48 <= byte <= 57) || byte == 95 || byte == 46)))))]
pub fn program_character(byte: u8, first: bool) -> bool {
    (65u8 <= byte && byte <= 90u8)
        || (97u8 <= byte && byte <= 122u8)
        || (!first && ((48u8 <= byte && byte <= 57u8) || byte == 95u8 || byte == 46u8))
}

/// POSIX wait observations supplied by the process runner are either an exit
/// code or a terminating signal, just as in Python's subprocess.returncode.
#[cfg_attr(verus_keep_ghost, verus_spec(code => requires
    -127 <= wait_result && wait_result <= 255,
    ensures 0 <= code && code <= 255,
            wait_result >= 0 ==> code == wait_result,
            wait_result < 0 ==> code as int == 128 - wait_result as int))]
pub fn process_code(wait_result: i32) -> i32 {
    if wait_result < 0 {
        128 - wait_result
    } else {
        wait_result
    }
}

/// Only printable ASCII excluding backslash and question mark belongs to registered paths.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (32 <= byte <= 126 && byte != 92 && byte != 63)))]
pub fn registered_byte(byte: u8) -> bool {
    (32u8 <= byte && byte <= 126u8) && byte != 92u8 && byte != 63u8
}

/// Exclusions precede selection. A required include needs a surviving file.
#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (optional || count > 0)))]
pub fn include_satisfied(optional: bool, count: usize) -> bool {
    optional || count > 0
}

/// Registered path components exclude the empty, current-directory and parent-directory names.
#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (component.len() > 0 &&
        !(component.len() == 1 && component[0] == 46u8) &&
        !(component.len() == 2 && component[0] == 46u8 && component[1] == 46u8))))]
pub fn registered_component(component: &[u8]) -> bool {
    !component.is_empty()
        && !(component.len() == 1 && component[0] == 46)
        && !(component.len() == 2 && component[0] == 46 && component[1] == 46)
}
