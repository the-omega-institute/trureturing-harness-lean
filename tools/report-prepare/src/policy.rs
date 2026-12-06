#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum Preparation {
    Full,
    Scoped,
    Measured,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Preparation::Measured)) <==> (has_roots && has_measurement_area),
    (result == Some(Preparation::Scoped)) <==> (has_roots && !has_measurement_area),
    (result == Some(Preparation::Full)) <==> (!has_roots && !has_measurement_area),
    (result == None::<Preparation>) <==> (!has_roots && has_measurement_area),
))]
pub fn preparation(has_roots: bool, has_measurement_area: bool) -> Option<Preparation> {
    match (has_roots, has_measurement_area) {
        (true, true) => Some(Preparation::Measured),
        (true, false) => Some(Preparation::Scoped),
        (false, false) => Some(Preparation::Full),
        (false, true) => None,
    }
}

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

/// The benchmark charges only the separately built reportWorkspace program.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (count == 1 && contains_workspace)))]
pub fn workspace_target(count: usize, contains_workspace: bool) -> bool {
    count == 1 && contains_workspace
}

/// A missing reader rejects preparation. A retained reader is rebuilt only on a stamp change.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() == present,
    result == Some(true) <==> (present && changed),
    result == Some(false) <==> (present && !changed)
))]
pub fn reader_rebuilt(present: bool, changed: bool) -> Option<bool> {
    if present {
        Some(changed)
    } else {
        None
    }
}

/// Recover the two atomic moves of the temporary Lake configuration. If the
/// prepared slot is empty, installation has happened. A saved original can
/// then be restored even if the reader removed the active directory.
#[cfg_attr(verus_keep_ghost, verus_spec(moves => ensures
    moves.0 == (!prepared && active),
    moves.1 == previous,
))]
pub fn recover_config(prepared: bool, active: bool, previous: bool) -> (bool, bool) {
    (!prepared && active, previous)
}
