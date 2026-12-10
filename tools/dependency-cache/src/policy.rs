#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// The caller obtains the branch, event and source identity from the job environment.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    enabled && checked && accepted_branch && ((push && protected) || (dispatch && bound_source)))))]
pub fn save_allowed(
    enabled: bool,
    checked: bool,
    accepted_branch: bool,
    push: bool,
    protected: bool,
    dispatch: bool,
    bound_source: bool,
) -> bool {
    enabled && checked && accepted_branch && ((push && protected) || (dispatch && bound_source))
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid == (
    (65 <= byte && byte <= 90) || (97 <= byte && byte <= 122)
    || (48 <= byte && byte <= 57) || byte == 95 || byte == 46
    || byte == 47 || byte == 45 || byte == 42)))]
pub fn archive_path_byte(byte: u8) -> bool {
    (65 <= byte && byte <= 90)
        || (97 <= byte && byte <= 122)
        || (48 <= byte && byte <= 57)
        || matches!(byte, 95 | 46 | 47 | 45 | 42)
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (suffix@.len() == 0 || suffix@[0] == 47)))]
pub fn archive_root_boundary(suffix: &[u8]) -> bool {
    suffix.is_empty() || suffix[0] == 47
}

#[derive(Clone, Copy)]
pub enum ProjectKeys {
    Omit,
    CheckPaths,
    Emit,
    Only,
}

// The output mode always validates the registered project layer before emitting it.
#[cfg_attr(verus_keep_ghost, verus_spec(flags => ensures
    flags.0 == !matches!(mode, ProjectKeys::Omit),
    flags.1 == (matches!(mode, ProjectKeys::Emit) || matches!(mode, ProjectKeys::Only)),
    flags.1 ==> flags.0))]
pub fn project_outputs(mode: ProjectKeys) -> (bool, bool) {
    match mode {
        ProjectKeys::Omit => (false, false),
        ProjectKeys::CheckPaths => (true, false),
        ProjectKeys::Emit | ProjectKeys::Only => (true, true),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    selected == !matches!(mode, ProjectKeys::Only)))]
pub fn selects_dependency(mode: ProjectKeys) -> bool {
    !matches!(mode, ProjectKeys::Only)
}
