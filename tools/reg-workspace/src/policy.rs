//! Decisions shared by the production adapter and Verus.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(same => ensures same == (left@ == right@)))]
fn same_bytes(left: &[u8], right: &[u8]) -> bool {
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

/// Lake pins accepted by offline Reg admission are full lowercase Git SHA-1 identifiers.
#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid == (revision.len() == 40
    && forall|i: int| 0 <= i < revision.len()
        ==> (48 <= #[trigger] revision@[i] <= 57 || 97 <= revision@[i] <= 102))))]
pub fn exact_oid(revision: &[u8]) -> bool {
    if revision.len() != 40 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= revision.len(), revision.len() == 40,
            forall|j: int| 0 <= j < i ==> (48 <= #[trigger] revision@[j] <= 57 || 97 <= revision@[j] <= 102),
        decreases revision.len() - i,
    ))]
    while i < revision.len() {
        let c = revision[i];
        if !(48 <= c && c <= 57 || 97 <= c && c <= 102) {
            return false;
        }
        i += 1;
    }
    true
}

/// Accept exactly one matching row per entry in the ordered, nonempty lock.
#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures accepted == (
    request.len() > 0 && request.len() == observed.len()
    && forall|i: int| 0 <= i < request.len() ==> (#[trigger] request@[i])@ == observed@[i]@)))]
pub fn complete_scope(request: &[Vec<u8>], observed: &[Vec<u8>]) -> bool {
    if request.is_empty() || request.len() != observed.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= request.len(), request.len() == observed.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] request@[j])@ == observed@[j]@,
        decreases request.len() - i,
    ))]
    while i < request.len() {
        if !same_bytes(&request[i], &observed[i]) {
            return false;
        }
        i += 1;
    }
    true
}
/// Retire host artifacts only after successful active preparation of an Omega lock.
#[cfg_attr(verus_keep_ghost, verus_spec(retire => ensures retire == (!staged && has_omega)))]
pub fn retire_after_prepare(staged: bool, has_omega: bool) -> bool {
    !staged && has_omega
}

/// A validated historical path is resolved by the installed Lake workspace.
#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    selected == if is_git { Some(registered) } else { None },
))]
pub fn interface_override<P>(registered: P, is_git: bool) -> Option<P> {
    if is_git {
        Some(registered)
    } else {
        None
    }
}

pub enum Workspace {
    Inspector,
    RegInspector,
    Bundled,
}

/// Omega is shared by all three workspaces. The bundled verifier owns its local interface.
#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    selected.0 == omega,
    selected.1 == match workspace {
        Workspace::Inspector | Workspace::RegInspector => interface,
        Workspace::Bundled => None,
    },
))]
pub fn workspace_pins<P>(
    workspace: Workspace,
    omega: Option<P>,
    interface: Option<P>,
) -> (Option<P>, Option<P>) {
    match workspace {
        Workspace::Inspector | Workspace::RegInspector => (omega, interface),
        Workspace::Bundled => (omega, None),
    }
}

pub enum MaterializedAction {
    Keep,
    RestoreMissing,
    PreserveAndRepair,
}

/// Compare the observed regular source file with the selected independent runtime bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Keep) == (present && same),
    (action is RestoreMissing) == !present,
    (action is PreserveAndRepair) == (present && !same),
))]
pub fn materialized_action(present: bool, same: bool) -> MaterializedAction {
    if !present {
        MaterializedAction::RestoreMissing
    } else if same {
        MaterializedAction::Keep
    } else {
        MaterializedAction::PreserveAndRepair
    }
}

/// Only an inapplicable check hands the target to the next allocator.
#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    (code == 0) == accepted,
    (code == 78) == (checking && !accepted),
    (code == 1) == (!checking && !accepted)))]
pub fn contributor_exit(checking: bool, accepted: bool) -> u8 {
    if accepted {
        0
    } else if checking {
        78
    } else {
        1
    }
}
