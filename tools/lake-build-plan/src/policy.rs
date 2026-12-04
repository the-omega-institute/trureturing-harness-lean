#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Copy, Debug, PartialEq, Eq))]
pub enum Workspace {
    Root,
    Inspector,
    Reg,
    Downstream,
}

#[cfg_attr(verus_keep_ghost, verus_spec(workspace => ensures
    (workspace == Workspace::Downstream) == downstream,
    (workspace == Workspace::Reg) == (!downstream && reg),
    (workspace == Workspace::Inspector) == (!downstream && !reg && inspector),
    (workspace == Workspace::Root) == (!downstream && !reg && !inspector),
))]
pub fn workspace(downstream: bool, reg: bool, inspector: bool) -> Workspace {
    if downstream {
        Workspace::Downstream
    } else if reg {
        Workspace::Reg
    } else if inspector {
        Workspace::Inspector
    } else {
        Workspace::Root
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(merge => ensures merge == (has_inspector && has_downstream)))]
pub fn share_inspector_graph(has_inspector: bool, has_downstream: bool) -> bool {
    has_inspector && has_downstream
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures selected == (has_targets || (full && available))))]
pub fn select_workspace(has_targets: bool, full: bool, available: bool) -> bool {
    has_targets || (full && available)
}
