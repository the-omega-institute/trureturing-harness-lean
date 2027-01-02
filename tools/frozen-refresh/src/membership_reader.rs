//! Installed only as the refresh driver's private membership reader.
#[path = "../../shared/frozen_membership.rs"]
mod frozen_membership;
#[cfg(not(verus_keep_ghost))]
#[path = "../../shared/frozen_path.rs"]
mod frozen_path;
#[path = "../../../compiler-cache/src/git_inventory.rs"]
mod git_inventory;

use frozen_membership::Membership;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures match answer {
    Membership::Present => code == 0,
    Membership::Absent => code == 1,
    Membership::Failed => code == 2,
}))]
fn status(answer: Membership) -> i32 {
    match answer {
        Membership::Present => 0,
        Membership::Absent => 1,
        Membership::Failed => 2,
    }
}

// Only a successful miss may bypass record validation and report absence.
#[cfg_attr(verus_keep_ghost, verus_spec(answer =>
    requires read.requires(()),
    ensures match visible {
        Err(_) => answer == Membership::Failed,
        Ok(false) => answer == Membership::Absent,
        Ok(true) => read.ensures((), answer),
    },
))]
fn selected<E>(visible: Result<bool, E>, read: impl Fn() -> Membership) -> Membership {
    match visible {
        Err(_) => Membership::Failed,
        Ok(false) => Membership::Absent,
        Ok(true) => read(),
    }
}

// The public pre-edit query checks Git visibility before inspecting the record.
// Deposit checks the disk directly before and after a write.
#[cfg(not(verus_keep_ghost))]
fn query(module: &std::ffi::OsStr) -> Membership {
    use frozen_membership::record::{membership, relative_path};
    let Some((module, path)) = module
        .to_str()
        .and_then(|m| relative_path(m).ok().map(|path| (m, path)))
    else {
        eprintln!("USAGE: StrataLint ledger-frozen --target D5/.../*.lean");
        return Membership::Failed;
    };
    let literal = format!(":(literal){path}");
    let visible = git_inventory::inventory(&[&literal], false)
        .map(|entries| entries.contains_key(&path))
        .inspect_err(|e| eprintln!("LEDGER_FROZEN_INVALID {e}"));
    selected(visible, || membership(std::path::Path::new("."), module))
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if let [verb, module] = args.as_slice() {
        if verb == "membership" {
            std::process::exit(status(query(module)));
        }
    }
    eprintln!("usage: trureturing-lean-deposit membership MODULE.lean");
    std::process::exit(2);
}
