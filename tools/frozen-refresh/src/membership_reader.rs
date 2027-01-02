//! Installed only as the refresh driver's private membership reader.
#[path = "../../shared/frozen_membership.rs"]
mod frozen_membership;
#[cfg(not(verus_keep_ghost))]
#[path = "../../shared/frozen_path.rs"]
mod frozen_path;
#[path = "../../../compiler-cache/src/git_inventory.rs"]
mod git_inventory;

#[cfg(not(verus_keep_ghost))]
fn main() {
    use frozen_membership::{record::query, status};
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if let [verb, module] = args.as_slice() {
        if verb == "membership" {
            std::process::exit(status(query(module)));
        }
    }
    eprintln!("usage: trureturing-lean-deposit membership MODULE.lean");
    std::process::exit(2);
}
