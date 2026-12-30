//! The public Lake launcher needs Lean sources. Actions preparation only needs the project files.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (license || (inspector && (manifest || config || (lean && !dependencies)))),
))]
fn selected(
    license: bool,
    inspector: bool,
    lean: bool,
    manifest: bool,
    config: bool,
    dependencies: bool,
) -> bool {
    license || (inspector && (manifest || config || (lean && !dependencies)))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) const MAIN: &str = "tools/lean-inspector/DependencyReadoutMain.lean";

// #451 owns the readout root absent from the generic runtime. Never
// register the additional file for the shared judge or Report installer.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn manifest(dependencies: bool) -> String {
    let mut names: Vec<_> = include_str!("../../runtime-files.txt")
        .lines()
        .filter(|p| included(p, dependencies))
        .chain((!dependencies).then_some(MAIN))
        .collect();
    names.sort_unstable();
    names.join("\n") + "\n"
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn included(p: &str, dependencies: bool) -> bool {
    selected(
        p == "LICENSE",
        p.starts_with("tools/lean-inspector"),
        p.ends_with(".lean"),
        p.ends_with("/lake-manifest.json"),
        p.ends_with("/lakefile.toml") || p.ends_with("/lakefile.lean"),
        dependencies,
    )
}
