//! Shared selection for the public Lake archive and its private workspace.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (license || (inspector && (lean || manifest || config))),
))]
fn selected(license: bool, inspector: bool, lean: bool, manifest: bool, config: bool) -> bool {
    license || (inspector && (lean || manifest || config))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) const MAIN: &str = "tools/lean-inspector/DependencyReadoutMain.lean";

// #451 owns the readout root absent from the generic runtime. Never
// register the additional file for the shared judge or Report installer.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn manifest() -> String {
    let mut names: Vec<_> = include_str!("../../runtime-files.txt")
        .lines()
        .filter(|p| {
            selected(
                *p == "LICENSE",
                p.starts_with("tools/lean-inspector"),
                p.ends_with(".lean"),
                p.ends_with("/lake-manifest.json"),
                p.ends_with("/lakefile.toml"),
            )
        })
        .chain([MAIN])
        .collect();
    names.sort_unstable();
    names.join("\n") + "\n"
}
