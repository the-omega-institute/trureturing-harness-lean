//! Build the two high-memory Lean roots in order, stopping on the first failed build.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
enum Next {
    Build,
    Skip,
    Stop,
}

#[cfg_attr(verus_keep_ghost, verus_spec(step => ensures
    (step == Next::Stop) <==> !previous_ok,
    (step == Next::Build) <==> (previous_ok && present),
    (step == Next::Skip) <==> (previous_ok && !present),
))]
fn next(previous_ok: bool, present: bool) -> Next {
    if !previous_ok {
        Next::Stop
    } else if present {
        Next::Build
    } else {
        Next::Skip
    }
}

#[cfg(not(verus_keep_ghost))]
const ROOTS: [&str; 2] = [
    "D5/S1/Recurrence/Parity/ExponentialImplicitParityPeriodThree.lean",
    "D5/S0/Certificates/Games/VersionBOddCountUnderdetermines.lean",
];

#[cfg(not(verus_keep_ghost))]
fn sequence(mut present: impl FnMut(&str) -> bool, mut build: impl FnMut(&str) -> bool) -> bool {
    let mut ok = true;
    for root in ROOTS {
        match next(ok, ok && present(root)) {
            Next::Build => ok = build(root),
            Next::Skip => {}
            Next::Stop => return false,
        }
    }
    ok
}

#[cfg(not(verus_keep_ghost))]
pub fn run(lane: &std::path::Path) -> u8 {
    if !lane.is_dir() {
        eprintln!("OOM_GUARD status=failed reason=no-such-lane");
        return 2;
    }
    let ok = sequence(
        |root| lane.join(root).is_file(),
        |root| {
            std::process::Command::new("make")
                .arg("-C")
                .arg(lane)
                .arg("lean")
                .arg(format!("LEAN_TARGETS={root}"))
                .status()
                .is_ok_and(|s| s.success())
        },
    );
    if !ok {
        eprintln!("OOM_GUARD status=failed");
        return 1;
    }
    println!("OOM_GUARD status=complete");
    0
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn builds_each_present_target_in_order_and_stops_on_failure() {
        for mask in 0..4 {
            for fail in [None, Some(ROOTS[0]), Some(ROOTS[1])] {
                let mut visited = Vec::new();
                let ok = sequence(
                    |root| mask & (if root == ROOTS[0] { 1 } else { 2 }) != 0,
                    |root| {
                        visited.push(root.to_owned());
                        Some(root) != fail
                    },
                );
                let mut expected = Vec::new();
                if mask & 1 != 0 {
                    expected.push(ROOTS[0]);
                }
                if mask & 2 != 0 && !expected.contains(&fail.unwrap_or("")) {
                    expected.push(ROOTS[1]);
                }
                assert_eq!(visited, expected);
                assert_eq!(ok, !expected.contains(&fail.unwrap_or("")));
            }
        }
    }
}
