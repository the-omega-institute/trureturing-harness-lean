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

// A directory scan may succeed with no rows even when a record exists.
// Conversely a tracked file may be absent because Git skipped its checkout.
enum Miss {
    Missing,
    Ignore { success: bool, quiet: bool },
    Index { success: bool, ordinary: bool },
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == match evidence {
    Miss::Missing => !listed,
    Miss::Ignore { success, quiet } => !listed && success && quiet,
    Miss::Index { success, ordinary } => listed && success && ordinary,
}))]
fn confirmed(listed: bool, evidence: Miss) -> bool {
    match evidence {
        Miss::Missing => !listed,
        Miss::Ignore { success, quiet } => !listed && success && quiet,
        Miss::Index { success, ordinary } => listed && success && ordinary,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(answer =>
    requires read.requires(()), confirm.requires((true,)), confirm.requires((false,)),
    ensures match visible {
        Err(_) => answer == Membership::Failed,
        Ok(listed) => match answer {
            Membership::Present => listed && read.ensures((), Membership::Present),
            Membership::Absent => (!listed || read.ensures((), Membership::Absent))
                && confirm.ensures((listed,), true),
            Membership::Failed => (listed && read.ensures((), Membership::Failed)) ||
                ((!listed || read.ensures((), Membership::Absent)) && confirm.ensures((listed,), false)),
        },
    },
))]
fn selected<E>(
    visible: Result<bool, E>,
    read: impl Fn() -> Membership,
    confirm: impl Fn(bool) -> bool,
) -> Membership {
    let listed = match visible {
        Ok(listed) => listed,
        Err(_) => return Membership::Failed,
    };
    if listed {
        match read() {
            Membership::Absent => (),
            other => return other,
        }
    }
    if confirm(listed) {
        Membership::Absent
    } else {
        Membership::Failed
    }
}

#[cfg(not(verus_keep_ghost))]
fn check_miss(path: &str, literal: &str, listed: bool) -> std::io::Result<Miss> {
    let mut git = std::process::Command::new("git");
    git.arg("--no-optional-locks")
        .env_remove("GIT_LITERAL_PATHSPECS");
    if listed {
        // Only H identifies a normal tracked deletion. S is skip-worktree.
        let result = git
            .args(["ls-files", "-z", "--full-name", "-t", "--", literal])
            .output()?;
        return Ok(Miss::Index {
            success: result.status.success(),
            ordinary: result.stdout == format!("H {path}\0").as_bytes(),
        });
    }
    match std::fs::symlink_metadata(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Miss::Missing),
        Err(e) => Err(e),
        Ok(_) => {
            // Respect ignored untracked files without reading their contents.
            // check-ignore rejects even implicit pathspec magic.
            let result = git
                .env_remove("GIT_GLOB_PATHSPECS")
                .env_remove("GIT_NOGLOB_PATHSPECS")
                .env_remove("GIT_ICASE_PATHSPECS")
                .args(["check-ignore", "--quiet", "--", path])
                .output()?;
            // An unreadable nested .gitignore can leave a parent exclusion
            // in force and still return success with a warning.
            Ok(Miss::Ignore {
                success: result.status.success(),
                quiet: result.stdout.is_empty() && result.stderr.is_empty(),
            })
        }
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
    selected(
        visible,
        || membership(std::path::Path::new("."), module),
        |listed| {
            let ok = check_miss(&path, &literal, listed)
                .is_ok_and(|evidence| confirmed(listed, evidence));
            if !ok {
                eprintln!("LEDGER_FROZEN_INVALID cannot confirm absence of {path}");
            }
            ok
        },
    )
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
