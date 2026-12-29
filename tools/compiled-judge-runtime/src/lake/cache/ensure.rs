//! Admit only the Report worker's own Lake directory.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::Stamp;
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use admission::Admission;
#[cfg(not(verus_keep_ghost))]
use receipt::Receipt;

#[cfg_attr(test, derive(Debug, PartialEq))]
enum Route {
    Present,
    Fetch,
    Refuse,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == Route::Present) <==> (*current == Stamp::Match),
    (route == Route::Fetch) <==> (*current == Stamp::Missing),
    (route == Route::Refuse) <==> (*current == Stamp::Mismatch || current is Corrupt),
))]
fn route(current: &Stamp) -> Route {
    match current {
        Stamp::Match => Route::Present,
        Stamp::Missing => Route::Fetch,
        Stamp::Mismatch | Stamp::Corrupt(_) => Route::Refuse,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(in crate::lake) enum Preparation {
    Complete(Prepared),
    Refused(Vec<u8>),
}

#[cfg(not(verus_keep_ghost))]
impl Preparation {
    pub(in crate::lake) fn finish(self, admission: &Admission, argv: &[OsString]) -> Result<u8> {
        match self {
            Self::Complete(cache) => cache.finish(admission, argv),
            Self::Refused(line) => {
                use std::io::Write;
                io::stderr().write_all(&line)?;
                Ok(2)
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(in crate::lake) fn prepare(admission: &Admission) -> Result<Preparation> {
    let lake = admission.owned_lake()?;
    let mut miss = None;
    let result = (|| -> Result<Prepared> {
        let existing = match inspect(lake)? {
            Some(kind) if kind.is_dir() => true,
            Some(_) => {
                miss = Some("corrupt");
                return Err(".lake exists but is not a directory".into());
            }
            None => false,
        };
        let current = stamp(lake, &admission.pins.mathlib);
        let action = route(&current);
        if matches!(action, Route::Refuse) {
            if let Stamp::Corrupt(reason) = current {
                miss = Some("corrupt");
                return Err(reason.into());
            }
            miss = Some("mismatch");
            return Err("cache producer stamp mathlib partition or platform does not match".into());
        }
        let linked = worktrees::linked(admission.root())?;
        let project = Warmth::probe(&lake.join("build/lib/lean"));
        if matches!(action, Route::Present) {
            return Prepared::matching(admission, project, linked);
        }
        if existing {
            miss = Some("missing");
            admission.before_provision()?;
        }
        Prepared::from_fetch(admission, existing, project, linked)
    })();
    match result {
        Ok(prepared) => Ok(Preparation::Complete(prepared)),
        Err(error) => {
            let mut receipt =
                Receipt::new("failed", admission.root(), Some(&admission.pins.identity));
            receipt.stamp_miss = miss;
            let reason = error.to_string();
            receipt.reason = Some(&reason);
            Ok(Preparation::Refused(receipt.render()?))
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn only_an_absent_stamp_allows_provisioning() {
    assert_eq!(route(&Stamp::Match), Route::Present);
    assert_eq!(route(&Stamp::Missing), Route::Fetch);
    assert_eq!(route(&Stamp::Mismatch), Route::Refuse);
    assert_eq!(route(&Stamp::Corrupt("invalid".into())), Route::Refuse);
}
