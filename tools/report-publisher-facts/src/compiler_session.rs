//! In-memory compiler plan and refresh schedule for the Report coordinator.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
const REFRESH_INTERVAL_NS: u64 = 120_000_000_000;

pub(crate) struct Session<T> {
    preferred: Option<u64>,
    held: Option<T>,
    last_refresh_ns: Option<u64>,
}

pub(crate) enum Update<T> {
    Wait,
    Reuse,
    Replace(u64, T),
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<T> Session<T> {
        pub(crate) closed spec fn state(self) -> (Option<u64>, Option<T>, Option<u64>) {
            (self.preferred, self.held, self.last_refresh_ns)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(session => ensures
    session.state() == (preferred, None::<T>, None::<u64>),
))]
pub(crate) fn start<T>(preferred: Option<u64>) -> Session<T> {
    Session {
        preferred,
        held: None,
        last_refresh_ns: None,
    }
}

impl<T> Session<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(preferred => ensures
        preferred == self.state().0,
    ))]
    pub(crate) fn preferred(&self) -> Option<u64> {
        self.preferred
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(plan => ensures
        self.state().1 == match plan {
            Some(value) => Some(*value),
            None => None,
        },
    ))]
    pub(crate) fn held(&self) -> Option<&T> {
        match &self.held {
            Some(plan) => Some(plan),
            None => None,
        }
    }

    /// Readiness uses elapsed time on the caller's monotonic nanosecond clock.
    #[cfg_attr(verus_keep_ghost, verus_spec(ready => ensures
        ready == match self.state().2 {
            Some(last) => now as int >= last as int + 120_000_000_000,
            None => true,
        },
    ))]
    pub(crate) fn due(&self, now: u64) -> bool {
        match self.last_refresh_ns {
            Some(last) => now >= last && now - last >= REFRESH_INTERVAL_NS,
            None => true,
        }
    }

    /// Apply a completed refresh. The caller validates replacement plans and
    /// supplies the completion time from the same clock used by `due`.
    #[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
        !accepted ==> self.state() == old(self).state(),
        accepted ==> self.state().2 == Some(now),
        match update {
            Update::Wait => accepted
                && self.state().0 == old(self).state().0 && self.state().1 == None::<T>,
            Update::Reuse => accepted == (old(self).state().1 is Some)
                && self.state().0 == old(self).state().0
                && self.state().1 == old(self).state().1,
            Update::Replace(run, plan) => accepted == (run > 0)
                && (accepted ==> self.state().0 == Some(run) && self.state().1 == Some(plan)),
        },
    ))]
    pub(crate) fn apply(&mut self, now: u64, update: Update<T>) -> bool {
        match update {
            Update::Wait => self.held = None,
            Update::Reuse => {
                if matches!(self.held, None) {
                    return false;
                }
            }
            Update::Replace(run, plan) => {
                if run == 0 {
                    return false;
                }
                self.held = Some(plan);
                self.preferred = Some(run);
            }
        }
        self.last_refresh_ns = Some(now);
        true
    }

    /// Discard a stale plan while its replacement is still unaccepted.
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures
        self.state() == (old(self).state().0, None::<T>, None::<u64>),
    ))]
    pub(crate) fn invalidate(&mut self) {
        self.held = None;
        self.last_refresh_ns = None;
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::{start, Update, REFRESH_INTERVAL_NS};

    #[test]
    fn first_completion_at_zero_starts_the_refresh_period() {
        let mut session = start(None);
        assert_eq!(session.preferred(), None);
        assert_eq!(session.held(), None);
        assert!(session.due(0));

        assert!(session.apply(0, Update::Replace(72, "first")));
        assert!(!session.due(0));
        assert!(!session.due(119_999_999_999));
        assert!(session.due(120_000_000_000));
        assert!(session.due(120_000_000_001));
    }

    #[test]
    fn reuse_and_wait_restart_the_period_before_following_a_new_parent() {
        let mut session = start(Some(71));
        assert_eq!(session.preferred(), Some(71));
        assert!(session.apply(1, Update::Replace(72, String::from("first"))));
        assert_eq!(session.preferred(), Some(72));

        let reused = 1 + REFRESH_INTERVAL_NS;
        assert!(session.apply(reused, Update::Reuse));
        assert_eq!(session.preferred(), Some(72));
        assert_eq!(session.held().map(String::as_str), Some("first"));
        assert!(!session.due(reused + REFRESH_INTERVAL_NS - 1));

        let paused = reused + REFRESH_INTERVAL_NS;
        assert!(session.due(paused));
        assert!(session.apply(paused, Update::Wait));
        assert_eq!(session.preferred(), Some(72));
        assert_eq!(session.held(), None);
        assert!(!session.apply(paused + 1, Update::Reuse));
        assert!(!session.due(paused + REFRESH_INTERVAL_NS - 1));

        let resumed = paused + REFRESH_INTERVAL_NS;
        assert!(session.due(resumed));
        assert!(session.apply(resumed, Update::Replace(73, String::from("next"))));
        assert_eq!(session.preferred(), Some(73));
        assert_eq!(session.held().map(String::as_str), Some("next"));
        assert!(!session.due(resumed));
    }

    #[test]
    fn rejected_updates_preserve_the_plan_preference_and_deadline() {
        let mut session = start(Some(71));
        assert!(!session.apply(1, Update::Reuse));
        assert!(!session.apply(2, Update::Replace(0, "invalid")));
        assert_eq!(session.preferred(), Some(71));
        assert_eq!(session.held(), None);
        assert!(session.due(2));

        assert!(session.apply(3, Update::Replace(72, "first")));
        assert!(!session.apply(4, Update::Replace(0, "invalid")));
        assert_eq!(session.preferred(), Some(72));
        assert_eq!(session.held(), Some(&"first"));
        assert!(!session.due(3 + REFRESH_INTERVAL_NS - 1));
        assert!(session.due(3 + REFRESH_INTERVAL_NS));
    }

    #[test]
    fn invalidation_allows_immediate_recovery_with_the_same_parent() {
        let mut session = start(None);
        assert!(session.apply(5, Update::Replace(72, "old attempt")));
        assert!(!session.due(6));
        session.invalidate();
        assert_eq!(session.preferred(), Some(72));
        assert_eq!(session.held(), None);
        assert!(!session.apply(6, Update::Reuse));
        assert!(!session.apply(7, Update::Replace(0, "invalid")));
        assert!(session.due(7));
        assert!(session.apply(8, Update::Replace(72, "new attempt")));
        assert_eq!(session.preferred(), Some(72));
        assert_eq!(session.held(), Some(&"new attempt"));
        assert!(!session.due(8));
    }

    #[test]
    fn elapsed_time_does_not_wrap_at_the_clock_limit() {
        let mut session = start(None);
        let last = u64::MAX - REFRESH_INTERVAL_NS;
        assert!(session.apply(last, Update::Replace(u64::MAX, "first")));
        assert_eq!(session.preferred(), Some(u64::MAX));
        assert!(!session.due(last - 1));
        assert!(!session.due(u64::MAX - 1));
        assert!(session.due(u64::MAX));

        assert!(session.apply(u64::MAX, Update::Wait));
        assert!(!session.due(u64::MAX));
        assert!(!session.due(0));
    }
}
