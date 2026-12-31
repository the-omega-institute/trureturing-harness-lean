//! Admission and retry rules for Report cache receipts.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// The caller clears the previous checkpoint before each request. A publication
// base must come from a completed read, even when partial hits are available.
#[cfg_attr(verus_keep_ghost, verus_spec(accept => ensures
    accept <==> present && (strict ==> succeeded),
))]
pub(super) fn read_checkpoint(strict: bool, succeeded: bool, present: bool) -> bool {
    present && (!strict || succeeded)
}

// Count completed upload rounds. Only unconfirmed rows enter the next round.
#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    delay.is_some() <==> remaining > 0 && 1 <= attempts <= 2,
    delay.is_some() ==> delay.unwrap() == attempts as u64,
))]
pub(super) fn retry_delay(attempts: u8, remaining: usize) -> Option<u64> {
    match (remaining > 0, attempts) {
        (true, 1) => Some(1),
        (true, 2) => Some(2),
        _ => None,
    }
}

// Pending IDs span rounds. Duplicate detection is local to one receipt.
#[cfg_attr(verus_keep_ghost, verus_spec(accept => ensures
    accept <==> pending && !already_seen,
))]
pub(super) fn accept_ack(pending: bool, already_seen: bool) -> bool {
    pending && !already_seen
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn only_non_strict_reads_can_salvage_interrupted_hits() {
        for strict in [false, true] {
            assert!(!read_checkpoint(strict, false, false));
            assert!(!read_checkpoint(strict, true, false));
            assert!(read_checkpoint(strict, true, true));
        }
        assert!(read_checkpoint(false, false, true));
        assert!(!read_checkpoint(true, false, true));
    }

    #[test]
    fn retry_only_between_incomplete_upload_rounds() {
        assert_eq!(retry_delay(0, 1), None);
        assert_eq!(retry_delay(1, usize::MAX), Some(1));
        assert_eq!(retry_delay(2, 1), Some(2));
        assert_eq!(retry_delay(3, 1), None);
        assert_eq!(retry_delay(u8::MAX, 1), None);
        assert_eq!(retry_delay(1, 0), None);
        assert_eq!(retry_delay(2, 0), None);
    }

    #[test]
    fn reject_unrequested_replayed_and_duplicate_ids() {
        assert!(accept_ack(true, false));
        assert!(!accept_ack(true, true));
        assert!(!accept_ack(false, false));
        assert!(!accept_ack(false, true));
    }
}
