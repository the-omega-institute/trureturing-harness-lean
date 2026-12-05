#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(next =>
    requires mask < 32, round < 5,
    ensures next == if mask & (1u8 << round) == 0 {
        Some(mask | (1u8 << round))
    } else {
        None
    },
            next.is_some() ==> next.unwrap() < 32
))]
pub fn add_round(mask: u8, round: u8) -> Option<u8> {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((mask | (1u8 << round)) < 32) by(bit_vector)
            requires mask < 32, round < 5;
    }
    let bit = 1u8 << round;
    if mask & bit == 0 {
        Some(mask | bit)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == if a <= b { (a, b) } else { (b, a) }
))]
fn ascending(a: u64, b: u64) -> (u64, u64) {
    if a <= b {
        (a, b)
    } else {
        (b, a)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn count(a: bool, b: bool, c: bool, d: bool, e: bool) -> int {
        a as int + b as int + c as int + d as int + e as int
    }
}

/// The middle of five nonnegative IEEE 754 timings, compared by their bit keys.
#[cfg_attr(verus_keep_ghost, verus_spec(m =>
    ensures count(a <= m, b <= m, c <= m, d <= m, e <= m) >= 3,
            count(m <= a, m <= b, m <= c, m <= d, m <= e) >= 3,
            m == a || m == b || m == c || m == d || m == e
))]
pub fn median(a: u64, b: u64, c: u64, d: u64, e: u64) -> u64 {
    let (a, b) = ascending(a, b);
    let (c, d) = ascending(c, d);
    let (a, c) = ascending(a, c);
    let (b, _) = ascending(b, d);
    let (b, c) = ascending(b, c);
    let (_, e) = ascending(a, e);
    let (_, e) = ascending(b, e);
    let (c, _) = ascending(c, e);
    c
}

/// Eligibility for the two direct configurations. These are already ordered
/// by worker count. The caller supplies IEEE comparisons at the 5% boundary.
#[cfg_attr(verus_keep_ghost, verus_spec(selected =>
    ensures (selected == Some(1usize)) <==> (one_ok && one_budget && (!two_ok || one_near_two)),
            (selected == Some(2usize)) <==> (
        two_ok && two_budget && (!one_ok || two_near_one)
        && !(one_ok && one_budget && (!two_ok || one_near_two))),
            selected.is_none() <==> (
        !(one_ok && one_budget && (!two_ok || one_near_two))
        && !(two_ok && two_budget && (!one_ok || two_near_one)))
))]
pub fn select(
    one_ok: bool,
    two_ok: bool,
    one_budget: bool,
    two_budget: bool,
    one_near_two: bool,
    two_near_one: bool,
) -> Option<usize> {
    if one_ok && one_budget && (!two_ok || one_near_two) {
        Some(1)
    } else if two_ok && two_budget && (!one_ok || two_near_one) {
        Some(2)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid =>
    ensures valid == (start <= command && command <= end
                        && command as int - start as int == delta as int)
))]
pub fn counter_delta(start: u64, command: u64, end: u64, delta: u64) -> bool {
    start <= command && command <= end && command - start == delta
}

#[cfg_attr(verus_keep_ghost, verus_spec(clean =>
    ensures clean == (vm_unchanged || (out_unchanged && swap_peak == 0 && counters_zero))
))]
pub fn attributed(
    vm_unchanged: bool,
    out_unchanged: bool,
    swap_peak: u64,
    counters_zero: bool,
) -> bool {
    vm_unchanged || (out_unchanged && swap_peak == 0 && counters_zero)
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn median_on_every_five_tuple_over_a_small_order() {
        for a in 0..5 {
            for b in 0..5 {
                for c in 0..5 {
                    for d in 0..5 {
                        for e in 0..5 {
                            let mut ordered = [a, b, c, d, e];
                            ordered.sort_unstable();
                            assert_eq!(median(a, b, c, d, e), ordered[2]);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn budget_and_near_fastest_both_apply() {
        assert_eq!(select(true, true, true, true, true, true), Some(1));
        assert_eq!(select(true, true, true, true, false, true), Some(2));
        assert_eq!(select(true, true, false, false, true, true), None);
        assert_eq!(select(false, true, true, true, false, false), Some(2));
        assert_eq!(select(true, true, true, false, false, false), None);
    }

    #[test]
    fn repeated_round_and_vm_swap_boundaries() {
        assert_eq!(add_round(15, 4), Some(31));
        assert_eq!(add_round(31, 4), None);
        assert!(counter_delta(10, 11, 12, 1));
        assert!(!counter_delta(10, 9, 12, 1));
        assert!(!counter_delta(10, 11, 12, 2));
        assert!(attributed(true, true, 0, true));
        assert!(attributed(false, true, 0, true));
        assert!(!attributed(false, true, 1, true));
        assert!(!attributed(false, false, 0, true));
        assert!(!attributed(false, true, 0, false));
    }
}
