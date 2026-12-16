#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Each count comes from a separate import basis in the batch.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (hosted as int * 32 + paired as int * 60 >= 3840),
))]
pub fn mixed_large(hosted: usize, paired: usize) -> bool {
    hosted >= 120 || paired >= 64 || hosted * 32 + paired * 60 >= 3840
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == 2) == (hosted >= 120 || paired >= 64 || mixed),
    (result == 0) == (hosted < 60 && paired < 32 && !mixed),
    result <= 2,
))]
pub fn audit_stage(hosted: usize, paired: usize, mixed: bool) -> u8 {
    if hosted >= 120 || paired >= 64 || mixed {
        2
    } else if hosted >= 60 || paired >= 32 {
        1
    } else {
        0
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == 9_000))]
pub fn max_allowance_seconds() -> u32 {
    9_000
}

// Positive finite binary64 encodings have the same unsigned ordering as their values.
// 0x40c1940000000000 is the binary64 encoding of 9,000.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (0 < bits && bits <= 0x40c1940000000000),
))]
pub fn admitted_allowance(bits: u64) -> bool {
    bits > 0 && bits <= 0x40c1940000000000
}

// Each accepted share is taken from the unassigned part of the same plan allowance.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() == (0 < seconds <= remaining && stage <= 2
        && (stage == 0 || audit_wave) && (!deferred || (!has_deferred && stage == 0))),
    match result { Some(left) => left as int + seconds as int == remaining && left < remaining,
                   None => true },
))]
pub fn accept_share(
    remaining: u32,
    seconds: u32,
    stage: u8,
    deferred: bool,
    has_deferred: bool,
    audit_wave: bool,
) -> Option<u32> {
    if seconds == 0
        || seconds > remaining
        || stage > 2
        || (stage != 0 && !audit_wave)
        || (deferred && (has_deferred || stage != 0))
    {
        None
    } else {
        Some(remaining - seconds)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (matching_plan && matching_artifact && 1 <= plan_attempt <= current_attempt),
))]
pub fn admit_charge_origin(
    matching_plan: bool,
    matching_artifact: bool,
    plan_attempt: u64,
    current_attempt: u64,
) -> bool {
    matching_plan && matching_artifact && plan_attempt > 0 && plan_attempt <= current_attempt
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (0 < limit <= 9_000 && remaining <= limit),
))]
pub fn admit_usage_balance(remaining: u32, limit: u32) -> bool {
    limit > 0 && limit <= max_allowance_seconds() && remaining <= limit
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() == (0 < limit <= 9_000 && unused <= limit && limit as int - unused <= balance),
    match result {
        Some(after) => after <= balance && after as int + limit == balance as int + unused,
        None => true,
    },
))]
pub fn deduct_usage(balance: u32, limit: u32, unused: u32) -> Option<u32> {
    if !admit_usage_balance(unused, limit) {
        return None;
    }
    balance.checked_sub(limit - unused)
}
