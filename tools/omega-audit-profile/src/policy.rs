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

// Positive finite binary64 encodings have the same unsigned ordering as their values.
// 0x40bc200000000000 is 7,200 seconds.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (0 < bits && bits <= 0x40bc200000000000u64),
))]
pub fn admitted_allowance(bits: u64) -> bool {
    bits > 0 && bits <= 0x40bc200000000000u64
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

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (size >= 60),))]
pub fn large_group(size: usize) -> bool {
    size >= 60
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (compile && !basis_only && empty_basis && hosted),
))]
pub fn compiles_with_hosted(
    compile: bool,
    basis_only: bool,
    empty_basis: bool,
    hosted: bool,
) -> bool {
    compile && !basis_only && empty_basis && hosted
}

// The wave observations precede every move, so peer order cannot change eligibility.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result != stage <==> stage == 1 && !deferred && all_independent
        && !occupied && waiting && !compiles_with_hosted,
    result != stage ==> result == 0,
))]
pub fn peer_stage(
    stage: u8,
    deferred: bool,
    all_independent: bool,
    occupied: bool,
    waiting: bool,
    compiles_with_hosted: bool,
) -> u8 {
    if stage == 1 && !deferred && all_independent && !occupied && waiting && !compiles_with_hosted {
        0
    } else {
        stage
    }
}

// A wide hosted comparison can share its time with compilation or several
// strict comparisons. Keep that work eligible for returned time.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (clients >= 60 && (compile || strict_groups >= 2)),
))]
pub fn mixed_work(clients: usize, compile: bool, strict_groups: usize) -> bool {
    large_group(clients) && (compile || strict_groups > 1)
}

// Direct strict comparisons without a foundation run after the other
// comparisons. Only a compile worker in the opening group can move.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    stage != 0 || !independent || deferred || !compile ==> result == stage,
    stage == 0 && independent && !deferred && compile ==> (
        (result == 2) == (plain >= 32)
        && (result == 1) == (plain < 32 && foundation >= 32)
        && (result == 0) == (plain < 32 && foundation < 32)
    ),
    stage <= 2 ==> stage <= result <= 2,
))]
pub fn compile_stage(
    stage: u8,
    independent: bool,
    deferred: bool,
    compile: bool,
    plain: usize,
    foundation: usize,
) -> u8 {
    if stage != 0 || !independent || deferred || !compile {
        stage
    } else if plain >= 32 {
        2
    } else if foundation >= 32 {
        1
    } else {
        0
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    !independent ==> result == stage,
    independent && strict_only ==> result == 2,
    !strict_only && (mixed || !wave_has_strict || stage != 2) ==> result == stage,
    independent && !strict_only && stage == 2 && wave_has_strict && !mixed ==> result == 1,
    stage <= 2 ==> result <= 2,
))]
pub fn return_order(
    stage: u8,
    strict_only: bool,
    wave_has_strict: bool,
    independent: bool,
    mixed: bool,
) -> u8 {
    if !independent {
        stage
    } else if strict_only {
        2
    } else if stage == 2 && wave_has_strict && !mixed {
        1
    } else {
        stage
    }
}
