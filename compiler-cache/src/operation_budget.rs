#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn timeout_prefix(bytes: Seq<u8>, count: nat) -> Option<int>
        decreases count,
    {
        if count == 0 {
            Some(0)
        } else {
            let digit = bytes[count as int - 1] as int - 48;
            match timeout_prefix(bytes, (count - 1) as nat) {
                Some(previous) if 0 <= digit <= 9 && previous * 10 + digit <= 21600 =>
                    Some(previous * 10 + digit),
                _ => None,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result is Some ==> 1 <= result->Some_0 <= 21600,
    match raw {
        None => result == Some(1800u32),
        Some(bytes) => match timeout_prefix(bytes@, bytes.len() as nat) {
            Some(seconds) if seconds > 0 =>
                result is Some && result->Some_0 as int == seconds,
            _ => result is None,
        },
    },
))]
pub fn operation_timeout(raw: Option<&[u8]>) -> Option<u32> {
    let Some(bytes) = raw else {
        return Some(1800);
    };
    let mut i = 0;
    let mut parsed = Some(0u32);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(),
            parsed is Some ==> parsed->Some_0 <= 21600,
            (parsed is Some) == (timeout_prefix(bytes@, i as nat) is Some),
            parsed is Some ==> parsed->Some_0 as int == timeout_prefix(bytes@, i as nat)->Some_0,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        let digit = bytes[i];
        parsed = match parsed {
            Some(previous) if 48 <= digit && digit <= 57 => {
                let seconds = previous * 10 + (digit - 48) as u32;
                if seconds <= 21600 {
                    Some(seconds)
                } else {
                    None
                }
            }
            _ => None,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(timeout_prefix, 2);
            assert((i + 1) - 1 == i);
        }
        i += 1;
    }
    match parsed {
        Some(0) => None,
        _ => parsed,
    }
}
