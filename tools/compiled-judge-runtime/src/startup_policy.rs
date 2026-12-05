#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum Consumer {
    SameCheckout,
    MissingPin,
    MatchingPin,
    DifferentPin,
    Unavailable,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Consumer::MissingPin) <==> (!success && status == 404),
    (result == Consumer::MatchingPin) <==> (success && status == 200 && matching == Some(true)),
    (result == Consumer::DifferentPin) <==> (success && status == 200 && matching == Some(false)),
    (result == Consumer::Unavailable) <==> (
        !(!success && status == 404) && !(success && status == 200 && matching != None::<bool>)
    ),
))]
pub fn consumer_response(success: bool, status: u16, matching: Option<bool>) -> Consumer {
    match (success, status, matching) {
        (false, 404, _) => Consumer::MissingPin,
        (true, 200, Some(true)) => Consumer::MatchingPin,
        (true, 200, Some(false)) => Consumer::DifferentPin,
        _ => Consumer::Unavailable,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(true)) <==> (has_pin && (consumer == Consumer::SameCheckout || consumer == Consumer::MatchingPin)),
    (result == None::<bool>) <==> (has_pin && consumer == Consumer::Unavailable),
    (result == Some(false)) <==> (!has_pin || consumer == Consumer::MissingPin || consumer == Consumer::DifferentPin),
))]
pub fn sparse_support(has_pin: bool, consumer: Consumer) -> Option<bool> {
    if !has_pin {
        return Some(false);
    }
    match consumer {
        Consumer::SameCheckout | Consumer::MatchingPin => Some(true),
        Consumer::MissingPin | Consumer::DifferentPin => Some(false),
        Consumer::Unavailable => None,
    }
}

pub enum Preparation {
    Full,
    Publication,
    Refuse,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Preparation::Full) <==> (!has_pin && !has_plan),
    (result == Preparation::Publication) <==> has_pin,
    (result == Preparation::Refuse) <==> (!has_pin && has_plan),
))]
pub fn preparation(has_pin: bool, has_plan: bool) -> Preparation {
    if has_pin {
        Preparation::Publication
    } else if has_plan {
        Preparation::Refuse
    } else {
        Preparation::Full
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == {
    sha@.len() == 40 && forall|i: int| 0 <= i < sha@.len() ==>
        ('0' as u8 <= #[trigger] sha@[i] && sha@[i] <= '9' as u8) ||
        ('a' as u8 <= sha@[i] && sha@[i] <= 'f' as u8)
}))]
pub fn commit_id(sha: &[u8]) -> bool {
    if sha.len() != 40 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= sha@.len(),
            forall|j: int| 0 <= j < i ==> ('0' as u8 <= #[trigger] sha@[j] && sha@[j] <= '9' as u8)
                || ('a' as u8 <= sha@[j] && sha@[j] <= 'f' as u8),
        decreases sha@.len() - i,
    ))]
    while i < sha.len() {
        let byte = sha[i];
        if !(('0' as u8) <= byte && byte <= ('9' as u8)
            || ('a' as u8) <= byte && byte <= ('f' as u8))
        {
            return false;
        }
        i += 1;
    }
    true
}
