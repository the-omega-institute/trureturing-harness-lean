#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(PartialEq, Eq))]
pub enum Row {
    Omit,
    Evidence,
    Theorem,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (matches!(result, Row::Omit) <==> !authored || generated) &&
    (matches!(result, Row::Theorem) <==> authored && !generated && theorem) &&
    (matches!(result, Row::Evidence) <==> authored && !generated && !theorem)))]
pub fn row(authored: bool, generated: bool, theorem: bool) -> Row {
    if !authored || generated {
        Row::Omit
    } else if theorem {
        Row::Theorem
    } else {
        Row::Evidence
    }
}
