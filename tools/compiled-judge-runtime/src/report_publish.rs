//! The original ordinary Report argument vector, shared by the two executables.
use crate::byte_match::same_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (args.len() == 11 && args@[0]@ == "work".spec_bytes()
        && args@[1]@ == "--plan".spec_bytes() && args@[3]@ == "--compiler-plan".spec_bytes()
        && args@[5]@ == "--lane".spec_bytes() && args@[7]@ == "--parent-run".spec_bytes()
        && args@[9]@ == "--parent-attempt".spec_bytes()),
))]
pub(crate) fn work(args: &[&[u8]]) -> bool {
    args.len() == 11
        && same_bytes(args[0], "work".as_bytes())
        && same_bytes(args[1], "--plan".as_bytes())
        && same_bytes(args[3], "--compiler-plan".as_bytes())
        && same_bytes(args[5], "--lane".as_bytes())
        && same_bytes(args[7], "--parent-run".as_bytes())
        && same_bytes(args[9], "--parent-attempt".as_bytes())
}
