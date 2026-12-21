#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Source {
    Runtime,
    Reader,
    Inspector,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r == Source::Reader) <==> reader,
    (r == Source::Inspector) <==> (!reader && inspector),
    (r == Source::Runtime) <==> (!reader && !inspector),
))]
pub fn source(reader: bool, inspector: bool) -> Source {
    if reader {
        Source::Reader
    } else if inspector {
        Source::Inspector
    } else {
        Source::Runtime
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r <==> (regular && (mode & 0o111u32) != 0),
))]
pub fn executable(regular: bool, mode: u32) -> bool {
    regular && mode & 0o111 != 0
}
