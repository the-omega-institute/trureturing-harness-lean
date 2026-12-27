//! Route a production fetch from the request and observations of its checkout.
#![allow(unexpected_cfgs)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Reader {
    Local,
    Addressed,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Route {
    Unregistered,
    NotRoot,
    SkipCi,
    RefuseLinked,
    SkipSeeded,
    Read(Reader),
}

pub struct Profile {
    pub registered: bool,
    pub archive: bool,
}

pub struct Checkout {
    pub at_root: bool,
    pub ci: bool,
    pub linked: bool,
    pub seeded: bool,
    pub producer: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn immutable(tag: Seq<u8>) -> bool {
        let prefix = "lean-modules-".spec_bytes();
        tag.len() == prefix.len() + 40
        && (forall|i: int| 0 <= i < prefix.len() ==> (#[trigger] tag[i]) == prefix[i])
        && (forall|i: int| prefix.len() <= i < tag.len() ==>
            (48 <= #[trigger] tag[i] <= 57 || 97 <= tag[i] <= 102))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid == (immutable(tag@)
    && match head {
        None => true,
        Some(sha) => sha.len() == 40 && forall|i: int| "lean-modules-".spec_bytes().len() <= i < tag.len() ==>
            (#[trigger] tag@[i]) == sha@[i - "lean-modules-".spec_bytes().len()],
    }
)))]
pub fn addressed_tag(tag: &[u8], head: Option<&[u8]>) -> bool {
    let prefix = "lean-modules-".as_bytes();
    if tag.len() < 40 || tag.len() - 40 != prefix.len() {
        return false;
    }
    if let Some(sha) = head {
        if sha.len() != 40 {
            return false;
        }
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= prefix.len(), prefix.len() + 40 == tag.len(),
            prefix@ == "lean-modules-".spec_bytes(),
            head is Some ==> head->Some_0.len() == 40,
            forall|j: int| 0 <= j < i ==> (#[trigger] tag@[j]) == prefix@[j],
        decreases prefix.len() - i,
    ))]
    while i < prefix.len() {
        if tag[i] != prefix[i] {
            return false;
        }
        i += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant prefix.len() <= i <= tag.len(), prefix.len() + 40 == tag.len(),
            prefix@ == "lean-modules-".spec_bytes(),
            head is Some ==> head->Some_0.len() == 40,
            forall|j: int| 0 <= j < prefix.len() ==> (#[trigger] tag@[j]) == prefix@[j],
            head is Some ==> forall|j: int| prefix.len() <= j < i ==>
                (#[trigger] tag@[j]) == head->Some_0@[j - prefix.len()],
            forall|j: int| prefix.len() <= j < i ==>
                (48 <= #[trigger] tag@[j] <= 57 || 97 <= tag@[j] <= 102),
        decreases tag.len() - i,
    ))]
    while i < tag.len() {
        let b = tag[i];
        if let Some(sha) = head {
            if b != sha[i - prefix.len()] {
                return false;
            }
        }
        if !((48 <= b && b <= 57) || (97 <= b && b <= 102)) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Some) == (production && indexed && !source_override && canonical
        && (tag.len() == 0 || immutable(tag@))),
    (result == Some(Reader::Addressed)) == (production && indexed && !source_override
        && canonical && immutable(tag@) && count == 1 && !reentry),
))]
pub fn select(
    production: bool,
    indexed: bool,
    source_override: bool,
    canonical: bool,
    tag: &[u8],
    count: usize,
    reentry: bool,
) -> Option<Reader> {
    if !production || !indexed || source_override || !canonical {
        return None;
    }
    if tag.len() == 0 {
        Some(Reader::Local)
    } else if !addressed_tag(tag, None) {
        None
    } else if count == 1 && !reentry {
        Some(Reader::Addressed)
    } else {
        Some(Reader::Local)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn with_profile<E, P: FnOnce() -> Result<Profile, E>>(
        read: P, result: Result<Route, E>, valid: bool,
    ) -> bool {
        exists|p| #[trigger] read.ensures((), p) && match p {
            Err(e) => result == Err::<Route, E>(e),
            Ok(f) => if f.registered && !f.archive { valid }
                     else { result == Ok::<_, E>(Route::Unregistered) },
        }
    }

    pub open spec fn with_checkout<E, G: FnOnce() -> Result<Checkout, E>, P: FnOnce() -> Result<Profile, E>>(
        reader: Reader, git: G, profile: P, result: Result<Route, E>,
    ) -> bool {
        exists|c| #[trigger] git.ensures((), c) && match c {
            Err(e) => result == Err::<Route, E>(e),
            Ok(f) => if !f.at_root { result == Ok::<_, E>(Route::NotRoot) }
                else if f.ci { result == Ok::<_, E>(Route::SkipCi) }
                else if f.linked { result == Ok::<_, E>(Route::RefuseLinked) }
                else if f.seeded { result == Ok::<_, E>(Route::SkipSeeded) }
                else if reader is Local { result == Ok::<_, E>(Route::Read(Reader::Local)) }
                else if f.producer { result == Ok::<_, E>(Route::Read(Reader::Addressed)) }
                else { with_profile(profile, result, result == Ok::<_, E>(Route::Read(Reader::Local))) },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires git.requires(()), profile.requires(()),
    ensures match reader {
        Reader::Local => with_profile(profile, result, with_checkout(reader, git, profile, result)),
        Reader::Addressed => with_checkout(reader, git, profile, result),
    },
))]
pub fn route<E, G: FnOnce() -> Result<Checkout, E>, P: FnOnce() -> Result<Profile, E>>(
    reader: Reader,
    git: G,
    profile: P,
) -> Result<Route, E> {
    // Local reads require a current registration, including on adapter reentry.
    // An addressed producer may instead be a historical checkout.
    let pending = match reader {
        Reader::Local => {
            let p = profile()?;
            if !p.registered || p.archive {
                return Ok(Route::Unregistered);
            }
            None
        }
        Reader::Addressed => Some(profile),
    };
    let checkout = git()?;
    if !checkout.at_root {
        return Ok(Route::NotRoot);
    }
    if checkout.ci {
        return Ok(Route::SkipCi);
    }
    if checkout.linked {
        return Ok(Route::RefuseLinked);
    }
    if checkout.seeded {
        return Ok(Route::SkipSeeded);
    }
    if let Some(read) = pending {
        if checkout.producer {
            return Ok(Route::Read(Reader::Addressed));
        }
        let p = read()?;
        if !p.registered || p.archive {
            return Ok(Route::Unregistered);
        }
    }
    Ok(Route::Read(Reader::Local))
}
