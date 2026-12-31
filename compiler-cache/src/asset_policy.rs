//! Shared decisions for bounded Release reads. The caller owns the
//! deadline, HTTP transport and destination (index buffer or shard file).
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) enum Action {
    Body,
    Redirect,
    Api,
    Refresh,
    Retry,
    Reject,
}

// Rate-limit handling precedes this decision. A signed request never carries
// the API credential, and a second redirect from the CDN is not followed.
#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Body) == (200 <= status < 300),
    (action is Redirect) == (!signed && status == 302),
    (action is Api) == (public && !signed && (status == 401 || status == 403 || status == 404)),
    (action is Refresh) == (signed && !refreshed &&
        (status == 401 || status == 403 || status == 404 || status == 618)),
    (action is Retry) == (status == 500 || status == 502 || status == 503 || status == 504),
))]
pub(crate) fn route(status: u16, public: bool, signed: bool, refreshed: bool) -> Action {
    let denied = status == 401 || status == 403 || status == 404;
    if 200 <= status && status < 300 {
        Action::Body
    } else if !signed && status == 302 {
        Action::Redirect
    } else if public && !signed && denied {
        Action::Api
    } else if signed && !refreshed && (denied || status == 618) {
        Action::Refresh
    } else if status == 500 || status == 502 || status == 503 || status == 504 {
        Action::Retry
    } else {
        Action::Reject
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (range_matches && ((status == 200 && !resumed) || (status == 206 && resumed))),
))]
pub(crate) fn valid_range(resumed: bool, status: u16, range_matches: bool) -> bool {
    range_matches && status == if resumed { 206 } else { 200 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(allow => ensures
    allow == (api && trusted_api && valid_token),
))]
pub(crate) fn authorize(api: bool, trusted_api: bool, valid_token: bool) -> bool {
    api && trusted_api && valid_token
}

#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    delay == if attempt == 0 { 1u8 } else if attempt == 1 { 2u8 }
        else if attempt == 2 { 4u8 } else if attempt == 3 { 8u8 } else { 0u8 },
))]
pub(crate) fn retry_seconds(attempt: u8) -> u8 {
    match attempt {
        0 => 1,
        1 => 2,
        2 => 4,
        3 => 8,
        _ => 0,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn segment(s: &str) -> bool {
    !matches!(s, "" | "." | "..")
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn signed_address(url: &str) -> bool {
    let Some((scheme, rest)) = url.split_once("://") else {
        return false;
    };
    let authority = rest.split(['/', '?', '#']).next().unwrap_or_default();
    let host = authority.strip_suffix(":443").unwrap_or(authority);
    scheme.eq_ignore_ascii_case("https")
        && url.bytes().all(|b| b.is_ascii_graphic() && b != b'\\')
        && host
            .to_ascii_lowercase()
            .ends_with(".githubusercontent.com")
        && host.split('.').all(|label| {
            !label.is_empty()
                && !label.starts_with('-')
                && !label.ends_with('-')
                && label
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'-')
        })
}
