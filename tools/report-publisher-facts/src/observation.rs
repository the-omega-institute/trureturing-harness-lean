//! Retry decisions for Report observations. The host retains the operation and its arguments.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

enum Observation<'a> {
    Read {
        http_429: bool,
        api_limit: bool,
        secondary_limit: bool,
        transient_http: bool,
        interrupted: bool,
    },
    Reconcile {
        stderr: &'a [u8],
        rate_limit: bool,
    },
}

enum Retry {
    Propagate,
    Quota,
    Transient(u64),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn ends_with(text: Seq<u8>, suffix: Seq<u8>) -> bool {
        text.len() >= suffix.len()
            && text.subrange(text.len() - suffix.len(), text.len() as int) == suffix
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> ends_with(text@, suffix@),
))]
fn has_suffix(text: &[u8], suffix: &[u8]) -> bool {
    let end = text.len();
    end >= suffix.len()
        && crate::inspector_rows::equal_bytes(&text[end - suffix.len()..end], suffix)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match observation {
        Observation::Read { http_429, api_limit, secondary_limit, transient_http, interrupted } =>
            if http_429 || api_limit || secondary_limit {
                result == Retry::Quota
            } else if (transient_http || interrupted) && attempt < 5 {
                result matches Retry::Transient(seconds) && seconds == (
                    if attempt == 0 { 5int } else if attempt == 1 { 10int }
                    else if attempt == 2 { 20int } else if attempt == 3 { 40int }
                    else { 80int }
                )
            } else {
                result == Retry::Propagate
            },
        Observation::Reconcile { stderr, rate_limit } =>
            if ends_with(stderr@, "(http 429)".spec_bytes())
                || (rate_limit && ends_with(stderr@, "(http 403)".spec_bytes())) {
                result == Retry::Quota
            } else {
                result == Retry::Propagate
            },
    },
))]
fn decide(observation: Observation<'_>, attempt: u64) -> Retry {
    match observation {
        Observation::Read {
            http_429,
            api_limit,
            secondary_limit,
            transient_http,
            interrupted,
        } => {
            if http_429 || api_limit || secondary_limit {
                return Retry::Quota;
            }
            if !transient_http && !interrupted {
                return Retry::Propagate;
            }
            match attempt {
                0 => Retry::Transient(5),
                1 => Retry::Transient(10),
                2 => Retry::Transient(20),
                3 => Retry::Transient(40),
                4 => Retry::Transient(80),
                _ => Retry::Propagate,
            }
        }
        Observation::Reconcile { stderr, rate_limit } => {
            if has_suffix(stderr, "(http 429)".as_bytes())
                || (rate_limit && has_suffix(stderr, "(http 403)".as_bytes()))
            {
                Retry::Quota
            } else {
                Retry::Propagate
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0 == (if remaining == Some(0i64) && reset.is_some() {
        let wait = (reset.unwrap() as int) - (now as int) + 1;
        if wait < 1 { 1int } else { wait }
    } else { delay as int }),
    result.1 == (if 2 * delay > 900 { 900int } else { 2 * delay }),
))]
fn quota(delay: u64, remaining: Option<i64>, reset: Option<i64>, now: u64) -> (u64, u64) {
    let wait = match (remaining, reset) {
        (Some(0), Some(at)) => {
            if at > 0 && at as u64 > now {
                at as u64 - now + 1
            } else {
                1
            }
        }
        _ => delay,
    };
    let next = if delay >= 450 { 900 } else { delay * 2 };
    (wait, next)
}

#[cfg(not(verus_keep_ghost))]
fn transient_http(text: &str) -> Option<&'static str> {
    text.match_indices("http ").find_map(|(start, prefix)| {
        let status = &text[start + prefix.len()..];
        let signal = match status.get(..3)? {
            "408" => "HTTP 408",
            "500" => "HTTP 500",
            "502" => "HTTP 502",
            "503" => "HTTP 503",
            "504" => "HTTP 504",
            "618" => "HTTP 618",
            _ => return None,
        };
        (!text[..start].chars().next_back().is_some_and(word)
            && !status[3..].chars().next().is_some_and(word))
        .then_some(signal)
    })
}

// Forward only an observed retry signal. Git diagnostics may contain URLs.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn read_signal(stderr: &[u8]) -> Option<&'static str> {
    // git-remote-https also uses libcurl's numeric status diagnostic.
    let text = String::from_utf8_lossy(stderr)
        .to_lowercase()
        .replace("the requested url returned error: ", "http ");
    if text.match_indices("http 429").any(|(i, value)| {
        !text[..i].chars().next_back().is_some_and(word)
            && !text[i + value.len()..].chars().next().is_some_and(word)
    }) {
        return Some("HTTP 429");
    }
    ["API rate limit exceeded", "secondary rate limit"]
        .into_iter()
        .find(|s| text.contains(&s.to_lowercase()))
        .or_else(|| transient_http(&text))
        .or_else(|| {
            [
                "github connection interrupted",
                "recv failure: connection reset by peer",
                "remote end hung up unexpectedly",
                "empty reply from server",
            ]
            .iter()
            .any(|s| text.contains(s))
            .then_some("GitHub connection interrupted")
        })
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn response(request: &serde_json::Value) -> Option<serde_json::Value> {
    use serde_json::{json, Value};

    match request.as_array()?.as_slice() {
        [op, error, stderr, attempt] => {
            let error = error.as_str()?;
            let stderr = stderr.as_str()?;
            let attempt = attempt.as_u64().filter(|&n| n <= 5)?;
            let decision = match op.as_str()? {
                "read" => {
                    let text = format!("{error} {stderr}").to_lowercase();
                    decide(
                        Observation::Read {
                            http_429: text.contains("http 429"),
                            api_limit: text.contains("api rate limit exceeded"),
                            secondary_limit: text.contains("secondary rate limit"),
                            transient_http: transient_http(&text).is_some(),
                            interrupted: text.contains("github connection interrupted"),
                        },
                        attempt,
                    )
                }
                "reconcile" => {
                    // Python strip also removes the four ASCII information separators.
                    let strip = |c: char| c.is_whitespace() || matches!(c, '\u{1c}'..='\u{1f}');
                    let text = stderr.trim_matches(strip).to_lowercase();
                    decide(
                        Observation::Reconcile {
                            stderr: text.as_bytes(),
                            rate_limit: text.contains("rate limit"),
                        },
                        attempt,
                    )
                }
                _ => return None,
            };
            Some(match decision {
                Retry::Propagate => json!("propagate"),
                Retry::Quota => json!("quota"),
                Retry::Transient(seconds) => json!(["transient", seconds]),
            })
        }
        [op, delay, remaining, reset, now] if op.as_str()? == "quota" => {
            let delay = delay.as_u64()?;
            if !matches!(delay, 60 | 120 | 240 | 480 | 900) {
                return None;
            }
            let signed = |n: &Value| {
                if n.is_null() {
                    Some(None)
                } else {
                    n.as_i64().map(Some)
                }
            };
            let pair = quota(delay, signed(remaining)?, signed(reset)?, now.as_u64()?);
            Some(json!(pair))
        }
        _ => None,
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn run() -> Result<(), Box<dyn std::error::Error>> {
    use std::io;

    const INVALID: &str = "invalid Report observation retry request";
    let request = serde_json::from_reader(io::stdin().lock()).map_err(|_| INVALID)?;
    let reply = response(&request).ok_or(INVALID)?;
    serde_json::to_writer(io::stdout().lock(), &reply)?;
    Ok(())
}

// The host treats Unicode letters and numbers plus underscore as word characters.
// Combining marks do not extend an HTTP status code.
#[cfg(not(verus_keep_ghost))]
fn word(c: char) -> bool {
    use unicode_general_category::{get_general_category, GeneralCategory::*};

    c == '_'
        || matches!(
            get_general_category(c),
            UppercaseLetter
                | LowercaseLetter
                | TitlecaseLetter
                | ModifierLetter
                | OtherLetter
                | LetterNumber
                | DecimalNumber
                | OtherNumber
        )
}
