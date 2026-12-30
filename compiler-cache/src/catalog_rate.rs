//! Rate-limit waits for the GitHub Release catalog. The caller owns the retry budget.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Action {
    Ignore,
    Backoff,
    UseHeaders,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Ignore) == !(status == 429 || (status == 403 && (exhausted || after || message))),
    (action is Backoff) == ((status == 429 || (status == 403 && (exhausted || message)))
        && !after && !(exhausted && reset)),
    (action is UseHeaders) == ((status == 403 || status == 429) && (after || (exhausted && reset))),
))]
fn decide(status: u16, exhausted: bool, after: bool, reset: bool, message: bool) -> Action {
    if status != 429 && !(status == 403 && (exhausted || after || message)) {
        Action::Ignore
    } else if after || (exhausted && reset) {
        Action::UseHeaders
    } else {
        Action::Backoff
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(wait => ensures
    wait == if attempt == 0 { 60u64 } else if attempt == 1 { 120u64 }
        else if attempt == 2 { 240u64 } else { 480u64 }
))]
fn backoff(attempt: u8) -> u64 {
    match attempt {
        0 => 60,
        1 => 120,
        2 => 240,
        _ => 480,
    }
}

// A zero or expired hint still overrides the fallback schedule.
#[cfg_attr(verus_keep_ghost, verus_spec(wait => ensures
    wait >= 1 && wait >= after && wait >= reset,
    wait == 1 || wait == after || wait == reset,
))]
fn explicit_wait(after: u64, reset: u64) -> u64 {
    let longest = if after > reset { after } else { reset };
    match longest {
        0 => 1,
        seconds => seconds,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{backoff, decide, explicit_wait};
    use std::cell::LazyCell;
    use std::collections::BTreeMap;
    use time::{Date, Month, OffsetDateTime};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn seconds(value: &str) -> Option<u64> {
        if !(1..=18).contains(&value.len()) || !value.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        value.parse().ok()
    }

    fn month(name: &str) -> Option<Month> {
        match name.to_ascii_lowercase().as_str() {
            "jan" | "january" => Some(Month::January),
            "feb" | "february" => Some(Month::February),
            "mar" | "march" => Some(Month::March),
            "apr" | "april" => Some(Month::April),
            "may" => Some(Month::May),
            "jun" | "june" => Some(Month::June),
            "jul" | "july" => Some(Month::July),
            "aug" | "august" => Some(Month::August),
            "sep" | "september" => Some(Month::September),
            "oct" | "october" => Some(Month::October),
            "nov" | "november" => Some(Month::November),
            "dec" | "december" => Some(Month::December),
            _ => None,
        }
    }

    // The email date reader treats a missing or unrecognized zone as naive UTC.
    fn zone_seconds(zone: &str) -> Option<i64> {
        let hhmm: i64 = match zone.to_ascii_uppercase().as_str() {
            "ADT" => -300,
            "AST" | "EDT" => -400,
            "EST" | "CDT" => -500,
            "CST" | "MDT" => -600,
            "MST" | "PDT" => -700,
            "PST" => -800,
            _ => zone.parse().unwrap_or(0),
        };
        if !(-2400..2400).contains(&hhmm) {
            return None;
        }
        let offset = hhmm / 100 * 3600 + hhmm % 100 * 60;
        (offset.abs() < 86400).then_some(offset)
    }

    // Normalize IMF-fixdate, RFC 850 and asctime before calendar validation.
    fn timestamp(value: &str) -> Option<i64> {
        let mut fields = value.split_whitespace().take(6).collect::<Vec<_>>();
        let first = *fields.first()?;
        if first.ends_with(',')
            || matches!(
                first.to_ascii_lowercase().as_str(),
                "mon" | "tue" | "wed" | "thu" | "fri" | "sat" | "sun"
            )
        {
            fields.remove(0);
        } else if let Some((_, rest)) = first.split_once(',') {
            fields[0] = rest;
        }
        if fields.len() == 3 {
            let mut date = fields[0].split('-');
            fields = vec![
                date.next()?,
                date.next()?,
                date.next()?,
                fields[1],
                fields[2],
            ];
            if date.next().is_some() {
                return None;
            }
        }
        if fields.len() == 4 {
            let (clock, zone) =
                fields[3].split_at(fields[3].find(['+', '-']).unwrap_or(fields[3].len()));
            fields[3] = clock;
            fields.push(zone);
        }
        let &[mut day, mut mon, mut year, mut clock, mut zone, ..] = fields.as_slice() else {
            return None;
        };
        if month(mon).is_none() {
            std::mem::swap(&mut day, &mut mon);
        }
        if year.contains(':') {
            std::mem::swap(&mut year, &mut clock);
        }
        if !year.as_bytes().first()?.is_ascii_digit() {
            std::mem::swap(&mut year, &mut zone);
        }
        let year = match year.trim_end_matches(',').parse::<i32>().ok()? {
            y @ 0..=68 => y + 2000,
            y @ 69..=99 => y + 1900,
            y @ 100..=9999 => y,
            _ => return None,
        };
        let date =
            Date::from_calendar_date(year, month(mon)?, day.trim_end_matches(',').parse().ok()?)
                .ok()?;
        let clock = clock.trim_end_matches(',');
        let mut parts = clock.split(if clock.contains(':') { ':' } else { '.' });
        let hour = parts.next()?.parse().ok()?;
        let minute = parts.next()?.parse().ok()?;
        let second = parts.next().unwrap_or("0").parse().ok()?;
        if parts.next().is_some() {
            return None;
        }
        let time = date.with_hms(hour, minute, second).ok()?;
        Some(time.assume_utc().unix_timestamp() - zone_seconds(zone)?)
    }

    /// Return the wait in seconds for a rate-limited response with lowercase header names.
    pub(crate) fn retry_delay(
        status: u16,
        headers: &BTreeMap<String, String>,
        message: &str,
        attempt: u8,
    ) -> Result<Option<u64>> {
        delay_at(status, headers, message, attempt, || {
            OffsetDateTime::now_utc().unix_timestamp_nanos() as f64 / 1e9
        })
    }

    pub(super) fn delay_at(
        status: u16,
        headers: &BTreeMap<String, String>,
        message: &str,
        attempt: u8,
        clock: impl FnOnce() -> f64,
    ) -> Result<Option<u64>> {
        let header = |name: &str| headers.get(name).filter(|v| !v.is_empty());
        let after = header("retry-after");
        let reset = header("x-ratelimit-reset");
        let exhausted = header("x-ratelimit-remaining").is_some_and(|v| v == "0");
        match decide(
            status,
            exhausted,
            after.is_some(),
            reset.is_some(),
            status == 403 && message.to_ascii_lowercase().contains("rate limit"),
        ) {
            super::Action::Ignore => return Ok(None),
            super::Action::Backoff => return Ok(Some(backoff(attempt))),
            super::Action::UseHeaders => {}
        }
        let now = LazyCell::new(|| {
            header("date")
                .and_then(|v| timestamp(v))
                .filter(|&t| t != 0)
                .map_or_else(clock, |t| t as f64)
        });
        // Keep decimal Retry-After exact, including 18-digit values. Absolute
        // timestamps use the reference reader's fractional clock and ceiling.
        let after = match after {
            None => 0,
            Some(value) => match seconds(value) {
                Some(delta) => delta,
                None => {
                    let target = timestamp(value).ok_or("invalid GitHub Retry-After header")?;
                    (target as f64 - *now).ceil() as u64
                }
            },
        };
        let reset = match reset.filter(|_| exhausted) {
            None => 0,
            Some(value) => {
                let target = seconds(value).ok_or("invalid GitHub X-RateLimit-Reset header")?;
                (target as f64 - *now + 1.0).ceil() as u64
            }
        };
        Ok(Some(explicit_wait(after, reset)))
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::runtime::{delay_at, retry_delay};
    use std::collections::BTreeMap;

    const DATE: &str = "Sun, 06 Nov 1994 08:49:37 GMT";
    const NOW: u64 = 784_111_777;

    fn headers(entries: &[(&str, &str)]) -> BTreeMap<String, String> {
        entries.iter().map(|&(k, v)| (k.into(), v.into())).collect()
    }

    #[test]
    fn rate_limit_signals_are_status_specific() {
        let after = headers(&[("retry-after", "1")]);
        assert_eq!(retry_delay(429, &after, "", 0).unwrap(), Some(1));
        assert_eq!(retry_delay(403, &after, "", 0).unwrap(), Some(1));
        let denied = headers(&[("x-ratelimit-remaining", "00"), ("retry-after", "")]);
        assert_eq!(retry_delay(403, &denied, "denied", 0).unwrap(), None);
        let bad = headers(&[("retry-after", "invalid")]);
        for status in [200, 401, 404, 500, 503] {
            assert_eq!(retry_delay(status, &bad, "rate limit", 0).unwrap(), None);
        }
    }

    #[test]
    fn only_absent_waits_use_capped_backoff() {
        let empty = BTreeMap::new();
        let exhausted = headers(&[("x-ratelimit-remaining", "0"), ("x-ratelimit-reset", "")]);
        for (attempt, wait) in [(0, 60), (1, 120), (2, 240), (3, 480), (255, 480)] {
            assert_eq!(retry_delay(429, &empty, "", attempt).unwrap(), Some(wait));
            assert_eq!(
                retry_delay(403, &exhausted, "", attempt).unwrap(),
                Some(wait)
            );
            assert_eq!(
                retry_delay(403, &empty, "API RATE LIMIT exceeded", attempt).unwrap(),
                Some(wait)
            );
        }
        for (value, expected) in [
            ("0", 1),
            ("00005", 5),
            ("999999999999999999", 999_999_999_999_999_999),
        ] {
            let h = headers(&[("retry-after", value)]);
            assert_eq!(retry_delay(429, &h, "", 7).unwrap(), Some(expected));
        }
    }

    #[test]
    fn exhausted_reset_adds_a_second_and_competes_with_retry_after() {
        let mut h = headers(&[
            ("date", DATE),
            ("x-ratelimit-remaining", "0"),
            ("x-ratelimit-reset", "784111787"),
            ("retry-after", "3"),
        ]);
        assert_eq!(retry_delay(403, &h, "", 0).unwrap(), Some(11));
        h.insert("retry-after".into(), "15".into());
        assert_eq!(retry_delay(429, &h, "", 0).unwrap(), Some(15));
        h.remove("retry-after");
        h.insert("x-ratelimit-reset".into(), "1".into());
        assert_eq!(retry_delay(403, &h, "", 0).unwrap(), Some(1));
    }

    #[test]
    fn date_forms_and_clock_fallback() {
        for after in [
            "Sun, 06 Nov 1994 08:49:47 GMT",
            "Sunday, 06-Nov-94 08:49:47 GMT",
            "Sun Nov  6 08:49:47 1994",
            "06 Nov 1994 10:49:47 +0200",
            "06 Nov 1994 03:49:47 EST",
        ] {
            for date in [DATE, "invalid", "Thu, 01 Jan 1970 00:00:00 GMT"] {
                let h = headers(&[("retry-after", after), ("date", date)]);
                assert_eq!(
                    delay_at(429, &h, "", 1, || NOW as f64 + 0.75).unwrap(),
                    Some(10)
                );
            }
        }
    }

    #[test]
    fn malformed_waits_preserve_error_order_and_ignore_unexhausted_reset() {
        let mut h = headers(&[
            ("x-ratelimit-remaining", "0"),
            ("x-ratelimit-reset", "bogus"),
        ]);
        for value in [
            "-1",
            "+1",
            "1.0",
            " 1",
            "1000000000000000000",
            "31 Feb 2024 12:00 GMT",
        ] {
            h.insert("retry-after".into(), value.into());
            assert_eq!(
                retry_delay(403, &h, "", 0).unwrap_err().to_string(),
                "invalid GitHub Retry-After header"
            );
        }
        h.insert("retry-after".into(), "1".into());
        assert_eq!(
            retry_delay(429, &h, "", 0).unwrap_err().to_string(),
            "invalid GitHub X-RateLimit-Reset header"
        );
        h.remove("x-ratelimit-remaining");
        assert_eq!(retry_delay(429, &h, "", 0).unwrap(), Some(1));
    }
}
