//! Shared Release seed diagnostics. Neither Actions nor Report installs a local seed.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (!extra && hour < 24 && minute < 60 && second < 60),
))]
fn valid_time(extra: bool, hour: i128, minute: i128, second: i128) -> bool {
    !extra && hour <= 23 && minute <= 59 && second <= 59
}

#[cfg(not(verus_keep_ghost))]
use super::receipt::Receipt;
#[cfg(not(verus_keep_ghost))]
use super::{env, fs, OsStr, OsStrExt, Path, Result};
#[cfg(not(verus_keep_ghost))]
use std::time::{SystemTime, UNIX_EPOCH};

#[cfg(not(verus_keep_ghost))]
const TIMEOUT: &str = "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS";

pub(super) enum Attempt {
    NotAttempted,
    Skipped(String),
    Disabled,
    InvalidBudget,
}

// Only inspect the configured timeout where an issued caller would
// have considered a seed. An absent value uses the default.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Disabled) <==> (!configured || (seconds is Some && 1 <= seconds->Some_0 <= 21600)),
    (result is InvalidBudget) <==> (configured && !(seconds is Some && 1 <= seconds->Some_0 <= 21600)),
))]
fn decision(configured: bool, seconds: Option<u32>) -> Attempt {
    if !configured || matches!(seconds, Some(1..=21600)) {
        Attempt::Disabled
    } else {
        Attempt::InvalidBudget
    }
}

#[cfg(not(verus_keep_ghost))]
fn budget(raw: Option<&OsStr>) -> Attempt {
    let seconds = raw
        .and_then(OsStr::to_str)
        .filter(|value| value.bytes().all(|b| b.is_ascii_digit()))
        .and_then(|value| value.parse().ok());
    decision(raw.is_some(), seconds)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn disabled() -> Attempt {
    budget(env::var_os(TIMEOUT).as_deref())
}

#[cfg(not(verus_keep_ghost))]
impl Attempt {
    pub(super) fn skipped(reason: impl Into<String>) -> Self {
        Self::Skipped(reason.into())
    }

    pub(super) fn record<'a>(&'a self, receipt: &mut Receipt<'a>) {
        match self {
            Self::NotAttempted => (),
            Self::Skipped(reason) => receipt.archive_skip_reason = Some(reason),
            Self::Disabled => {
                receipt.archive_skip_reason = Some("CI does not consume Release seeds")
            }
            Self::InvalidBudget => {
                receipt.archive_status = "failed";
                receipt.archive_reason = Some("archive fetch did not run: STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600");
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
const TICKS: i128 = 10_000_000;

#[cfg(not(verus_keep_ghost))]
fn number(text: &str, max_len: usize) -> Option<i128> {
    if text.len() > max_len || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    text.parse().ok()
}

// DateTimeOffset bounds the offset to fourteen hours, independently of the
// resulting UTC instant. A missing zone is UTC (AssumeUniversal).
#[cfg(not(verus_keep_ghost))]
fn offset(zone: &str) -> Option<i128> {
    let sign = match zone.as_bytes().first()? {
        b'+' => 1,
        b'-' => -1,
        _ => return None,
    };
    let digits = &zone[1..];
    let (hours, minutes) = match digits.split_once(':') {
        Some(parts) => parts,
        None if digits.len() > 2 => digits.split_at(digits.len() - 2),
        None => (digits, "0"),
    };
    let minutes = number(minutes, 2)?;
    let total = number(hours, 2)? * 60 + minutes;
    (minutes < 60 && total <= 840).then_some(sign * total * 60)
}

#[cfg(not(verus_keep_ghost))]
fn clock(text: &str, iso: bool) -> Option<i128> {
    let (text, zone) = if let Some(index) = text.find(['+', '-']) {
        (text[..index].trim_end(), offset(&text[index..])?)
    } else {
        (text, 0)
    };
    let (text, meridiem) = if !iso && (text.ends_with("AM") || text.ends_with("PM")) {
        (
            text[..text.len() - 2].trim_end(),
            Some(text.ends_with("PM")),
        )
    } else {
        (text, None)
    };
    let part = |s: &str| {
        if iso && s.len() != 2 {
            None
        } else {
            number(s, 2)
        }
    };
    let mut parts = text.split(':');
    let mut hour = part(parts.next()?)?;
    if let Some(pm) = meridiem {
        hour = match (hour, pm) {
            (12, false) => 0,
            (13.., false) => return None,
            (0..=11, true) => hour + 12,
            _ => hour,
        };
    }
    let minute = match parts.next() {
        Some(s) => part(s)?,
        None if meridiem.is_some() => 0,
        None => return None,
    };
    let (second, fraction) = match parts.next() {
        None => (0, 0),
        Some(s) => match s.split_once(['.', ',']) {
            None => (part(s)?, 0),
            Some((s, "")) if !iso => (part(s)?, 0),
            Some((s, f)) => {
                if f.is_empty() || !f.bytes().all(|b| b.is_ascii_digit()) {
                    return None;
                }
                // Round to 100 ns ticks, carrying a full second into the date.
                let n = f.len().min(8);
                let digits = number(&f[..n], 8)? * 10_i128.pow(8 - n as u32);
                (part(s)?, (digits + 5) / 10)
            }
        },
    };
    if !valid_time(parts.next().is_some(), hour, minute, second) {
        return None;
    }
    Some(((hour * 60 + minute) * 60 + second - zone) * TICKS + fraction)
}

#[cfg(not(verus_keep_ghost))]
fn calendar(year: &str, month: &str, day: &str) -> Option<i128> {
    let y = number(year, 4)?;
    let m = number(month, 2)?;
    let d = number(day, 2)?;
    if y == 0 || !(1..=12).contains(&m) || d == 0 {
        return None;
    }
    let leap = y % 4 == 0 && (y % 100 != 0 || y % 400 == 0);
    let months = [
        31,
        if leap { 29 } else { 28 },
        31,
        30,
        31,
        30,
        31,
        31,
        30,
        31,
        30,
        31,
    ];
    let index = m as usize - 1;
    if d > months[index] {
        return None;
    }
    let y = y - 1;
    // Days before the year, then before the month, relative to 1970-01-01.
    Some(
        365 * y + y / 4 - y / 100 + y / 400 + months[..index].iter().sum::<i128>() + d - 1 - 719162,
    )
}

#[cfg(not(verus_keep_ghost))]
fn timestamp(text: &str) -> Option<i128> {
    if !text.is_ascii() {
        return None;
    }
    let upper = text.to_ascii_uppercase();
    let text = upper.trim_end_matches('\0').trim_end();
    // Invariant parsing of a standalone year and month supplies day one.
    if let Some((year, month)) = text.split_once(['-', '/']) {
        if year.len() == 4 && month.len() <= 2 {
            return Some(calendar(year, month, "1")? * 86400 * TICKS);
        }
    }
    let iso = text
        .split_once('T')
        .filter(|(date, _)| date.ends_with(|c: char| c.is_ascii_digit()));
    let (date, time) = if let Some((date, time)) = iso {
        let time = match time.strip_suffix('Z') {
            Some(t) if t.contains(['+', '-']) => return None,
            Some(t) => t.trim_end(),
            None => time,
        };
        (date, clock(time, true)?)
    } else {
        let utc = text.strip_suffix("GMT").or_else(|| text.strip_suffix('Z'));
        if utc.is_some_and(|s| s.ends_with("AM") || s.ends_with("PM")) {
            return None;
        }
        let text = utc.unwrap_or(text).trim_end();
        // A meridiem can terminate a bare hour before an optional offset.
        let start = text
            .find(':')
            .into_iter()
            .chain(text.find("AM").or_else(|| text.find("PM")))
            .min()
            .and_then(|i| text[..i].trim_end().rfind(char::is_whitespace));
        match start {
            Some(i) if utc.is_some() && text[i..].contains(['+', '-']) => return None,
            Some(i) if text[i..].trim_start().starts_with(['+', '-']) => (
                text[..i].trim_end(),
                -offset(text[i..].trim_start())? * TICKS,
            ),
            Some(i) => (text[..i].trim_end(), clock(text[i..].trim_start(), false)?),
            None => (text, 0),
        }
    };
    let days = if date.contains(' ') {
        let (weekday, date) = match date.split_once(',') {
            Some((day, date)) if !day.contains(' ') => (Some(day), date),
            Some(_) => (None, date),
            None => (None, date),
        };
        let mut parts = date.split_ascii_whitespace();
        let a = parts.next()?;
        let b = parts.next()?;
        let (day, month) = if a.starts_with(|c: char| c.is_ascii_alphabetic()) {
            (b.trim_end_matches(','), a)
        } else {
            (a, b)
        };
        let year = parts.next()?;
        if parts.next().is_some() || year.len() != 4 {
            return None;
        }
        let months = [
            "JANUARY",
            "FEBRUARY",
            "MARCH",
            "APRIL",
            "MAY",
            "JUNE",
            "JULY",
            "AUGUST",
            "SEPTEMBER",
            "OCTOBER",
            "NOVEMBER",
            "DECEMBER",
        ];
        let month = months
            .iter()
            .position(|&m| m == month || &m[..3] == month)?
            + 1;
        let days = calendar(year, &month.to_string(), day)?;
        if let Some(day) = weekday {
            let weekdays = [
                "THURSDAY",
                "FRIDAY",
                "SATURDAY",
                "SUNDAY",
                "MONDAY",
                "TUESDAY",
                "WEDNESDAY",
            ];
            let expected = weekdays[days.rem_euclid(7) as usize];
            if expected != day && &expected[..3] != day {
                return None;
            }
        }
        days
    } else {
        let mut parts = date.split(['-', '/']);
        let (a, b, c) = (parts.next()?, parts.next()?, parts.next()?);
        if parts.next().is_some() {
            return None;
        }
        if a.len() == 4 {
            calendar(a, b, c)?
        } else if c.len() == 4 && iso.is_none() {
            calendar(c, a, b)?
        } else if c.len() <= 2 && iso.is_none() {
            let y = number(c, 2)?;
            let year = y + if y < 50 { 2000 } else { 1900 };
            calendar(&year.to_string(), a, b)?
        } else {
            return None;
        }
    };
    let result = days * 86400 * TICKS + time;
    (-62135596800 * TICKS..253402300800 * TICKS)
        .contains(&result)
        .then_some(result)
}

// File.ReadAllText detects byte-order marks. Accepted invariant marker
// characters are ASCII, including in UTF-16 and UTF-32 files.
#[cfg(not(verus_keep_ghost))]
fn marker_time(bytes: &[u8]) -> Option<i128> {
    let (width, big_endian) = match bytes {
        [0xff, 0xfe, 0, 0, ..] => (4, false),
        [0, 0, 0xfe, 0xff, ..] => (4, true),
        [0xff, 0xfe, ..] => (2, false),
        [0xfe, 0xff, ..] => (2, true),
        _ => {
            return timestamp(
                std::str::from_utf8(bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(bytes))
                    .ok()?
                    .trim(),
            )
        }
    };
    let text = bytes[width..]
        .chunks(width)
        .map(|unit| {
            let mut value = [0u8; 4];
            value[..width].copy_from_slice(unit.get(..width)?);
            if big_endian {
                value[..width].reverse();
            }
            char::from_u32(u32::from_le_bytes(value))
        })
        .collect::<Option<String>>()?;
    timestamp(text.trim())
}

#[cfg(not(verus_keep_ghost))]
fn ticks(time: SystemTime) -> i128 {
    let nanos = match time.duration_since(UNIX_EPOCH) {
        Ok(duration) => duration.as_nanos() as i128,
        Err(error) => -(error.duration().as_nanos() as i128),
    };
    nanos.div_euclid(100)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn expired(root: &Path, now: SystemTime) -> Result<bool> {
    let build = root.join(".lake/build");
    let marker = build.join(".release-refreshed-at");
    let stale = |stamp| !(0..=21600 * TICKS).contains(&(ticks(now) - stamp));
    if marker.is_symlink() && !marker.is_dir() {
        return Err("cache refresh timestamp is a symlink".into());
    }
    if marker.is_file() {
        return Ok(marker_time(&fs::read(marker)?).is_none_or(stale));
    }

    let oleans = build.join("lib/lean");
    if !oleans.is_dir() {
        return Ok(true);
    }
    // Keep walking after finding an old file. Inaccessible subtrees still fail.
    let mut pending = vec![oleans];
    let mut oldest = None;
    while let Some(dir) = pending.pop() {
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let kind = entry.file_type()?;
            if kind.is_dir() {
                pending.push(entry.path());
            } else if kind.is_file() && olean(&entry.file_name()) {
                let stamp = entry.metadata()?.modified()?;
                oldest = Some(oldest.map_or(stamp, |t: SystemTime| t.min(stamp)));
            }
        }
    }
    Ok(oldest.is_none_or(|time| stale(ticks(time))))
}

#[cfg(not(verus_keep_ghost))]
fn olean(name: &OsStr) -> bool {
    let bytes = name.as_bytes();
    let suffix = b".olean";
    bytes.ends_with(suffix)
        || (cfg!(target_os = "macos")
            && bytes[bytes.len().saturating_sub(suffix.len())..].eq_ignore_ascii_case(suffix))
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::os::unix::fs::symlink;
    use std::time::Duration;

    #[test]
    fn marker_uses_utc_ticks_and_strict_calendar_bounds() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        let build = root.join(".lake/build");
        fs::create_dir_all(&build)?;
        let marker = build.join(".release-refreshed-at");
        let now = UNIX_EPOCH + Duration::from_secs(21600);
        for text in [
            "1970-01-01T00:00:00.000000+00:00\n",
            "1970-01-01T00:00:00",
            "1970-01-01T14:00:00+14:00",
            "1969-12-31T19:00:00-0500",
            "1969-12-31T23:59:59.99999999Z",
            "1970-01-01T06:00:00.00000004Z",
            "\u{feff}01/01/1970 12:00:00 AM",
            "Thu, 01 Jan 1970 00:00:00 GMT",
            "Thursday, January 1, 1970 12:00 AM",
            "1/1/70 12:00 AM",
        ] {
            fs::write(&marker, text)?;
            assert!(!expired(root, now)?, "{text}");
        }
        for text in [
            "1969-12-31T23:59:59.9999999Z",
            "1970-01-01T06:00:00.00000005Z",
            "1970-01-01T14:01:00+14:01",
            "1970-01-01T01:00:00+00:60",
            "1970-01-01T14:00:00+14:00Z",
            "1970-01-01T00:00:00Z trailing",
            "1970-01-01T00:00:00.Z",
        ] {
            fs::write(&marker, text)?;
            assert!(expired(root, now)?, "{text}");
        }
        for text in [
            "1900-02-29",
            "2026-04-31",
            "0000-01-01",
            "9999-12-31T23:00:00-02:00",
            "2026-01-01T24:00:00Z",
        ] {
            assert_eq!(timestamp(text), None, "{text}");
        }
        let utf16: Vec<_> = "\u{feff}1970-01-01T00:00:00Z"
            .encode_utf16()
            .flat_map(u16::to_le_bytes)
            .collect();
        assert_eq!(marker_time(&utf16), Some(0));
        assert_eq!(timestamp("2000-02-29"), Some(951782400 * TICKS));
        Ok(())
    }

    #[test]
    fn invariant_markers_skip_refresh_until_the_six_hour_boundary() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let build = tmp.path().join(".lake/build");
        fs::create_dir_all(&build)?;
        let marker = build.join(".release-refreshed-at");
        for (text, hour) in [
            ("1970-01", 0),
            ("1970/1", 0),
            ("1970-01-01 12 AM", 0),
            ("1970-01-01 1PM", 13),
            ("1970-01-01 1AM Z", 1),
            ("1970-01-01 02 am +01:00", 1),
            ("1970-01-01 22:00 PM", 22),
            ("1970-01-01 22:00:00.", 22),
            ("1970-01-01 22:00:00,", 22),
        ] {
            fs::write(&marker, text)?;
            let boundary = UNIX_EPOCH + Duration::from_secs((hour + 6) * 3600);
            assert!(!expired(tmp.path(), boundary)?, "{text}");
            assert!(
                expired(tmp.path(), boundary + Duration::from_nanos(100))?,
                "{text}"
            );
        }
        for invalid in [
            "1970-01Z",
            "1970-01-01 13 AM",
            "1970-01-01 1AMZ",
            "1970-01-01 01",
            "1970-01-01T01:00:00.Z",
            "1970-01-01T01:00:00,",
        ] {
            assert_eq!(timestamp(invalid), None, "{invalid}");
        }
        Ok(())
    }

    #[test]
    fn oldest_olean_only_when_marker_absent_and_no_descendant_links() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        let build = root.join(".lake/build");
        let dir = build.join("lib/lean/D5");
        fs::create_dir_all(&dir)?;
        let now = UNIX_EPOCH + Duration::from_secs(1_000_000);
        let write = |path, age| -> Result<()> {
            fs::File::create(path)?.set_modified(now - Duration::from_secs(age))?;
            Ok(())
        };
        assert!(expired(root, now)?);
        write(dir.join("A.olean"), 21600)?;
        write(dir.join("A.olean.private"), 21601)?;
        write(root.join("old.olean"), 21601)?;
        symlink(root.join("old.olean"), dir.join("Other.olean"))?;
        symlink(root, dir.join("cycle"))?;
        assert!(!expired(root, now)?);
        let marker = build.join(".release-refreshed-at");
        fs::write(&marker, "bad")?;
        assert!(expired(root, now)?);
        fs::remove_file(&marker)?;
        symlink("missing", &marker)?;
        assert_eq!(
            expired(root, now).unwrap_err().to_string(),
            "cache refresh timestamp is a symlink"
        );
        fs::remove_file(&marker)?;
        write(dir.join("B.olean"), 21601)?;
        assert!(expired(root, now)?);
        fs::write(&marker, "1970-01-12T13:46:40Z")?;
        assert!(!expired(root, now)?);
        Ok(())
    }

    #[test]
    fn archive_budget_checks_only_the_configured_integer() {
        assert!(matches!(budget(None), Attempt::Disabled));
        for v in ["1", "00001", "21600"] {
            assert!(matches!(budget(Some(OsStr::new(v))), Attempt::Disabled));
        }
        for v in ["", "0", " 1", "+1", "-1", "21601", "1.0", "99999999999999"] {
            assert!(matches!(
                budget(Some(OsStr::new(v))),
                Attempt::InvalidBudget
            ));
        }
        assert!(matches!(
            budget(Some(OsStr::from_bytes(b"\xff"))),
            Attempt::InvalidBudget
        ));
    }
}
