//! Decode the optional Release fetcher's final LEAN_CACHE_FETCH result.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (!extra && hour < 24 && minute < 60 && second < 60),
))]
fn valid_time(extra: bool, hour: i128, minute: i128, second: i128) -> bool {
    !extra && hour <= 23 && minute <= 59 && second <= 59
}

#[cfg(not(verus_keep_ghost))]
use super::report_receipt::Receipt;
#[cfg(not(verus_keep_ghost))]
use super::{
    env, exit_status, fs, io, report_admission, report_process, Command, OsStr, OsStrExt, Path,
    Result,
};
#[cfg(not(verus_keep_ghost))]
use crate::policy::{archive_consistent, ArchiveOutcome};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::time::{SystemTime, UNIX_EPOCH};

#[cfg(not(verus_keep_ghost))]
const SCRIPT: &str = "tools/scripts/worktree/lean-cache-publish.sh";
#[cfg(not(verus_keep_ghost))]
const TIMEOUT: &str = "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS";

#[cfg(not(verus_keep_ghost))]
fn valid_budget(raw: Option<&OsStr>) -> bool {
    raw.is_none_or(|raw| {
        raw.to_str().is_some_and(|value| {
            value.bytes().all(|b| b.is_ascii_digit())
                && matches!(value.parse::<u32>(), Ok(1..=21600))
        })
    })
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn fetch(
    admission: &report_admission::Admission,
    refresh_stale: bool,
) -> Result<Attempt> {
    admission.owned_lake()?;
    let root = admission.root();
    let script = root.join(SCRIPT);
    if !script.is_file() {
        return Ok(Attempt::failed(format!(
            "archive fetcher is absent: {}",
            script.display()
        )));
    }
    // The script owns local computation limits. Transfers have no outer deadline.
    if !valid_budget(env::var_os(TIMEOUT).as_deref()) {
        return Ok(Attempt::failed(format!(
            "archive fetch did not run: {TIMEOUT} must be 1..21600"
        )));
    }
    let mut cmd = Command::new("/bin/bash");
    cmd.current_dir(root)
        .arg(script)
        .args(["fetch", "--repository"])
        .arg(root);
    if refresh_stale {
        cmd.arg("--refresh-stale");
    }
    cmd.arg("--writer-owned");
    match report_process::run(&mut cmd, report_process::Check::Archive) {
        Ok(output) => Ok(Attempt::parse(
            &output.stdout,
            &output.stderr,
            exit_status(output.status).into(),
        )),
        Err(e) if e.kind() == io::ErrorKind::Interrupted => Err(e.into()),
        Err(e) => Ok(Attempt::failed(format!("archive fetch did not run: {e}"))),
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

#[cfg(not(verus_keep_ghost))]
pub(super) struct Attempt {
    pub(super) outcome: ArchiveOutcome,
    mode: Option<String>,
    producer: Option<String>,
    workflow: Option<String>,
    reason: Option<String>,
    skip: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
impl Attempt {
    pub(super) fn not_attempted() -> Self {
        Self {
            outcome: ArchiveOutcome::Skipped,
            mode: None,
            skip: None,
            producer: None,
            workflow: None,
            reason: None,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Attempt {
    pub(super) fn skipped(reason: impl Into<String>) -> Self {
        Self {
            outcome: ArchiveOutcome::Skipped,
            skip: Some(reason.into()),
            reason: None,
            mode: None,
            producer: None,
            workflow: None,
        }
    }

    pub(super) fn failed(reason: String) -> Self {
        Self {
            outcome: ArchiveOutcome::Failed,
            skip: None,
            reason: Some(reason),
            mode: None,
            producer: None,
            workflow: None,
        }
    }

    pub(super) fn record<'a>(&'a self, receipt: &mut Receipt<'a>) {
        use ArchiveOutcome::*;
        receipt.archive_status = match self.outcome {
            Unpacked => "unpacked",
            Skipped => "not_attempted",
            Miss => "miss",
            Rejected => "rejected",
            Failed => "failed",
        };
        receipt.archive_mode = self.mode.as_deref();
        receipt.archive_skip_reason = self.skip.as_deref();
        receipt.archive_reason = self.reason.as_deref();
        receipt.archive_producer_commit_sha = self.producer.as_deref();
        receipt.archive_workflow_run_id = self.workflow.as_deref();
    }

    pub(super) fn parse(stdout: &[u8], stderr: &[u8], code: i32) -> Self {
        use ArchiveOutcome::*;
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(stdout),
            String::from_utf8_lossy(stderr)
        );
        let Some(line) = text
            .split('\n')
            .rev()
            .find_map(|s| s.trim_start().strip_prefix("LEAN_CACHE_FETCH "))
        else {
            return Self::failed(format!("archive fetcher emitted no receipt (exit {code})"));
        };
        let payload: Value = match serde_json::from_str(line) {
            Ok(value) => value,
            Err(error) => return Self::failed(format!("archive receipt is malformed: {error}")),
        };
        let kind = match &payload {
            Value::Null => "Null",
            Value::Bool(true) => "True",
            Value::Bool(false) => "False",
            Value::String(_) => "String",
            Value::Array(_) => "Array",
            Value::Number(_) => "Number",
            Value::Object(_) => "",
        };
        if !kind.is_empty() {
            return Self::failed(format!("archive receipt is not an object ({kind})"));
        }
        let field = |name: &str| payload[name].as_str().map(str::to_owned);
        let status = field("status");
        let outcome = match status.as_deref() {
            Some("unpacked") => Unpacked,
            Some("skipped") => Skipped,
            Some("miss") => Miss,
            Some("rejected") => Rejected,
            _ => Failed,
        };
        if !archive_consistent(outcome, code == 0) {
            return Self::failed(format!(
                "archive receipt says {} but the fetcher exited {code}",
                status.unwrap_or_default()
            ));
        }
        let mut reason = field("reason");
        match outcome {
            Skipped => {
                return Self::skipped(
                    reason.unwrap_or_else(|| "no archive material was installed".into()),
                )
            }
            Unpacked => reason = None,
            Rejected => {
                if let Some(stage) = field("stage") {
                    reason = Some(format!("{stage}: {}", reason.unwrap_or_default()));
                }
                reason = reason.or(status);
            }
            _ => reason = reason.or(status),
        }
        Self {
            outcome,
            mode: field("mode"),
            producer: field("producer_commit_sha"),
            workflow: field("workflow_run_id"),
            reason,
            skip: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ArchiveOutcome::*;

    use std::os::unix::{fs::symlink, process::CommandExt};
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
    fn archive_runs_once_under_ownership_and_cooperatively_cancels() -> Result<()> {
        use crate::runtime::native::report_pins;
        const PROBE: &str = "REPORT_ARCHIVE_TEST";
        let Ok(case) = env::var(PROBE) else {
            let name = concat!(
                module_path!(),
                "::archive_runs_once_under_ownership_and_cooperatively_cancels"
            );
            for (case, budget) in [("invalid", " 1"), ("run", "0001"), ("cancel", "21600")] {
                let output = Command::new(env::current_exe()?)
                    .args(["--exact", name.split_once("::").unwrap().1, "--nocapture"])
                    .env(PROBE, case)
                    .env(TIMEOUT, budget)
                    .env_remove("BASH_ENV")
                    .process_group(0)
                    .output()?;
                assert!(output.status.success(), "{output:?}");
                assert!(String::from_utf8_lossy(&output.stdout).contains("1 passed"));
            }
            return Ok(());
        };
        let fixture = report_pins::tests::fixture()?;
        let root = fixture.path().canonicalize()?;
        let admission =
            report_admission::acquire(&root, &root.join("config"), &root.join("guards")).unwrap();
        let script = root.join(SCRIPT);
        assert_eq!(
            fetch(&admission, false)?.reason.unwrap(),
            format!("archive fetcher is absent: {}", script.display())
        );
        fs::create_dir_all(script.parent().unwrap())?;
        fs::write(
            &script,
            r#"printf '%s\n' "$PWD" "$@" >> calls
printf 'LEAN_CACHE_FETCH {"status":"unpacked"}\n'
printf 'LEAN_CACHE_FETCH {"status":"miss","reason":"empty"}\n' >&2
exit 7
"#,
        )?;
        let calls = root.join("calls");
        match case.as_str() {
            "invalid" => {
                assert_eq!(
                    fetch(&admission, true)?.reason.unwrap(),
                    format!("archive fetch did not run: {TIMEOUT} must be 1..21600")
                );
                assert!(!calls.exists());
            }
            "run" => {
                for refresh in [false, true] {
                    let attempt = fetch(&admission, refresh)?;
                    assert_eq!(attempt.outcome, Miss);
                    assert_eq!(attempt.reason.as_deref(), Some("empty"));
                    let refresh = if refresh { "--refresh-stale\n" } else { "" };
                    let dir = root.display();
                    assert_eq!(
                        fs::read_to_string(&calls)?,
                        format!("{dir}\nfetch\n--repository\n{dir}\n{refresh}--writer-owned\n")
                    );
                    fs::remove_file(&calls)?;
                }
                symlink(&root, root.join(".lake"))?;
                assert!(fetch(&admission, false).is_err());
                assert!(!calls.exists());
            }
            _ => {
                fs::write(
                    script,
                    r#"trap 'echo done > rolled-back; exit 0' TERM
kill -INT "$PPID"
for ((i=0;i<100;i++)); do sleep 0.02; done
"#,
                )?;
                let scope = report_process::start()?;
                assert!(fetch(&admission, false).is_err());
                assert_eq!(scope.finish(), Some(130));
                assert!(root.join("rolled-back").exists());
            }
        }
        Ok(())
    }

    #[test]
    fn archive_budget_checks_only_the_configured_integer() {
        assert!(valid_budget(None));
        for v in ["1", "00001", "21600"] {
            assert!(valid_budget(Some(OsStr::new(v))));
        }
        for v in ["", "0", " 1", "+1", "-1", "21601", "1.0", "99999999999999"] {
            assert!(!valid_budget(Some(OsStr::new(v))));
        }
    }

    #[test]
    fn contradictory_or_missing_receipts_never_claim_installation() {
        for (label, good, outcome) in [
            ("unpacked", 0, Unpacked),
            ("skipped", 0, Skipped),
            ("miss", 1, Miss),
            ("rejected", 1, Rejected),
        ] {
            let line = format!("LEAN_CACHE_FETCH {{\"status\":\"{label}\"}}");
            let parse = |code| Attempt::parse(line.as_bytes(), &[], code);
            assert_eq!(parse(good).outcome, outcome);
            assert_eq!(parse(1 - good).outcome, Failed);
        }
        for payload in ["", "LEAN_CACHE_FETCH []", "LEAN_CACHE_FETCH {"] {
            assert_eq!(Attempt::parse(payload.as_bytes(), &[], 0).outcome, Failed);
        }
    }

    #[test]
    fn last_receipt_in_concatenated_stream_controls_reason_and_provenance() {
        let success = b"LEAN_CACHE_FETCH {\"status\":\"unpacked\"}\n";
        let refusal = br#"  LEAN_CACHE_FETCH {"status":"rejected","stage":"fetch","reason":"absent","producer_commit_sha":"source","workflow_run_id":"42"}
diagnostic"#;
        let attempt = Attempt::parse(success, refusal, 1);
        let mut receipt = Receipt::new("ready", std::path::Path::new("/worktree"), None);
        attempt.record(&mut receipt);
        assert_eq!(receipt.archive_status, "rejected");
        assert_eq!(receipt.archive_reason, Some("fetch: absent"));
        assert_eq!(receipt.archive_producer_commit_sha, Some("source"));
        assert_eq!(receipt.archive_workflow_run_id, Some("42"));
        assert!(receipt.archive_skip_reason.is_none());
    }
}
