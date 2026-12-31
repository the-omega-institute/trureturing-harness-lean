//! Name Report assignments and recognize their historical observation suffix.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

use crate::{inspector_rows::equal_bytes, policy::report_hex};

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) open spec fn source_sha(sha: Seq<u8>) -> bool {
        sha.len() == 40 && forall|i: int| 0 <= i < sha.len() ==>
            (48 <= #[trigger] sha[i] <= 57 || 97 <= sha[i] <= 102)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (attempt > 0 && batch > 0
        && (phase@ == "current".spec_bytes() || phase@ == "backlog".spec_bytes())
        && (match source {
            Some(sha) => source_sha(sha@),
            None => !counts,
        })),
))]
pub(crate) fn valid_request(
    phase: &[u8],
    attempt: u64,
    batch: u64,
    source: Option<&[u8]>,
    counts: bool,
) -> bool {
    attempt > 0
        && batch > 0
        && (equal_bytes(phase, "current".as_bytes()) || equal_bytes(phase, "backlog".as_bytes()))
        && match source {
            Some(sha) => report_hex(sha, 40),
            None => !counts,
        }
}

// The decoder separates fields at the literal hyphen. The policy checks
// their exact positions and spelling, including the leading empty field.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (fields@[0].spec_bytes() == "".spec_bytes()
        && fields@[1].spec_bytes() == "ready".spec_bytes()
        && fields@[3].spec_bytes() == "cached".spec_bytes()
        && fields@[5].spec_bytes() == "modules".spec_bytes()
        && fields@[7].spec_bytes() == "shards".spec_bytes()),
))]
fn suffix_layout(fields: &[&str; 9]) -> bool {
    equal_bytes(fields[0].as_bytes(), "".as_bytes())
        && equal_bytes(fields[1].as_bytes(), "ready".as_bytes())
        && equal_bytes(fields[3].as_bytes(), "cached".as_bytes())
        && equal_bytes(fields[5].as_bytes(), "modules".as_bytes())
        && equal_bytes(fields[7].as_bytes(), "shards".as_bytes())
}

// Each span supplies the byte lengths of the Unicode decimal prefix and
// the complete field. A nonempty decimal prefix must cover the whole field.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (source_sha(source@) && forall|j: int| 0 <= j < 4 ==> {
        let span = #[trigger] spans@[j];
        0 < span.0 && span.0 == span.1
    }),
))]
fn valid_annotation(source: &[u8], spans: &[(usize, usize); 4]) -> bool {
    if !report_hex(source, 40) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant source_sha(source@), i <= 4,
            forall|j: int| 0 <= j < i ==> {
                let span = #[trigger] spans@[j];
                0 < span.0 && span.0 == span.1
            },
        decreases 4 - i,
    ))]
    while i < 4 {
        let (decimal, field) = spans[i];
        if decimal == 0 || decimal != field {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(not(verus_keep_ghost))]
const SOURCE_MARKER: &str = "-source-";

#[cfg(not(verus_keep_ghost))]
fn suffix_fields(tail: &str) -> Option<(&str, [&str; 4])> {
    let (source, counts) = tail.split_at_checked(40)?;
    let mut parts = counts.split('-');
    let mut fields = [""; 9];
    for field in &mut fields {
        *field = parts.next()?;
    }
    if parts.next().is_some() || !suffix_layout(&fields) {
        return None;
    }
    Some((source, [fields[2], fields[4], fields[6], fields[8]]))
}

/// Split the anchored historical suffix when it is complete. Keep the
/// original name on any malformed suffix for the worker's owner check.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn split(name: &str) -> (&str, Option<&str>) {
    use unicode_general_category::{get_general_category, GeneralCategory::DecimalNumber};

    // A valid suffix contains no further "-source-" marker.
    let Some((prefix, tail)) = name.rsplit_once(SOURCE_MARKER) else {
        return (name, None);
    };
    let Some((source, counts)) = suffix_fields(tail) else {
        return (name, None);
    };
    let spans = counts.map(|count| {
        let rest = count.trim_start_matches(|c| get_general_category(c) == DecimalNumber);
        (count.len() - rest.len(), count.len())
    });
    if valid_annotation(source.as_bytes(), &spans) {
        (prefix, Some(source))
    } else {
        (name, None)
    }
}

// The deployment sample still accepts only its original ASCII u64
// counters and canonical batch spelling. Its caller compares the source
// with the separately validated pin.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn sample_label(name: &str) -> Option<(u64, &str, [u64; 4])> {
    let (batch, tail) = name.split_once(SOURCE_MARKER)?;
    if batch.starts_with('0') || !batch.bytes().all(|v| v.is_ascii_digit()) {
        return None;
    }
    let (source, fields) = suffix_fields(tail)?;
    let mut counts = [0; 4];
    for (slot, field) in counts.iter_mut().zip(fields) {
        if !field.bytes().all(|v| v.is_ascii_digit()) {
            return None;
        }
        *slot = field.parse().ok()?;
    }
    Some((batch.parse().ok()?, source, counts))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn write_name(
    input: impl std::io::Read,
    mut output: impl std::io::Write,
) -> Result<(), Box<dyn std::error::Error>> {
    const INVALID: &str = "invalid Report assignment name request";
    let (phase, attempt, batch, source, counts): (
        String,
        u64,
        u64,
        Option<String>,
        Option<[u64; 4]>,
    ) = serde_json::from_reader(input)?;
    let source = source.as_deref();
    if !valid_request(
        phase.as_bytes(),
        attempt,
        batch,
        source.map(str::as_bytes),
        counts.is_some(),
    ) {
        return Err(INVALID.into());
    }
    let prefix = crate::archives::report_assignment_prefix(&phase, attempt, batch);
    match counts {
        None => writeln!(output, "{prefix}")?,
        Some([ready, cached, modules, shards]) => {
            let source = source.ok_or(INVALID)?;
            writeln!(
                output,
                "{prefix}{SOURCE_MARKER}{source}-ready-{ready}-cached-{cached}-modules-{modules}-shards-{shards}"
            )?;
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn run() -> Result<(), Box<dyn std::error::Error>> {
    use std::io;

    write_name(io::stdin().lock(), io::stdout().lock())
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use serde_json::json;

    const SOURCE: &str = "0123456789abcdef0123456789abcdef01234567";
    const PREFIX: &str = "report-work-backlog-2-3";

    #[test]
    fn renders_plain_and_source_bound_names() {
        for (input, expected) in [
            (json!(["backlog", 2, 3, null, null]), format!("{PREFIX}\n")),
            (
                json!(["backlog", 2, 3, SOURCE, null]),
                format!("{PREFIX}\n"),
            ),
            (
                json!(["backlog", 2, 3, SOURCE, [13, 8, 11, 3]]),
                format!("{PREFIX}-source-{SOURCE}-ready-13-cached-8-modules-11-shards-3\n"),
            ),
            (
                json!(["current", 1, 1, SOURCE, [0, 0, 0, 0]]),
                format!(
                    "report-work-current-1-1-source-{SOURCE}-ready-0-cached-0-modules-0-shards-0\n"
                ),
            ),
        ] {
            let mut output = Vec::new();
            write_name(input.to_string().as_bytes(), &mut output).unwrap();
            assert_eq!(output.as_slice(), expected.as_bytes());
        }
    }

    #[test]
    fn refuses_invalid_requests() {
        for input in [
            json!(["other", 1, 1, null, null]),
            json!(["current", 0, 1, null, null]),
            json!(["current", 1, 0, null, null]),
            json!(["current", -1, 1, null, null]),
            json!(["current", true, 1, null, null]),
            json!(["current", 1.0, 1, null, null]),
            json!(["current", "1", 1, null, null]),
            json!(["current", 1, 1, null, [0, 0, 0, 0]]),
            json!(["current", 1, 1, SOURCE.to_uppercase(), [0, 0, 0, 0]]),
            json!(["current", 1, 1, SOURCE.to_uppercase(), null]),
            json!(["current", 1, 1, "abc", [0, 0, 0, 0]]),
            json!(["current", 1, 1, SOURCE, [0, 0, 0]]),
            json!(["current", 1, 1, SOURCE, []]),
            json!(["current", 1, 1, SOURCE, [0, 0, 0, 0, 0]]),
            json!(["current", 1, 1, SOURCE, [0, 0, true, 0]]),
            json!(["current", 1, 1, SOURCE, [0, 0, -1, 0]]),
            json!(["current", 1, 1, SOURCE, [0, 0, 0.0, 0]]),
            json!(["current", 1, 1, SOURCE, ["0", 0, 0, 0]]),
            json!(["current", 1, 1, null]),
            json!(["current", 1, 1, null, null, null]),
        ] {
            let mut output = Vec::new();
            assert!(
                write_name(input.to_string().as_bytes(), &mut output).is_err(),
                "{input}"
            );
            assert!(output.is_empty(), "{input}");
        }
    }

    #[test]
    fn recognizes_historical_decimal_suffixes_without_numeric_conversion() {
        let unicode = format!("{PREFIX}-source-{SOURCE}-ready-٠١-cached-１２-modules-𝟡-shards-३");
        let leading_zero =
            format!("{PREFIX}-source-{SOURCE}-ready-001-cached-00-modules-0-shards-9");
        let large = format!(
            "{PREFIX}-source-{SOURCE}-ready-18446744073709551616-cached-0-modules-0-shards-0"
        );
        let ascii = format!("{PREFIX}-source-{SOURCE}-ready-13-cached-8-modules-11-shards-3");
        for annotated in [ascii, unicode, leading_zero, large] {
            assert_eq!(split(&annotated), (PREFIX, Some(SOURCE)));
        }
        let nested =
            format!("{PREFIX}-source-extra-source-{SOURCE}-ready-1-cached-2-modules-3-shards-4");
        assert_eq!(
            split(&nested),
            ("report-work-backlog-2-3-source-extra", Some(SOURCE))
        );
        assert_eq!(split(PREFIX), (PREFIX, None));
    }

    #[test]
    fn malformed_suffixes_keep_the_original_name() {
        let valid = format!("{PREFIX}-source-{SOURCE}-ready-1-cached-2-modules-3-shards-4");
        for invalid in [
            valid.replace(SOURCE, &SOURCE.to_uppercase()),
            valid.replace(SOURCE, &format!("é{}", &SOURCE[1..])),
            valid.replace(SOURCE, &SOURCE[..39]),
            valid.replace("-ready-1", "-ready-"),
            valid.replace("-ready-1", "-ready-+1"),
            valid.replace("-ready-1", "-ready--1"),
            valid.replace("-ready-1", "-ready-²"),
            valid.replace("-ready-1", "-ready-Ⅳ"),
            valid.replace("-ready-1", "-ready-1\u{0301}"),
            valid.replace("-cached-", "-modules-"),
            valid.replace("-shards-4", ""),
            format!("{valid}\n"),
            format!("{valid}-extra"),
            format!("{valid}-source-"),
        ] {
            assert_eq!(split(&invalid), (invalid.as_str(), None));
        }
    }

    #[test]
    fn deployment_sample_retains_its_original_numeric_contract() {
        let label = format!("3-source-{SOURCE}-ready-001-cached-2-modules-3-shards-4");
        assert_eq!(sample_label(&label), Some((3, SOURCE, [1, 2, 3, 4])));
        let arbitrary_source = format!("-source-{}", "x".repeat(32));
        let old_label = label.replace(SOURCE, &arbitrary_source);
        assert_eq!(
            sample_label(&old_label),
            Some((3, arbitrary_source.as_str(), [1, 2, 3, 4]))
        );
        for invalid in [
            format!("0{label}"),
            label.replace("3-source-", "0-source-"),
            label.replace("3-source-", "18446744073709551616-source-"),
            label.replace("-ready-001", "-ready-١"),
            label.replace("-ready-001", "-ready-+1"),
            label.replace("-ready-001", "-ready-18446744073709551616"),
            format!("{label}\n"),
        ] {
            assert_eq!(sample_label(&invalid), None);
        }
    }
}
