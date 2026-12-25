//! Classify the complete Lake transcript supplied by report_progress.run_inspector.
//! The caller owns the exit status, the 2 MiB byte limit and UTF-8 replacement.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Components in the Lake summary accept ASCII letters, digits and underscores.
// The broader report-repair-missing grammar also accepts hyphens.
#[cfg(verus_keep_ghost)]
verus! {
spec fn name_byte(c: u8) -> bool {
    65 <= c <= 90 || 97 <= c <= 122 || 48 <= c <= 57 || c == 95
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (part@.len() > 0 && forall|j: int| 0 <= j < part@.len() ==>
        name_byte(#[trigger] part@[j])),
))]
fn component(part: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= part@.len(),
            forall|j: int| 0 <= j < i ==> name_byte(#[trigger] part@[j]),
        decreases part@.len() - i
    ))]
    while i < part.len() {
        match part[i] {
            65..=90 | 97..=122 | 48..=57 | 95 => i += 1,
            _ => return false,
        }
    }
    i != 0
}

// Compare sorted names, including multiplicity. One extra error or failure
// marker makes this an ordinary build failure, even if all listed names match.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (expected@.len() > 0 && expected@.len() == found@.len()
        && errors == expected@.len() && marks == expected@.len()
        && (forall|j: int| 0 <= j < expected@.len() ==>
            (#[trigger] expected@[j])@ == found@[j]@)),
))]
fn complete(expected: &[String], found: &[String], errors: usize, marks: usize) -> bool {
    if expected.is_empty()
        || expected.len() != found.len()
        || errors != expected.len()
        || marks != expected.len()
    {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= expected@.len(), expected@.len() == found@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] expected@[j])@ == found@[j]@,
        decreases expected@.len() - i
    ))]
    while i < expected.len() {
        if expected[i] == found[i] {
            i += 1;
        } else {
            return false;
        }
    }
    true
}

#[cfg(not(verus_keep_ghost))]
mod transcript {
    use super::{complete, component};
    use serde_json::{json, Value};

    // Python 3.12 re uses Unicode 15.0 decimal digits for Lake counters.
    // Each Nd block below starts at its digit zero and contains ten digits.
    // is_numeric() would also admit fractions and superscripts.
    fn counter(text: &str) -> bool {
        const ZEROS: &[u32] = &[
            0x30, 0x660, 0x6f0, 0x7c0, 0x966, 0x9e6, 0xa66, 0xae6, 0xb66, 0xbe6, 0xc66, 0xce6,
            0xd66, 0xde6, 0xe50, 0xed0, 0xf20, 0x1040, 0x1090, 0x17e0, 0x1810, 0x1946, 0x19d0,
            0x1a80, 0x1a90, 0x1b50, 0x1bb0, 0x1c40, 0x1c50, 0xa620, 0xa8d0, 0xa900, 0xa9d0, 0xa9f0,
            0xaa50, 0xabf0, 0xff10, 0x104a0, 0x10d30, 0x11066, 0x110f0, 0x11136, 0x111d0, 0x112f0,
            0x11450, 0x114d0, 0x11650, 0x116c0, 0x11730, 0x118e0, 0x11950, 0x11c50, 0x11d50,
            0x11da0, 0x11f50, 0x16a60, 0x16ac0, 0x16b50, 0x1d7ce, 0x1d7d8, 0x1d7e2, 0x1d7ec,
            0x1d7f6, 0x1e140, 0x1e2f0, 0x1e4f0, 0x1e950, 0x1fbf0,
        ];
        !text.is_empty()
            && text.chars().all(|c| {
                let code = c as u32;
                let i = ZEROS.partition_point(|&zero| zero <= code);
                i > 0 && code - ZEROS[i - 1] < 10
            })
    }

    fn module(name: &str) -> bool {
        name.split('.').all(|part| component(part.as_bytes()))
    }

    fn diagnostic(line: &str) -> Option<&str> {
        let (progress, name) = line.strip_prefix("✖ [")?.split_once("] Building ")?;
        let (step, total) = progress.split_once('/')?;
        (counter(step) && counter(total) && module(name)).then_some(name)
    }

    fn misses(output: &str) -> Option<Value> {
        let (header, summary) = output.rsplit_once("Some required targets logged failures:\n")?;
        let summary = summary.strip_suffix("error: build failed\n")?;
        // Python splitlines() accepts CRLF as one separator, and drops a
        // single terminal separator. The header regex only accepts LF.
        let summary = summary.replace("\r\n", "\n");
        let mut names = Vec::new();
        for line in summary.split_terminator([
            '\n', '\r', '\x0b', '\x0c', '\x1c', '\x1d', '\x1e', '\u{85}', '\u{2028}', '\u{2029}',
        ]) {
            let name = line.strip_prefix("- ")?;
            if !module(name) {
                return None;
            }
            names.push(name.to_owned());
        }

        let mut found = Vec::new();
        let mut lines = header.split('\n').peekable();
        while let Some(line) = lines.next() {
            if lines.peek() == Some(&"error: target is out-of-date and needs to be rebuilt") {
                if let Some(name) = diagnostic(line) {
                    found.push(name.to_owned());
                }
            }
        }
        let mut expected = names.clone();
        expected.sort_unstable();
        found.sort_unstable();
        complete(
            &expected,
            &found,
            header.matches("error:").count(),
            header.matches('✖').count(),
        )
        .then(|| json!(names))
    }

    pub(crate) fn classify(request: Value) -> Value {
        match request.as_str() {
            Some(text) => misses(text).unwrap_or_else(|| json!([])),
            None => Value::Null,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use transcript::classify;

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::{complete, component};

    #[test]
    fn component_alphabet() {
        assert!(!component(b""));
        for c in 0..=u8::MAX {
            assert_eq!(
                component(&[b'A', c]),
                c.is_ascii_alphanumeric() || c == b'_'
            );
        }
    }

    #[test]
    fn compare_each_name_and_both_marker_counts() {
        let expected = ["A".to_owned(), "A".to_owned(), "B".to_owned()];
        let other = ["A".to_owned(), "B".to_owned(), "B".to_owned()];
        assert!(!complete(&[], &[], 0, 0));
        assert!(!complete(&expected, &other, 3, 3));
        assert!(!complete(&expected, &expected[..2], 3, 3));
        for errors in 0..=4 {
            for marks in 0..=4 {
                assert_eq!(
                    complete(&expected, &expected, errors, marks),
                    errors == 3 && marks == 3
                );
            }
        }
    }
}
