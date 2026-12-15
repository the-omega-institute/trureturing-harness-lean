#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
enum Decision {
    Malformed,
    Mismatch,
    Continue,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Decision::Malformed => !(gid && generality && mirrors && anchors && digest),
    Decision::Mismatch => gid && generality && mirrors && anchors && digest
        && valid_gid && !other_owner && !matches_path,
    Decision::Continue => gid && generality && mirrors && anchors && digest
        && (!valid_gid || other_owner || matches_path),
}))]
fn decide(
    gid: bool,
    generality: bool,
    mirrors: bool,
    anchors: bool,
    digest: bool,
    valid_gid: bool,
    other_owner: bool,
    matches_path: bool,
) -> Decision {
    if !(gid && generality && mirrors && anchors && digest) {
        Decision::Malformed
    } else if valid_gid && !other_owner && !matches_path {
        Decision::Mismatch
    } else {
        Decision::Continue
    }
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::{check, Error};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{decide, Decision};
    use serde::Deserialize;

    #[derive(Debug, PartialEq)]
    pub enum Error {
        Rejected(String),
        Invalid(String),
    }

    #[derive(Deserialize)]
    #[serde(rename_all = "camelCase", deny_unknown_fields)]
    struct Facts {
        target: String,
        protected_base: String,
        lines: Vec<String>,
        valid_gid: bool,
        other_owner: bool,
        utility: String,
        detail: String,
    }

    pub fn check(target: &str, base: &str, data: &[u8]) -> Result<(), Error> {
        let facts: Facts = serde_json::from_slice(data)
            .map_err(|e| Error::Invalid(format!("invalid header inputs: {e}")))?;
        let text = std::fs::read_to_string(target).map_err(|e| Error::Invalid(e.to_string()))?;
        if facts.target != target
            || facts.protected_base != base
            || !text
                .split('\n')
                .take(7)
                .eq(facts.lines.iter().map(String::as_str))
            || (!facts.valid_gid && facts.other_owner)
        {
            return Err(Error::Invalid(format!(
                "inconsistent header inputs: {target}"
            )));
        }
        evaluate(&facts)
    }

    fn evaluate(facts: &Facts) -> Result<(), Error> {
        let target = &facts.target;
        let expected = target
            .strip_suffix(".lean")
            .ok_or_else(|| Error::Invalid(target.clone()))?;
        // Preserve CR and BOM. Only the protected baseline permits wrapped anchors.
        let line = |n: usize| facts.lines.get(n).map_or("", String::as_str);
        let gid = line(0).strip_prefix("/- GID: ").unwrap_or_default();
        let mirror = |n, prefix| line(n).strip_prefix(prefix).is_some_and(|s| !s.is_empty());
        let anchors = line(4)
            .strip_prefix("   anchors: [")
            .is_some_and(|s| s.ends_with(']'));
        let digest = line(if line(5).starts_with("   utility: ") {
            6
        } else {
            5
        })
        .strip_prefix("   digest: ")
        .and_then(|s| s.rsplit_once(" -/"))
        .is_some_and(|(s, _)| !s.trim().is_empty());
        let decision = decide(
            !gid.is_empty(),
            matches!(
                line(1),
                "   generality: G" | "   generality: I" | "   generality: E"
            ),
            mirror(2, "   mirror-B: ") && mirror(3, "   mirror-E: "),
            anchors,
            digest,
            facts.valid_gid,
            facts.other_owner,
            gid.trim() == expected,
        );
        match decision {
            Decision::Malformed => return Err(Error::Rejected(format!("SL-012 {target}: expected the canonical Lean header at byte zero (six-line legacy header or seven-line header with utility)"))),
            Decision::Mismatch => return Err(Error::Rejected(format!("SL-012 {target}: GID '{}' does not match '{expected}'", gid.trim()))),
            Decision::Continue => {}
        }
        let detail = facts.detail.strip_suffix('\n').unwrap_or(&facts.detail);
        match facts.utility.as_str() {
            "accepted" if detail.is_empty() => Ok(()),
            "rejected" if detail.starts_with("DEPOSIT_HEADER_UTILITY_") => {
                Err(Error::Rejected(detail.to_owned()))
            }
            "invalid" if detail.starts_with("DEPOSIT_HEADER_CHECK_INVALID ") => Err(
                Error::Invalid(detail["DEPOSIT_HEADER_CHECK_INVALID ".len()..].to_owned()),
            ),
            _ => Err(Error::Invalid(format!("invalid utility result: {target}"))),
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        const HEADER: &str = "/- GID: D5/S0/Carrier/Ring\n   generality: G\n   mirror-B: B\n   mirror-E: E\n   anchors: []\n   digest: test -/";

        fn facts(text: &str) -> Facts {
            Facts {
                target: "D5/S0/Carrier/Ring.lean".into(),
                protected_base: "b".repeat(40),
                lines: text.split('\n').take(7).map(str::to_owned).collect(),
                valid_gid: true,
                other_owner: false,
                utility: "accepted".into(),
                detail: String::new(),
            }
        }

        #[test]
        fn current_headers_preserve_byte_zero_whitespace_and_legacy_grammar() {
            for text in [
                HEADER.to_owned(),
                HEADER
                    .replace("G\n", "I\n")
                    .replace("   digest", "   utility: \n   digest"),
                HEADER
                    .replace("G\n", "E\n")
                    .replace("test", "test -/ suffix"),
                HEADER.replace("Ring", "Ring  "),
            ] {
                assert_eq!(evaluate(&facts(&text)), Ok(()), "{text}");
            }
            for text in [
                format!("\u{feff}{HEADER}"),
                HEADER.replace('\n', "\r\n"),
                HEADER.replace("G\n", "X\n"),
                HEADER.replace("mirror-B: B", "mirror-B: "),
                HEADER.replace("mirror-E:", "mirror-B:"),
                HEADER.replace("[]", "[x,\n   y]"),
                HEADER.replace("test", " \t"),
                HEADER.replace(" -/", ""),
                HEADER.replace("   digest", "   utility:\n   digest"),
                HEADER.replace("test", "test\n   wrapped"),
            ] {
                assert!(
                    matches!(evaluate(&facts(&text)), Err(Error::Rejected(reason))
                    if reason.contains("canonical Lean header")),
                    "{text}"
                );
            }
        }

        #[test]
        fn only_a_unique_parseable_gid_can_trigger_the_path_diagnostic() {
            let mut input = facts(&HEADER.replace("Ring", "Other"));
            assert_eq!(evaluate(&input), Err(Error::Rejected(
                "SL-012 D5/S0/Carrier/Ring.lean: GID 'D5/S0/Carrier/Other' does not match 'D5/S0/Carrier/Ring'".into()
            )));
            input.other_owner = true;
            assert_eq!(evaluate(&input), Ok(()));
            input.other_owner = false;
            input.valid_gid = false;
            assert_eq!(evaluate(&input), Ok(()));
        }
    }
}
