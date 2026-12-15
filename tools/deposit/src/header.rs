#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
enum Decision {
    Malformed,
    Mismatch,
    Continue,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Decision::Malformed => !canonical,
    Decision::Mismatch => canonical
        && valid_gid && !other_owner && !matches_path,
    Decision::Continue => canonical
        && (!valid_gid || other_owner || matches_path),
}))]
fn decide(canonical: bool, valid_gid: bool, other_owner: bool, matches_path: bool) -> Decision {
    if !canonical {
        Decision::Malformed
    } else if valid_gid && !other_owner && !matches_path {
        Decision::Mismatch
    } else {
        Decision::Continue
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (gid && generality && mirrors && anchors && digest)
))]
fn shape(gid: bool, generality: bool, mirrors: bool, anchors: bool, digest: bool) -> bool {
    gid && generality && mirrors && anchors && digest
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::header;
#[cfg(not(verus_keep_ghost))]
pub use runtime::{check, Error};

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (different_module && same_gid && canonical)
))]
fn owns_gid(different_module: bool, same_gid: bool, canonical: bool) -> bool {
    different_module && same_gid && canonical
}

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{decide, owns_gid, shape, Decision};
    use serde::Deserialize;

    #[derive(Debug, PartialEq)]
    pub enum Error {
        Rejected(String),
        Invalid(String),
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Peer {
        path: String,
        lines: Vec<String>,
    }

    #[derive(Deserialize)]
    #[serde(rename_all = "camelCase", deny_unknown_fields)]
    struct Facts {
        target: String,
        protected_base: String,
        lines: Vec<String>,
        peers: Option<Vec<Peer>>,
        valid_gid: Option<bool>,
        other_owner: Option<bool>,
        inputs: Option<crate::utility::Inputs>,
        utility: Option<String>,
        detail: Option<String>,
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
        {
            return Err(Error::Invalid(format!(
                "inconsistent header inputs: {target}"
            )));
        }
        for peer in facts.peers.iter().flatten() {
            if peer.path == target
                || !peer.path.starts_with("D5/")
                || !peer.path.ends_with(".lean")
                || peer
                    .path
                    .split('/')
                    .any(|part| matches!(part, "" | "." | ".."))
                || !std::fs::read_to_string(&peer.path).is_ok_and(|text| {
                    text.split('\n')
                        .take(7)
                        .eq(peer.lines.iter().map(String::as_str))
                })
            {
                return Err(Error::Invalid(format!(
                    "inconsistent peer inputs: {target}"
                )));
            }
        }
        evaluate(&facts)?;
        match (
            &facts.inputs,
            facts.utility.as_deref(),
            facts.detail.as_deref(),
        ) {
            (Some(inputs), None, None) if facts.peers.is_some() => {
                crate::utility::validate(target, &text, inputs)
            }
            // A standalone legacy harness may supply its original header response.
            (None, Some("accepted"), Some(""))
                if facts.peers.is_none()
                    && facts.valid_gid.is_some()
                    && facts.other_owner.is_some() =>
            {
                Ok(())
            }
            _ => Err(Error::Invalid(format!("invalid utility inputs: {target}"))),
        }
    }

    pub(crate) fn header(lines: &[String]) -> Option<&str> {
        // Preserve CR and BOM. Only the protected baseline permits wrapped anchors.
        let line = |n: usize| lines.get(n).map_or("", String::as_str);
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
        let canonical = shape(
            !gid.is_empty(),
            matches!(
                line(1),
                "   generality: G" | "   generality: I" | "   generality: E"
            ),
            mirror(2, "   mirror-B: ") && mirror(3, "   mirror-E: "),
            anchors,
            digest,
        );
        canonical.then(|| gid.trim())
    }

    fn evaluate(facts: &Facts) -> Result<(), Error> {
        let target = &facts.target;
        let expected = target
            .strip_suffix(".lean")
            .ok_or_else(|| Error::Invalid(target.clone()))?;
        let gid = header(&facts.lines);
        let address = gid.unwrap_or_default();
        let candidates: &[Peer] = match (&facts.peers, facts.valid_gid, facts.other_owner) {
            (Some(rows), None, None) => rows,
            // Older fixtures supply flags. Their values cannot authorize a
            // mismatched address, which always requires current peer lines.
            (None, Some(_), Some(_)) if address == expected || gid.is_none() => &[],
            _ => return Err(Error::Invalid(format!("missing peer inputs: {target}"))),
        };
        let other_owner = candidates.iter().any(|peer| {
            let parsed = header(&peer.lines);
            owns_gid(peer.path != *target, parsed == gid, parsed.is_some())
        });
        let decision = decide(
            gid.is_some(),
            crate::gid::canonical(address),
            other_owner,
            address == expected,
        );
        match decision {
            Decision::Malformed => return Err(Error::Rejected(format!("SL-012 {target}: expected the canonical Lean header at byte zero (six-line legacy header or seven-line header with utility)"))),
            Decision::Mismatch => return Err(Error::Rejected(format!("SL-012 {target}: GID '{address}' does not match '{expected}'"))),
            Decision::Continue => {}
        }
        Ok(())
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
                valid_gid: None,
                other_owner: None,
                peers: Some(Vec::new()),
                inputs: None,
                utility: None,
                detail: None,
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
            input.peers = Some(vec![Peer {
                path: "D5/S0/Carrier/Other.lean".into(),
                lines: input.lines.clone(),
            }]);
            assert_eq!(evaluate(&input), Ok(()));
            input.peers.as_mut().unwrap()[0].lines[1].clear();
            assert!(matches!(evaluate(&input), Err(Error::Rejected(_))));
            input.peers = None;
            input.valid_gid = Some(false);
            input.other_owner = Some(true);
            assert!(matches!(evaluate(&input), Err(Error::Invalid(_))));
            assert_eq!(
                evaluate(&facts(&HEADER.replace("Ring", "not-a-gid"))),
                Ok(())
            );
        }
    }
}
