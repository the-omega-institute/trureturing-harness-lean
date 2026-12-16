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
    use crate::{native, snapshot, state};
    use base64::{engine::general_purpose::STANDARD, Engine};
    use std::collections::{BTreeMap, HashSet};
    use std::path::Path;
    use std::process::Command;

    #[derive(Debug, PartialEq)]
    pub enum Error {
        Rejected(String),
        Invalid(String),
    }

    type Sources = BTreeMap<String, String>;
    type ReadResult<T> = Result<T, Box<dyn std::error::Error>>;

    fn protected(base: &str, target: &str, state: &str) -> ReadResult<Sources> {
        if !matches!(base.len(), 40 | 64) || !base.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err("invalid protected revision".into());
        }
        let tree = Command::new("git")
            .args([
                "--literal-pathspecs",
                "ls-tree",
                "-z",
                base,
                "--",
                target,
                state,
            ])
            .output()?;
        if !tree.status.success() {
            return Err(String::from_utf8_lossy(&tree.stderr).into_owned().into());
        }
        let mut files = Sources::new();
        for entry in std::str::from_utf8(&tree.stdout)?.split_terminator('\0') {
            let (meta, path) = entry.split_once('\t').ok_or("invalid protected entry")?;
            let mut parts = meta.split(' ');
            if !matches!(parts.next(), Some("100644" | "100755"))
                || parts.next() != Some("blob")
                || (path != target && path != state)
            {
                return Err(format!("invalid protected source: {path}").into());
            }
            let oid = parts.next().ok_or("missing protected object")?;
            let blob = Command::new("git")
                .args(["cat-file", "blob", oid])
                .output()?;
            if !blob.status.success() {
                return Err(String::from_utf8_lossy(&blob.stderr).into_owned().into());
            }
            files.insert(path.to_owned(), String::from_utf8(blob.stdout)?);
        }
        Ok(files)
    }

    fn current() -> ReadResult<Sources> {
        let mut sources = Sources::new();
        let mut seen = HashSet::new();
        for row in snapshot::header_sources()? {
            if row.mode.is_none() {
                continue;
            }
            let path = row.path;
            if row.mode == Some("120000") || !seen.insert(native::folded(&path)) {
                return Err(format!("invalid or case-colliding header source: {path}").into());
            }
            let text = String::from_utf8(STANDARD.decode(row.body.ok_or("missing header bytes")?)?)
                .map_err(|_| format!("Repository file must be strict UTF-8: {path}."))?;
            sources.insert(path, text);
        }
        Ok(sources)
    }

    pub fn check(target: &str, base: &str, report: &Path) -> Result<(), Error> {
        let invalid = |e: Box<dyn std::error::Error>| Error::Invalid(e.to_string());
        let state = state::relative_path(target).map_err(|e| Error::Invalid(e.to_string()))?;
        let mut baseline = protected(base, target, &state).map_err(invalid)?;
        let sources = current().map_err(invalid)?;
        let text = sources
            .get(target)
            .ok_or_else(|| Error::Invalid(format!("deposit target does not exist: {target}")))?;
        if !sources.contains_key("Meta/FILEMAP.toml") || !sources.contains_key("Meta/domains.yaml")
        {
            return Err(Error::Invalid(
                "current snapshot lacks Meta/FILEMAP.toml or Meta/domains.yaml".into(),
            ));
        }
        snapshot::validate_policy(&sources).map_err(invalid)?;
        if !target.starts_with("D5/") || !target.ends_with(".lean") {
            return Err(Error::Invalid(format!(
                "deposit target is outside the registered SL-012 scope: {target}"
            )));
        }
        evaluate(target, text, &sources)?;
        let frozen = baseline.contains_key(&state);
        let previous = if frozen {
            None
        } else {
            baseline.remove(target)
        };
        crate::utility::check_header(target, text, frozen, previous, &sources, report)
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

    fn evaluate(target: &str, text: &str, sources: &Sources) -> Result<(), Error> {
        let expected = target
            .strip_suffix(".lean")
            .ok_or_else(|| Error::Invalid(target.into()))?;
        let lines = |text: &str| {
            text.split('\n')
                .take(7)
                .map(str::to_owned)
                .collect::<Vec<_>>()
        };
        let own_lines = lines(text);
        let gid = header(&own_lines);
        let address = gid.unwrap_or_default();
        let other_owner = address != expected
            && !address.is_empty()
            && sources.iter().any(|(path, source)| {
                if !path.starts_with("D5/")
                    || !path.ends_with(".lean")
                    || source
                        .split_once('\n')
                        .and_then(|(line, _)| line.strip_prefix("/- GID: "))
                        .map(str::trim)
                        != gid
                {
                    return false;
                }
                let peer = lines(source);
                let parsed = header(&peer);
                owns_gid(path != target, parsed == gid, parsed.is_some())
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

        const PATH: &str = "D5/S0/Carrier/Ring.lean";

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
                assert_eq!(evaluate(PATH, &text, &Sources::new()), Ok(()), "{text}");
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
                    matches!(evaluate(PATH, &text, &Sources::new()), Err(Error::Rejected(reason))
                    if reason.contains("canonical Lean header")),
                    "{text}"
                );
            }
        }

        #[test]
        fn only_a_unique_parseable_gid_can_trigger_the_path_diagnostic() {
            let wrong = HEADER.replace("Ring", "Other");
            let mut sources = Sources::new();
            assert_eq!(evaluate(PATH, &wrong, &sources), Err(Error::Rejected(
                "SL-012 D5/S0/Carrier/Ring.lean: GID 'D5/S0/Carrier/Other' does not match 'D5/S0/Carrier/Ring'".into()
            )));
            sources.insert("Reg/Other.lean".into(), wrong.clone());
            sources.insert(PATH.into(), wrong.clone());
            assert!(matches!(
                evaluate(PATH, &wrong, &sources),
                Err(Error::Rejected(_))
            ));
            let peer = "D5/S0/Carrier/Other.lean".to_string();
            sources.insert(peer.clone(), wrong.clone());
            assert_eq!(evaluate(PATH, &wrong, &sources), Ok(()));
            sources.insert(peer, wrong.replace("generality: G", "generality: Z"));
            assert!(matches!(
                evaluate(PATH, &wrong, &sources),
                Err(Error::Rejected(_))
            ));
            assert_eq!(
                evaluate(PATH, &HEADER.replace("Ring", "not-a-gid"), &sources),
                Ok(())
            );
        }
    }
}
