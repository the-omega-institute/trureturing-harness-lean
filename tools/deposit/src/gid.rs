#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == ((ordinary && depth >= 3 && buckets && distinct)
        || (special && depth == 2))
))]
fn formal_scope(
    ordinary: bool,
    special: bool,
    depth: usize,
    buckets: bool,
    distinct: bool,
) -> bool {
    if depth == 2 {
        special
    } else {
        depth >= 3 && ordinary && buckets && distinct
    }
}

#[cfg(not(verus_keep_ghost))]
pub use syntax::{canonical, declaration_gid};

#[cfg(not(verus_keep_ghost))]
mod syntax {
    use unicode_general_category::{get_general_category, GeneralCategory::*};

    fn camel(s: &str) -> bool {
        s.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
            && s.bytes().all(|c| c.is_ascii_alphanumeric())
    }

    fn segment(s: &str) -> bool {
        !matches!(s, "" | "." | "..")
            && s.bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"_.-".contains(&c))
    }

    fn declaration(s: &str) -> bool {
        // The registered grammar operates on UTF-16 char units. Surrogate
        // pairs and combining marks are not letters in that grammar.
        !s.is_empty()
            && s.chars().enumerate().all(|(index, c)| {
                c == '_'
                    || (index != 0 && c.is_ascii_digit())
                    || (c.len_utf16() == 1
                        && matches!(
                            get_general_category(c),
                            LowercaseLetter
                                | UppercaseLetter
                                | TitlecaseLetter
                                | ModifierLetter
                                | OtherLetter
                        ))
            })
    }

    fn formal(parts: &[&str], allow_declaration: bool) -> bool {
        let [zone, middle @ .., last] = parts else {
            return false;
        };
        if !super::formal_scope(
            matches!(*zone, "S0" | "S1" | "S2" | "S3" | "S4"),
            matches!(*zone, "X_Assumptions" | "X_Certificates" | "X_Frontier"),
            parts.len(),
            middle.iter().all(|s| camel(s)),
            middle.windows(2).all(|pair| pair[0] != pair[1]),
        ) {
            return false;
        }
        match last.split_once('.') {
            None => camel(last),
            Some((module, name)) => allow_declaration && camel(module) && declaration(name),
        }
    }

    fn digits(s: &str, n: usize) -> bool {
        s.len() == n && s.bytes().all(|c| c.is_ascii_digit())
    }

    fn evidence(parts: &[&str], tag: &str) -> bool {
        if !tag.as_bytes().first().is_some_and(u8::is_ascii_lowercase)
            || !tag
                .bytes()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'-')
        {
            return false;
        }
        let Some((last, prefix)) = parts.split_last() else {
            return false;
        };
        let Some((module, selector)) = last.split_once('.') else {
            return false;
        };
        if selector.contains('.') || !segment(selector) {
            return false;
        }
        match prefix {
            ["experiments"] => module.strip_prefix("D5-X").is_some_and(|s| digits(s, 4)),
            ["kernels"] => camel(module),
            _ => {
                let mut coords = prefix.to_vec();
                coords.push(module);
                formal(&coords, false)
            }
        }
    }

    pub fn declaration_gid(s: &str) -> bool {
        s.strip_prefix("D5/").is_some_and(|tail| {
            tail.contains('.') && formal(&tail.split('/').collect::<Vec<_>>(), true)
        })
    }

    pub fn canonical(s: &str) -> bool {
        let (surface, tag) = match s.split_once("--") {
            Some((_, tag)) if tag.is_empty() || tag.contains("--") => return false,
            Some((surface, tag)) => (surface, Some(tag)),
            None => (s, None),
        };
        let Some(tail) = surface.strip_prefix("D5/") else {
            return false;
        };
        let parts: Vec<_> = tail.split('/').collect();
        match (parts.as_slice(), tag) {
            (["B", rest @ ..], None) => formal(rest, false),
            (["E", rest @ ..], Some(kind)) => evidence(rest, kind),
            (["C", date, name], None) => {
                let mut fields = date.split('-');
                segment(name)
                    && [4, 2, 2]
                        .into_iter()
                        .all(|n| fields.next().is_some_and(|s| digits(s, n)))
                    && fields.next().is_none()
            }
            (["L", name], None) => segment(name),
            (["L", bucket, name], None) => {
                camel(bucket) && !bucket.eq_ignore_ascii_case("Notes") && segment(name)
            }
            (["P", paper], None | Some("frozen")) => {
                paper.strip_prefix("D5-P").is_some_and(|s| digits(s, 3))
            }
            (rest, None) => formal(rest, true),
            _ => false,
        }
    }

    #[test]
    fn all_registered_planes_and_nested_formal_addresses() {
        for s in [
            "D5/S3/Outer/Inner/Third/Fourth/Proof",
            "D5/S3/Outer/Inner/Inner._value2",
            "D5/X_Certificates/Probe.\u{03b1}2",
            "D5/X_Assumptions/Prime",
            "D5/X_Frontier/Prime",
            "D5/B/S0/Carrier/Other",
            "D5/E/S0/Carrier/Ring.a--lean",
            "D5/E/experiments/D5-X0042.sample--trace-1",
            "D5/E/kernels/Prime.42--trace",
            "D5/C/2026-99-58/record.v2",
            "D5/L/Bucket/reference.1",
            "D5/L/note",
            "D5/P/D5-P123",
            "D5/P/D5-P123--frozen",
        ] {
            assert!(canonical(s), "{s}");
        }
        for s in [
            "D5/S0/Other",
            "D5/S1/X/X/Proof",
            "D5/S1/x/Y",
            "D5/S5/X/Y",
            "D5/X_Certificates/Bucket/Probe",
            "D5/S0/X/Y.1",
            "D5/S0/X/Y.\u{10400}",
            "D5/S0/X/Y.\u{0345}",
            "D5/S0/X/Y.foo.bar",
            "D5/B/S0/X/Y.z",
            "D5/E/kernels/Prime.a.b--kind",
            "D5/E/kernels/Prime.a--kind--more",
            "D5/E/experiments/D5-X01.a--trace",
            "D5/E/S0/X/Y.a--Kind",
            "D5/C/2026-1-01/x",
            "D5/L/Notes/reference",
            "D5/L/..",
            "D5/P/D5-P123--",
            "D5/P/D5-P12--frozen",
        ] {
            assert!(!canonical(s), "{s}");
        }
    }
}
