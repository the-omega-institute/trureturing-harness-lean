//! Report utility references and refutation inputs over managed snapshot text.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (previous < next && next <= 4)
))]
fn ordered(previous: u8, next: u8) -> bool {
    previous < next && next <= 4
}

#[cfg_attr(verus_keep_ghost, verus_spec(emit => ensures
    emit == (refutes && claim && result)
))]
fn obligation(refutes: bool, claim: bool, result: bool) -> bool {
    refutes && claim && result
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (forall|j:int| 0 <= j < digits@.len() ==>
        ('0' as u8) <= (#[trigger] digits@[j]) <= ('9' as u8))
))]
fn digits_only(digits: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=digits.len(),forall|j:int|0<=j<i==>('0' as u8)<=(#[trigger] digits@[j])<=('9' as u8),
        decreases digits.len()-i
    ))]
    while i < digits.len() {
        if digits[i] < ('0' as u8) || digits[i] > ('9' as u8) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::publication_policy::lowercase_hex;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };
    use unicode_general_category::{GeneralCategory, get_general_category};
    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    fn header(text: &str) -> Option<&str> {
        let mut lines = text.split('\n');
        let gid = lines.next()?.strip_prefix("/- GID: ")?;
        let generality = lines.next()?.strip_prefix("   generality: ")?;
        let b = lines.next()?.strip_prefix("   mirror-B: ")?;
        let e = lines.next()?.strip_prefix("   mirror-E: ")?;
        lines
            .next()?
            .strip_prefix("   anchors: [")?
            .strip_suffix(']')?;
        let utility = lines.next()?.strip_prefix("   utility: ")?;
        let (digest, _) = lines
            .next()?
            .strip_prefix("   digest: ")?
            .rsplit_once(" -/")?;
        (!gid.is_empty()
            && matches!(generality, "G" | "I" | "E")
            && !b.is_empty()
            && !e.is_empty()
            && !digest.trim().is_empty())
        .then_some(utility)
    }

    fn camel(name: &str) -> bool {
        name.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
            && name.bytes().all(|c| c.is_ascii_alphanumeric())
    }

    // The managed parser accepts letters within one UTF-16 code unit.
    fn letter(c: char) -> bool {
        use GeneralCategory::*;
        c.len_utf16() == 1
            && matches!(
                get_general_category(c),
                UppercaseLetter | LowercaseLetter | TitlecaseLetter | ModifierLetter | OtherLetter
            )
    }

    struct Gid<'a> {
        value: &'a str,
        stem: &'a str,
        selector: &'a str,
    }
    impl<'a> Gid<'a> {
        fn parse(value: &'a str) -> Option<Self> {
            let (stem, selector) = value.split_once('.')?;
            let parts: Vec<_> = stem.strip_prefix("D5/")?.split('/').collect();
            let (module, dirs) = parts.split_last()?;
            let (zone, buckets) = dirs.split_first()?;
            let valid = match *zone {
                "S0" | "S1" | "S2" | "S3" | "S4" => {
                    !buckets.is_empty()
                        && buckets.iter().all(|b| camel(b))
                        && buckets.windows(2).all(|w| w[0] != w[1])
                }
                "X_Assumptions" | "X_Certificates" | "X_Frontier" => buckets.is_empty(),
                _ => false,
            };
            if !valid
                || !camel(module)
                || selector.is_empty()
                || !selector
                    .chars()
                    .enumerate()
                    .all(|(i, c)| c == '_' || letter(c) || i > 0 && c.is_ascii_digit())
            {
                return None;
            }
            Some(Self {
                value,
                stem,
                selector,
            })
        }

        fn module(&self) -> String {
            self.stem.replace('/', ".")
        }
    }

    #[derive(Default)]
    struct Utility<'a> {
        // Keep declaration order and repetitions for the Inspector's traversal stack.
        references: Vec<&'a str>,
        refutes: bool,
        claim: Option<Gid<'a>>,
        result: Option<Gid<'a>>,
    }
    fn parse(text: &str) -> Option<Utility<'_>> {
        let mut fields = header(text)?.split("; ");
        let kind = fields.next()?.strip_prefix("kind=")?;
        if !matches!(
            kind,
            "bounded-enumeration" | "checker" | "numeric-reduction" | "certified-instance"
        ) {
            return None;
        }
        let (basis, target) = fields.next()?.strip_prefix("basis=")?.split_once('=')?;
        let mut utility = Utility {
            refutes: basis == "refutes",
            ..Utility::default()
        };
        match basis {
            "consumer" => {
                utility.references.push(Gid::parse(target)?.stem);
            }
            "refutes" | "terminal" => match target.split_once(':')? {
                ("gid", gid) => {
                    utility.references.push(Gid::parse(gid)?.stem);
                }
                ("atom", raw) if lowercase_hex(raw.as_bytes(), 64) => {}
                ("task", raw)
                    if raw.strip_prefix("D5-T").is_some_and(|digits| {
                        digits.len() == 4 && digits_only(digits.as_bytes())
                    }) => {}
                _ => return None,
            },
            _ => return None,
        }
        let mut previous = 0;
        for field in fields {
            let (name, raw) = field.split_once('=')?;
            let rank = match name {
                "instance" => 1,
                "premises" => 2,
                "result" => 3,
                "claim" => 4,
                _ => return None,
            };
            if !ordered(previous, rank) {
                return None;
            }
            previous = rank;
            if name == "premises" {
                for item in raw.split(',') {
                    utility.references.push(Gid::parse(item)?.stem);
                }
            } else {
                let gid = Gid::parse(raw)?;
                utility.references.push(gid.stem);
                match name {
                    "claim" => utility.claim = Some(gid),
                    "result" => utility.result = Some(gid),
                    _ => {}
                }
            }
        }
        Some(utility)
    }

    pub(crate) fn reference_stems(text: &str, root: bool) -> Vec<&str> {
        let Some(u) = parse(text) else {
            return Vec::new();
        };
        if root {
            return u.references;
        }
        if obligation(u.refutes, u.claim.is_some(), u.result.is_some()) {
            return u.claim.into_iter().map(|gid| gid.stem).collect();
        }
        Vec::new()
    }

    fn modules(stems: Vec<&str>) -> BTreeSet<String> {
        stems
            .into_iter()
            .map(|stem| stem.replace('/', "."))
            .collect()
    }

    pub(crate) fn references(text: &str, root: bool) -> BTreeSet<String> {
        modules(reference_stems(text, root))
    }

    pub(crate) fn read(files: BTreeMap<String, String>) -> Result<Value> {
        collect(files, false, false)
    }

    pub(crate) fn collect(
        files: BTreeMap<String, String>,
        inspector: bool,
        scope_only: bool,
    ) -> Result<Value> {
        let mut scopes = BTreeMap::new();
        let mut utilities = BTreeMap::new();
        for (path, text) in &files {
            if !(path == "Trureturing.lean" || path.starts_with("D5/") && path.ends_with(".lean")) {
                continue;
            }
            let Some(u) = parse(text) else { continue };
            if !u.references.is_empty() {
                scopes.insert(path, modules(u.references));
            }
            if scope_only || !obligation(u.refutes, u.claim.is_some(), u.result.is_some()) {
                continue;
            }
            let claim = u.claim.ok_or("missing claim")?;
            let result = u.result.ok_or("missing result")?;
            let source = format!("{}.lean", claim.stem);
            let bytes = files.get(&source).ok_or_else(|| {
                if inspector {
                    format!("Refutation claim source is absent: {source}.")
                } else {
                    format!("missing claim source: {source}")
                }
            })?;
            let digest = format!("sha256:{:x}", Sha256::digest(bytes.as_bytes()));
            utilities.insert(path,json!({"modulePath":path,"claimGid":claim.value,
                "claimModule":claim.module(),"claimSelector":claim.selector,
                "claimSourcePath":source,"claimSourceSha256":digest,
                "resultGid":result.value,"resultModule":result.module(),"resultSelector":result.selector}));
        }
        Ok(json!({"scope_inputs":scopes,"utilities":utilities}))
    }
    pub fn run(file: &OsStr) -> ExitCode {
        match fs::read(file)
            .map_err(Into::into)
            .and_then(|data| read(serde_json::from_slice(&data)?))
        {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("utility inputs: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
