//! Source header imports shared by compilation and Golden report selection.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (present || (!owned && !reference))
))]
pub fn resolved(present: bool, owned: bool, reference: bool) -> bool {
    present || (!owned && !reference)
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::{imports, report_imports};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use std::collections::BTreeSet;
    use unicode_general_category::get_general_category;
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn start(c: char) -> bool {
        use unicode_general_category::GeneralCategory::*;
        c == '_'
            || matches!(
                get_general_category(c),
                UppercaseLetter
                    | LowercaseLetter
                    | TitlecaseLetter
                    | ModifierLetter
                    | OtherLetter
                    | LetterNumber
            )
    }
    fn part(c: char) -> bool {
        use unicode_general_category::GeneralCategory::*;
        start(c)
            || c == '\''
            || matches!(
                get_general_category(c),
                DecimalNumber | NonspacingMark | SpacingMark | OtherNumber
            )
    }

    // Stop after the first non-header command. Later quotations are not imports.
    fn token<'a>(src: &mut &'a str) -> Result<&'a str> {
        loop {
            *src = src.trim_start();
            if src.starts_with("--") {
                *src = src.split_once('\n').map_or("", |(_, rest)| rest);
            } else if let Some(rest) = src.strip_prefix("/-") {
                let mut depth = 1;
                *src = rest;
                while depth != 0 {
                    if let Some(tail) = src.strip_prefix("/-") {
                        depth += 1;
                        *src = tail;
                    } else if let Some(tail) = src.strip_prefix("-/") {
                        depth -= 1;
                        *src = tail;
                    } else {
                        *src = src
                            .get(src.chars().next().ok_or("unterminated comment")?.len_utf8()..)
                            .unwrap();
                    }
                }
            } else {
                break;
            }
        }
        let input = *src;
        let Some(first) = input.chars().next() else {
            return Ok("");
        };
        if first == '"' {
            let mut escaped = false;
            for (i, c) in input.char_indices().skip(1) {
                if c == '"' && !escaped {
                    *src = &input[i + 1..];
                    return Ok(&input[..i + 1]);
                }
                escaped = !escaped && c == '\\';
            }
            return Err("unterminated string".into());
        }
        if matches!(first, ')' | '}' | ']') {
            return Err("unbalanced header".into());
        }
        if first != '\u{ab}' && !start(first) {
            *src = &input[first.len_utf8()..];
        } else {
            while let Some(c) = src.chars().next() {
                if c == '\u{ab}' {
                    *src = src.split_once('\u{bb}').ok_or("unterminated identifier")?.1;
                } else if part(c) || matches!(c, '.' | '?' | '!') {
                    *src = &src[c.len_utf8()..];
                } else {
                    break;
                }
            }
        }
        Ok(&input[..input.len() - src.len()])
    }

    fn unquote(mut s: &str) -> String {
        let mut result = String::new();
        while let Some((before, tail)) = s.split_once('\u{ab}') {
            let Some((segment, after)) = tail.split_once('\u{bb}') else {
                break;
            };
            result.push_str(before);
            if segment.starts_with(start) && segment.chars().all(part) {
                result.push_str(segment)
            } else {
                result.push('\u{ab}');
                result.push_str(segment);
                result.push('\u{bb}');
            }
            s = after;
        }
        result.push_str(s);
        result
    }

    pub fn imports(src: &str) -> Result<Vec<String>> {
        parse(src, false)
    }

    pub fn report_imports(src: &str) -> Result<Vec<String>> {
        parse(src, true)
    }

    fn parse(mut src: &str, implicit_init: bool) -> Result<Vec<String>> {
        let mut names = Vec::new();
        let mut seen = BTreeSet::new();
        let mut word = token(&mut src)?;
        if word == "module" {
            word = token(&mut src)?;
        }
        if word == "prelude" {
            word = token(&mut src)?;
        } else if implicit_init {
            seen.insert(String::from("Init"));
            names.push(String::from("Init"));
        }
        loop {
            for modifier in ["public", "meta"] {
                if word == modifier {
                    word = token(&mut src)?
                }
            }
            if word != "import" {
                return Ok(names);
            }
            word = token(&mut src)?;
            if word == "all" {
                word = token(&mut src)?
            }
            if !word.starts_with(start) && !word.starts_with('\u{ab}') {
                return Err("expected import name".into());
            }
            let name = unquote(word);
            if seen.insert(name.clone()) {
                names.push(name);
            }
            word = token(&mut src)?;
        }
    }
}
