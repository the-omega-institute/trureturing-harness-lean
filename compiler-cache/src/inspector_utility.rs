//! Compatibility with the Inspector's lean-utility-input command.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(PartialEq, Eq))]
enum Mode {
    Obligations,
    Scope,
    WithScope,
    Modules,
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (targets || (empty && (mode == Mode::Obligations || mode == Mode::Scope)))
))]
fn accepted(mode: Mode, empty: bool, targets: bool) -> bool {
    targets || (empty && matches!(mode, Mode::Obligations | Mode::Scope))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::utility_inputs::runtime::collect;
    use crate::utility_workspace::runtime::{capture, selected};
    use serde_json::{Value, json};
    use std::{ffi::OsString, process::ExitCode};
    use unicode_general_category::{GeneralCategory, get_general_category};

    const USAGE: &str = "USAGE: StrataLint lean-utility-input [--scope] [--targets MODULES] | --modules --targets MODULES";
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn parse(args: &[OsString]) -> Option<(Mode, Option<&str>)> {
        let (mode, rest) = match args {
            [flag, rest @ ..] if flag == "--scope" => (Mode::Scope, rest),
            [flag, rest @ ..] if flag == "--with-scope" => (Mode::WithScope, rest),
            [flag, rest @ ..] if flag == "--modules" => (Mode::Modules, rest),
            _ => (Mode::Obligations, args),
        };
        let targets = match rest {
            [flag, names] if flag == "--targets" => Some(names.to_str()?),
            _ => None,
        };
        accepted(mode, rest.is_empty(), targets.is_some()).then_some((mode, targets))
    }

    // Modules use JsonSerializer defaults. The structured documents instead
    // use the relaxed encoder, sorted properties and spaces after separators.
    fn quote(text: &str, relaxed: bool) -> String {
        use GeneralCategory::*;
        let mut out = String::from("\"");
        for ch in text.chars() {
            let blocked = matches!(
                get_general_category(ch),
                Control
                    | PrivateUse
                    | Unassigned
                    | LineSeparator
                    | ParagraphSeparator
                    | SpaceSeparator
            ) && ch != ' ';
            match ch {
                '\\' => out.push_str("\\\\"),
                '"' if relaxed => out.push_str("\\\""),
                '\t' => out.push_str("\\t"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\u{8}' => out.push_str("\\b"),
                '\u{c}' => out.push_str("\\f"),
                _ if blocked
                    || ch.len_utf16() > 1
                    || !relaxed
                        && (!ch.is_ascii()
                            || matches!(ch, '"' | '<' | '>' | '&' | '\'' | '+' | '\x60')) =>
                {
                    for word in ch.encode_utf16(&mut [0; 2]) {
                        out.push_str(&format!("\\u{word:04X}"));
                    }
                }
                _ => out.push(ch),
            }
        }
        out.push('"');
        out
    }

    fn document(value: &Value) -> String {
        match value {
            Value::String(s) => quote(s, true),
            Value::Array(items) => format!(
                "[{}]",
                items.iter().map(document).collect::<Vec<_>>().join(", ")
            ),
            Value::Object(fields) => {
                let mut entries: Vec<_> = fields.iter().collect();
                entries.sort_by_key(|(key, _)| *key);
                format!(
                    "{{{}}}",
                    entries
                        .into_iter()
                        .map(|(key, value)| format!("{}: {}", quote(key, true), document(value)))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
            _ => unreachable!("utility values contain only strings, lists and objects"),
        }
    }

    pub(crate) fn obligations() -> Result<String> {
        inspect(Mode::Obligations, None)
    }

    fn inspect(mode: Mode, targets: Option<&str>) -> Result<String> {
        let files = if let Some(names) = targets {
            let (files, modules) = selected(names, true)?;
            if mode == Mode::Modules {
                return Ok(format!(
                    "[{}]",
                    modules
                        .iter()
                        .map(|s| quote(s, false))
                        .collect::<Vec<_>>()
                        .join(",")
                ));
            }
            files
        } else {
            capture(false, true)?
        };
        let records = collect(files, true, mode == Mode::Scope)?;
        Ok(render(mode, &records))
    }

    fn render(mode: Mode, records: &Value) -> String {
        let mut result = String::new();
        for key in ["utilities", "scope_inputs"] {
            if (key == "utilities" && mode == Mode::Scope)
                || (key == "scope_inputs" && mode == Mode::Obligations)
            {
                continue;
            }
            let mut items: Vec<_> = records[key]
                .as_object()
                .expect("internal utility map")
                .iter()
                .collect();
            items.sort_by(|(a, _), (b, _)| a.encode_utf16().cmp(b.encode_utf16()));
            let mut rows = Vec::new();
            for (path, value) in items {
                if key == "scope_inputs" {
                    let mut inputs = value.as_array().expect("internal input list").clone();
                    inputs.sort_by(|a, b| {
                        a.as_str()
                            .unwrap()
                            .encode_utf16()
                            .cmp(b.as_str().unwrap().encode_utf16())
                    });
                    rows.push(json!({"modulePath":path, "inputModules":inputs}));
                } else {
                    rows.push(value.clone());
                }
            }
            result.push_str(&document(&Value::Array(rows)));
            result.push('\n');
        }
        result
    }

    pub(crate) fn diagnostic(error: &(dyn std::error::Error + 'static)) {
        if error.is::<crate::inspector_release::ProducerFailure>() {
            eprintln!("LEAN_PRODUCER_FAILED {error}");
        } else {
            eprintln!("LEAN_UTILITY_INPUT_INVALID {error}");
        }
    }

    pub(crate) fn run(args: &[OsString]) -> ExitCode {
        let Some((mode, targets)) = parse(args) else {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        };
        match inspect(mode, targets) {
            Ok(text) => {
                print!("{text}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                diagnostic(e.as_ref());
                ExitCode::from(2)
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn inspector_preserves_claim_bytes_and_the_two_document_contract() -> Result<()> {
            let mut files = std::collections::BTreeMap::<String, String>::from([
                ("D5/S0/Foo/Alpha.lean".into(), "/- GID: D5/S0/Foo/Alpha\n   generality: G\n   mirror-B: b\n   mirror-E: e\n   anchors: []\n   utility: kind=checker; basis=refutes=task:D5-T0055; premises=D5/S0/Foo/More.b,D5/S0/Foo/Claim.x,D5/S0/Foo/Claim.y; result=D5/S0/Foo/Alpha.\u{53cd}\u{4f8b}; claim=D5/S0/Foo/Claim.\u{547d}\u{9898}\n   digest: bound -/\nimport Reg.Entry\nimport Mathlib\n".into()),
                ("D5/S0/Foo/Consumer.lean".into(), "/- GID: D5/S0/Foo/Consumer\n   generality: G\n   mirror-B: b\n   mirror-E: e\n   anchors: []\n   utility: kind=checker; basis=consumer=D5/S0/Foo/More.x\n   digest: bound -/\n".into()),
                ("D5/S0/Foo/Claim.lean".into(), "-- \u{4e2d}\u{6587}\u{539f}\u{6587}\r\ntheorem \u{547d}\u{9898} : True := trivial\r\n".into()),
            ]);
            let records = collect(files.clone(), true, false)?;
            let expected = "[{\"claimGid\": \"D5/S0/Foo/Claim.\u{547d}\u{9898}\", \"claimModule\": \"D5.S0.Foo.Claim\", \"claimSelector\": \"\u{547d}\u{9898}\", \"claimSourcePath\": \"D5/S0/Foo/Claim.lean\", \"claimSourceSha256\": \"sha256:2ba723e76c2da08ac3719c3d7652faa44293deaa5dc4c3ec66691af7e0c0f3ad\", \"modulePath\": \"D5/S0/Foo/Alpha.lean\", \"resultGid\": \"D5/S0/Foo/Alpha.\u{53cd}\u{4f8b}\", \"resultModule\": \"D5.S0.Foo.Alpha\", \"resultSelector\": \"\u{53cd}\u{4f8b}\"}]\n[{\"inputModules\": [\"D5.S0.Foo.Alpha\", \"D5.S0.Foo.Claim\", \"D5.S0.Foo.More\"], \"modulePath\": \"D5/S0/Foo/Alpha.lean\"}, {\"inputModules\": [\"D5.S0.Foo.More\"], \"modulePath\": \"D5/S0/Foo/Consumer.lean\"}]\n";
            assert_eq!(render(Mode::WithScope, &records), expected);
            files.remove("D5/S0/Foo/Claim.lean");
            let references_only = collect(files.clone(), true, true)?;
            assert_eq!(
                render(Mode::Scope, &references_only),
                expected.split_once('\n').unwrap().1
            );
            assert_eq!(
                collect(files, true, false).unwrap_err().to_string(),
                "Refutation claim source is absent: D5/S0/Foo/Claim.lean."
            );
            Ok(())
        }

        #[test]
        fn targets_are_mandatory_only_for_modules_and_combined_output() {
            for (mode, allowed) in [
                ("--scope", true),
                ("--modules", false),
                ("--with-scope", false),
            ] {
                assert_eq!(parse(&[mode.into()]).is_some(), allowed);
                assert!(parse(&[mode.into(), "--targets".into(), "A B".into()]).is_some());
                assert!(parse(&[mode.into(), "--targets".into()]).is_none());
            }
            assert!(parse(&[]).is_some());
            assert!(parse(&["--targets".into(), "".into()]).is_some());
            assert!(parse(&["--other".into()]).is_none());
        }

        #[test]
        fn documents_are_ordinal_and_modules_use_ascii_escapes() {
            let data = json!({"scope_inputs":{"Z.lean":["Z","A"]},"utilities":{}});
            assert_eq!(
                render(Mode::WithScope, &data),
                "[]\n[{\"inputModules\": [\"A\", \"Z\"], \"modulePath\": \"Z.lean\"}]\n"
            );
            assert_eq!(quote("a+\u{4e2d}", false), "\"a\\u002B\\u4E2D\"");
            assert_eq!(quote("a+\u{4e2d}", true), "\"a+\u{4e2d}\"");
        }
    }
}
