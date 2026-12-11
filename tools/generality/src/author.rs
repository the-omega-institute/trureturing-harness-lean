#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed ==
    ((65 <= byte && byte <= 90) || (97 <= byte && byte <= 122)
     || (48 <= byte && byte <= 57) || byte == 95 || byte == 46)))]
pub fn module_byte(byte: u8) -> bool {
    // ASCII letters, digits, underscore and period in a D5 import.
    (65 <= byte && byte <= 90)
        || (97 <= byte && byte <= 122)
        || (48 <= byte && byte <= 57)
        || byte == 95
        || byte == 46
}

#[cfg(not(verus_keep_ghost))]
pub use native::run;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::policy;

    use std::collections::{HashSet, VecDeque};
    use std::env;
    use std::ffi::OsString;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::ExitCode;

    fn generality(contents: &[u8]) -> u8 {
        const FIELD: &[u8] = b"generality:";
        for line in contents.split(|&byte| byte == b'\n').take(20) {
            for (offset, word) in line.windows(FIELD.len()).enumerate() {
                if !word.eq_ignore_ascii_case(FIELD) {
                    continue;
                }
                let rest = &line[offset + FIELD.len()..];
                let spaces = rest
                    .iter()
                    .take_while(|byte| byte.is_ascii_whitespace() || **byte == 0x0b)
                    .count();
                if let Some(&mark) = rest.get(spaces) {
                    if matches!(mark.to_ascii_uppercase(), b'G' | b'I' | b'E') {
                        // The old header extractor returned the whole field when adjacent to its mark.
                        return if spaces > 0 { mark } else { 0 };
                    }
                }
            }
        }
        0
    }

    fn imported_path(line: &[u8]) -> Option<PathBuf> {
        let rest = line.strip_prefix(b"import D5.")?;
        let length = rest
            .iter()
            .take_while(|byte| super::module_byte(**byte))
            .count();
        if length == 0 {
            return None;
        }
        let name = std::str::from_utf8(&rest[..length]).expect("ASCII module segment");
        Some(PathBuf::from(format!("D5/{}.lean", name.replace('.', "/"))))
    }

    fn report(entry: &Path) {
        if generality(&fs::read(entry).unwrap_or_default()) != b'G' {
            println!("SL010_OK (not a G artifact)");
            return;
        }
        let mut queue = VecDeque::from([entry.to_owned()]);
        let mut seen = HashSet::new();
        let mut count = 0;
        while let Some(path) = queue.pop_front() {
            if !seen.insert(path.clone()) {
                continue;
            }
            let source = fs::read(path).unwrap_or_default();
            for target in source
                .split(|&byte| byte == b'\n')
                .filter_map(imported_path)
            {
                if !target.is_file() {
                    continue;
                }
                let mark = generality(&fs::read(&target).unwrap_or_default());
                if policy::instance_or_extremal(mark) {
                    if policy::show_detail(count) {
                        println!(
                            "VIOLATION: -> {} (generality={})",
                            target.display(),
                            char::from(mark)
                        );
                    }
                    count += 1;
                }
                queue.push_back(target);
            }
        }
        if count == 0 {
            println!("SL010_OK");
        } else {
            println!("SL010_VIOLATION count={count}");
        }
    }

    pub fn run() -> ExitCode {
        let mut args = env::args_os().skip(1);
        let present = |argument: &OsString| !argument.is_empty();
        let Some(repo) = args.next().filter(present) else {
            eprintln!("usage: sl010_check.sh REPO LEAN_FILE");
            return ExitCode::FAILURE;
        };
        let Some(entry) = args.next().filter(present) else {
            eprintln!("LEAN_FILE is required");
            return ExitCode::FAILURE;
        };
        if let Err(error) = env::set_current_dir(&repo) {
            eprintln!("{}: {error}", Path::new(&repo).display());
            return ExitCode::FAILURE;
        }
        report(Path::new(&entry));
        ExitCode::SUCCESS
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn author_header_and_import_spelling() {
            let suite = crate::command_suite();
            for (label, expected) in [("CLEAN_HEADER", b'G'), ("ADJACENT_HEADER", 0)] {
                let prefix = format!("{label} = \"");
                let header = suite
                    .lines()
                    .find_map(|line| line.strip_prefix(&prefix))
                    .and_then(|value| value.strip_suffix('"'))
                    .expect("missing command fixture");
                assert_eq!(generality(header.as_bytes()), expected);
            }
            assert_eq!(generality(b"-- Generality: E\n"), b'E');
            assert_eq!(generality(b"-- generality:I\n"), 0);
            assert_eq!(
                imported_path(b"import D5.One.Two -- more"),
                Some(PathBuf::from("D5/One/Two.lean"))
            );
            assert_eq!(imported_path(b" import D5.One"), None);
        }

        #[test]
        fn findings_include_both_specializations_and_limit_details() {
            for value in u8::MIN..=u8::MAX {
                assert_eq!(
                    policy::instance_or_extremal(value),
                    [b'I', b'E'].contains(&value)
                );
            }
            assert!(policy::show_detail(4));
            assert!(!policy::show_detail(5));
            assert!(!policy::show_detail(usize::MAX));
        }
    }
}
