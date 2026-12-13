//! Git-backed utility inputs for the report publication planner.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(take => ensures
    take == (managed || (scoped && registration))
))]
fn included(managed: bool, registration: bool, scoped: bool) -> bool {
    managed || (scoped && registration)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (present || (!owned && !reference))
))]
fn resolved(present: bool, owned: bool, reference: bool) -> bool {
    present || (!owned && !reference)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && unmerged == false && duplicate == false)
))]
fn index_entry(regular: bool, unmerged: bool, duplicate: bool) -> bool {
    regular && !unmerged && !duplicate
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::{
        report_selection::runtime::directory,
        utility_inputs::runtime::{read, references},
    };
    use rustix::{
        fs::{self, AtFlags, FileType, Mode, OFlags},
        io::Errno,
    };
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsString,
        fs::File,
        io::Read,
        process::{Command, ExitCode},
    };
    use unicode_general_category::{GeneralCategory::*, get_general_category};
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Sources = BTreeMap<String, String>;

    fn inventory(scoped: bool) -> Result<BTreeSet<String>> {
        let prefix = Command::new("git")
            .args(["rev-parse", "--show-prefix"])
            .output()?;
        if !prefix.status.success() || prefix.stdout != b"\n" {
            return Err("report workspace requires the Git checkout root".into());
        }
        let mut paths = BTreeSet::new();
        for tracked in [true, false] {
            let mut git = Command::new("git");
            git.args(["--no-optional-locks", "ls-files", "-z", "--full-name"]);
            if tracked {
                git.arg("--stage");
            } else {
                git.args(["--others", "--exclude-standard"]);
            }
            git.args(["--", "D5", "Trureturing.lean", ":(glob)Meta/*"]);
            if scoped {
                git.arg("Reg");
            }
            let output = git.output()?;
            if !output.status.success() {
                return Err(String::from_utf8_lossy(&output.stderr).into_owned().into());
            }
            for row in std::str::from_utf8(&output.stdout)?.split_terminator('\0') {
                let path = if tracked {
                    let (meta, path) = row.split_once('\t').ok_or("invalid Git entry")?;
                    let mut fields = meta.split(' ');
                    let regular = matches!(fields.next(), Some("100644" | "100755"));
                    if !index_entry(regular, fields.nth(1) != Some("0"), paths.contains(path)) {
                        return Err(format!("unsupported index entry: {path}").into());
                    }
                    path
                } else {
                    row
                };
                if path.contains('\\')
                    || path.chars().any(char::is_control)
                    || path.split('/').any(|s| matches!(s, "" | "." | ".."))
                {
                    return Err("invalid Git path".into());
                }
                paths.insert(path.to_owned());
            }
        }
        Ok(paths)
    }

    fn capture(scoped: bool) -> Result<Sources> {
        let root = File::open(".")?;
        let mut files = Sources::new();
        let mut seen = BTreeSet::new();
        let mut last = None;
        for path in inventory(scoped)? {
            let (prefix, base) = path.rsplit_once('/').unwrap_or(("", &path));
            if last
                .as_ref()
                .is_none_or(|(p, _): &(String, Option<File>)| p != prefix)
            {
                last = Some((prefix.to_owned(), directory(&root, prefix)?));
            }
            let Some((_, Some(dir))) = &last else {
                continue;
            };
            let stat = match fs::statat(dir, base, AtFlags::SYMLINK_NOFOLLOW) {
                Err(Errno::NOENT) => continue,
                other => other?,
            };
            if FileType::from_raw_mode(stat.st_mode) != FileType::RegularFile
                || !seen.insert(path.to_uppercase())
            {
                return Err(format!("unsafe or duplicate workspace path: {path}").into());
            }
            let managed =
                path == "Trureturing.lean" || path.starts_with("D5/") && path.ends_with(".lean");
            let take = included(
                managed,
                path.starts_with("Reg/") && path.ends_with(".lean"),
                scoped,
            );
            let policy =
                prefix == "Meta" && base.starts_with("FILEMAP.") && base.ends_with(".toml");
            if !take && !policy {
                continue;
            }
            let mut file = File::from(fs::openat(
                dir,
                base,
                OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
                Mode::empty(),
            )?);
            if !file.metadata()?.is_file() {
                return Err("invalid workspace source".into());
            }
            let mut text = String::new();
            file.read_to_string(&mut text)?;
            if take {
                files.insert(path, text);
            }
        }
        Ok(files)
    }

    fn start(c: char) -> bool {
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

    fn imports(mut src: &str) -> Result<BTreeSet<String>> {
        let mut names = BTreeSet::new();
        let mut word = token(&mut src)?;
        for prefix in ["module", "prelude"] {
            if word == prefix {
                word = token(&mut src)?
            }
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
            names.insert(unquote(word));
            word = token(&mut src)?;
        }
    }

    pub(crate) fn workspace(args: &[OsString]) -> Result<Value> {
        let targets = match args {
            [] => return read(capture(false)?),
            [flag, names] if flag == "--targets" => names.to_str().ok_or("invalid targets")?,
            _ => return Err("usage: report-utility-workspace [--targets MODULES]".into()),
        };
        let roots: BTreeSet<_> = targets.split_whitespace().collect();
        if roots.is_empty() {
            return Err("no targets".into());
        }
        let mut files = capture(true)?;
        let mut paths = BTreeMap::new();
        for path in files.keys() {
            let module = path
                .strip_suffix(".lean")
                .ok_or("invalid module path")?
                .replace('/', ".");
            if paths.insert(module, path).is_some() {
                return Err("duplicate module".into());
            }
        }
        let mut pending = Vec::new();
        for &name in &roots {
            let path = paths
                .get(name)
                .ok_or_else(|| format!("missing target {name}"))?;
            if **path != format!("{}.lean", name.replace('.', "/")) {
                return Err("invalid target".into());
            }
            pending.push(name.to_owned());
        }
        let mut seen = BTreeSet::new();
        while let Some(name) = pending.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let path = paths[&name];
            let text = &files[path];
            let refs = references(text, roots.contains(name.as_str()));
            for (dep, reference) in imports(text)?
                .into_iter()
                .map(|s| (s, false))
                .chain(refs.into_iter().map(|s| (s, true)))
            {
                let owned =
                    dep == "Trureturing" || dep.starts_with("D5.") || dep.starts_with("Reg.");
                let present = paths.contains_key(&dep);
                if !resolved(present, owned, reference) {
                    return Err(format!("missing dependency {dep} of {name}").into());
                }
                if present {
                    pending.push(dep)
                }
            }
        }
        drop(paths);
        files.retain(|path, _| {
            seen.contains(&path.strip_suffix(".lean").unwrap().replace('/', "."))
        });
        let mut result = read(files)?;
        let mut modules: Vec<_> = seen.into_iter().collect();
        modules.sort_by(|a, b| a.encode_utf16().cmp(b.encode_utf16()));
        result["modules"] = json!(modules);
        Ok(result)
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match workspace(args) {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("utility workspace: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
