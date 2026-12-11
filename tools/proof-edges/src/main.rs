#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod policy;

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn kernel_query() -> &'static str {
    include_str!("proof-edges.lean")
}

#[cfg(not(verus_keep_ghost))]
mod extractor {
    use super::policy;
    use regex::Regex;
    use serde::Serialize;
    use serde_json::{json, ser::PrettyFormatter, Map, Serializer, Value};
    use std::env;
    use std::ffi::OsString;
    use std::fs::{self, File};
    use std::io::{self, BufRead, BufReader, Write};
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitStatus};
    use tempfile::{Builder, NamedTempFile};

    use super::kernel_query;
    const SOURCE: &str =
        "kernel environment (Expr.getUsedConstants on value+type, aux constants expanded)";
    type Failure = (i32, String);
    fn file_error(e: impl std::fmt::Display) -> Failure {
        (1, e.to_string())
    }

    // Quote individual Lean name components so a module argument stays data. Already
    // quoted components can contain dots and spaces. Never use the name as a path.
    fn lean_name(module: &str) -> Option<String> {
        let mut chars = module.chars().peekable();
        let mut components = Vec::new();
        loop {
            let quoted = chars.next_if_eq(&'«').is_some();
            let mut part = String::new();
            while let Some(&c) = chars.peek() {
                if quoted && c == '»' || !quoted && c == '.' {
                    break;
                }
                if c.is_control() || matches!(c, '«' | '»') {
                    return None;
                }
                part.push(c);
                chars.next();
            }
            if part.is_empty() || quoted && chars.next() != Some('»') {
                return None;
            }
            components.push(format!("«{part}»"));
            match chars.next() {
                None => break,
                Some('.') => (),
                _ => return None,
            }
        }
        Some(components.join("."))
    }

    fn csv(text: &str) -> Vec<&str> {
        text.split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .collect()
    }

    struct Report {
        value: Value,
        rows: usize,
        public: usize,
    }

    fn parse(module: &str, input: impl BufRead, completed: bool) -> io::Result<Option<Report>> {
        let (mut edges, mut kinds, mut numeric, mut axioms, mut external) =
            (Map::new(), Map::new(), Map::new(), Map::new(), Map::new());
        edges.insert("direction".into(), json!("consumer->prerequisite"));
        let pattern = Regex::new(
            r"EDGE (.+?) :: (\w+) :: (.*?) :: NUM=(true|false) :: AX=(.*?) :: EXT=(.*)$",
        )
        .expect("kernel record pattern");
        let mut malformed = false;
        for line in input.lines() {
            let line = line?;
            let Some(matches) = pattern.captures(&line) else {
                malformed |= line.contains("EDGE ");
                continue;
            };
            let (_, [name, kind, deps, num, ax, ext]) = matches.extract();
            edges.insert(name.into(), json!(csv(deps)));
            kinds.insert(name.into(), json!(kind));
            numeric.insert(name.into(), json!(num == "true"));
            axioms.insert(name.into(), json!(csv(ax)));
            external.insert(name.into(), json!(csv(ext)));
        }
        let rows = kinds.len();
        if !policy::publish(completed, rows, malformed) {
            return Ok(None);
        }
        let declarations: Vec<_> = kinds
            .iter()
            .filter(|(name, _)| {
                !name
                    .as_bytes()
                    .windows(b"(private)".len())
                    .any(policy::private_marker)
            })
            .map(|(name, kind)| json!({"name":name,"kind":kind}))
            .collect();
        let public = declarations.len();
        Ok(Some(Report {
            rows,
            public,
            value: json!({
                "module":module,"source":SOURCE,"direction":"consumer -> prerequisite",
                "edges":edges,"kinds":kinds,"numeric_certificate":numeric,"axioms":axioms,
                "external_deps":external,"public_declarations":declarations
            }),
        }))
    }

    fn output(path: &Path, report: &Value) -> Result<(), Failure> {
        let mut temp = NamedTempFile::new_in(
            path.parent()
                .ok_or_else(|| file_error("missing output file name"))?,
        )
        .map_err(file_error)?;
        let mut encoder =
            Serializer::with_formatter(temp.as_file_mut(), PrettyFormatter::with_indent(b" "));
        report.serialize(&mut encoder).map_err(file_error)?;
        temp.flush().map_err(file_error)?;
        temp.persist(path).map_err(file_error)?;
        Ok(())
    }

    pub fn run(args: Vec<OsString>) -> Result<(), Failure> {
        let work = env::var_os("WORK")
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| env::temp_dir().join("deposit-evidence"));
        extract(args, &work, |command, _| command.status())
    }

    fn extract(
        args: Vec<OsString>,
        work: &Path,
        execute: impl FnOnce(&mut Command, &mut File) -> io::Result<ExitStatus>,
    ) -> Result<(), Failure> {
        let [tree, module, target] = args.as_slice() else {
            return Err((
                1,
                "usage: trureturing-proof-edges WORKTREE MODULE OUT_JSON".into(),
            ));
        };
        let tree = Path::new(tree)
            .canonicalize()
            .map_err(|_| (3, "no-worktree".into()))?;
        if !tree.is_dir() {
            return Err((3, "no-worktree".into()));
        }
        if !tree.join(".lake/build").is_dir() {
            return Err((3, "cold tree (no .lake/build)".into()));
        }
        let module = module
            .to_str()
            .ok_or_else(|| file_error("invalid module name"))?;
        let name = lean_name(module).ok_or_else(|| file_error("invalid module name"))?;
        let target = tree.join(target);
        let work = tree.join(work);
        fs::create_dir_all(&work).map_err(file_error)?;
        let scratch = Builder::new()
            .prefix("proof-edges-")
            .tempdir_in(work)
            .map_err(file_error)?
            .keep();
        let query = scratch.join("proof-edges.lean");
        let log = scratch.join("proof-edges.log");
        let (prefix, rest) = kernel_query()
            .split_once("__IMPORT__")
            .expect("query import");
        let (middle, suffix) = rest.split_once("__MODULE__").expect("query module");
        fs::write(&query, format!("{prefix}{name}{middle}{name}{suffix}")).map_err(file_error)?;
        let mut diagnostic = File::create(&log).map_err(file_error)?;
        let mut command = Command::new("lake");
        command
            .current_dir(&tree)
            .args(["env", "lean"])
            .arg(&query)
            .stdout(diagnostic.try_clone().map_err(file_error)?)
            .stderr(diagnostic.try_clone().map_err(file_error)?);
        let result = execute(&mut command, &mut diagnostic);
        let rc = match result {
            Ok(s) => s.code().unwrap_or_else(|| 128 + s.signal().unwrap_or(0)),
            Err(e) => {
                writeln!(diagnostic, "lake error: {e}").map_err(file_error)?;
                if e.kind() == io::ErrorKind::NotFound {
                    127
                } else {
                    126
                }
            }
        };
        let report = parse(
            module,
            BufReader::new(File::open(&log).map_err(file_error)?),
            rc == 0,
        )
        .map_err(file_error)?;
        let Some(report) = report else {
            let lines = BufReader::new(File::open(&log).map_err(file_error)?);
            let mut reason = format!(
                "lean rc={rc} (incomplete EDGE evidence); log={}",
                log.display()
            );
            let mut shown = 0;
            for (i, line) in lines.lines().enumerate() {
                let line = line.map_err(file_error)?;
                if line.contains("error") {
                    reason.push_str(&format!("\n{}:{line}", i + 1));
                    shown += 1;
                    if shown == 3 {
                        break;
                    }
                }
            }
            return Err((4, reason));
        };
        output(&target, &report.value)?;
        println!(
            "EDGES_OK edges={} kernel_nonauxiliary_constants={}",
            report.rows, report.public
        );
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn author_kernel_logs() {
            use sha2::{Digest, Sha256};
            let cases = [
                (
                    "D5.S3.StatisticalMechanics.PolettiniPinnedTreeSpanRefutation",
                    include_bytes!("../fixtures/polettini.txt").as_slice(),
                    "681d0719e42d3dd8ddd2fd7da325228769da6837620b90092146646de5b33b96",
                ),
                (
                    "D5.S3.HomologicalAlgebra.KnutsonFiniteSubindexRefutation",
                    include_bytes!("../fixtures/knutson.txt").as_slice(),
                    "9774b870402fcf2546799b4a68dd33ee920b31e3c6ee6c0f6fdac0b55ac741fc",
                ),
            ];
            let tmp = tempfile::tempdir().unwrap();
            let tree = tmp.path().canonicalize().unwrap();
            let target = tree.join("evidence.json");
            let work = tree.join("research scratch");
            for (module, record, sha) in cases {
                let args = vec![
                    tree.clone().into_os_string(),
                    module.into(),
                    target.clone().into_os_string(),
                ];
                if !tree.join(".lake/build").exists() {
                    assert_eq!(
                        extract(args.clone(), &work, |_, _| panic!("cold tree called Lake"))
                            .unwrap_err()
                            .0,
                        3
                    );
                    fs::create_dir_all(tree.join(".lake/build")).unwrap();
                }
                let mut queries = Vec::new();
                for rc in [0, 17] {
                    let result = extract(args.clone(), &work, |cmd, log| {
                        assert_eq!(cmd.get_program(), "lake");
                        assert_eq!(cmd.get_current_dir(), Some(tree.as_path()));
                        let args: Vec<_> = cmd.get_args().collect();
                        assert_eq!(args.len(), 3);
                        assert_eq!(args[0], "env");
                        assert_eq!(args[1], "lean");
                        let query = PathBuf::from(args[2]);
                        assert!(query.starts_with(&work));
                        assert!(fs::read_to_string(&query)?
                            .starts_with(&format!("import {}\n", lean_name(module).unwrap())));
                        queries.push(query);
                        log.write_all(record)?;
                        Ok(ExitStatus::from_raw(rc << 8))
                    });
                    if rc == 0 {
                        result.unwrap();
                    } else {
                        assert_eq!(result.unwrap_err().0, 4);
                    }
                    assert_eq!(
                        format!("{:x}", Sha256::digest(fs::read(&target).unwrap())),
                        sha
                    );
                }
                assert_ne!(queries[0], queries[1]);
            }
        }
        #[test]
        fn kernel_rows_and_refusals() {
            let data = "info: EDGE β :: theorem :: γ (private) :: NUM=true :: AX=Classical.choice :: EXT=D5.Other:Ω\nEDGE γ (private) :: def ::  :: NUM=false :: AX= :: EXT=\n";
            let r = parse("D5.Real", data.as_bytes(), true).unwrap().unwrap();
            assert_eq!((r.rows, r.public), (2, 1));
            assert_eq!(r.value["edges"]["β"], json!(["γ (private)"]));
            assert_eq!(
                r.value["public_declarations"],
                json!([{"name":"β","kind":"theorem"}])
            );
            assert_eq!(r.value["numeric_certificate"]["β"], true);
            assert_eq!(r.value["external_deps"]["β"], json!(["D5.Other:Ω"]));
            assert_eq!(r.value["axioms"]["β"], json!(["Classical.choice"]));
            for (log, success) in [
                (data.to_owned(), false),
                (String::new(), true),
                (format!("{data}EDGE broken"), true),
            ] {
                assert!(parse("D5.Real", log.as_bytes(), success).unwrap().is_none());
            }
            assert_eq!(lean_name("D5.«X.Y»"), Some("«D5».«X.Y»".into()));
            for bad in ["D5.X\n#eval 1", "D5.", "D5.«x»z", "D5.x»"] {
                assert!(lean_name(bad).is_none());
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    if let Err((code, why)) = extractor::run(std::env::args_os().skip(1).collect()) {
        println!("EDGES_FAIL {why}");
        std::process::exit(code);
    }
}
