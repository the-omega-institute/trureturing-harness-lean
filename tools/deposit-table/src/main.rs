#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod policy;
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn table_text() -> &'static str {
    include_str!("table.md")
}

#[cfg(not(verus_keep_ghost))]
mod deposit {
    use super::{
        policy::{row, Row},
        table_text,
    };
    use regex::Regex;
    use serde::Deserialize;
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        ffi::{OsStr, OsString},
        fmt::Write as _,
        fs,
        io::{self, Read},
        path::{Path, PathBuf},
        process::{Command, Stdio},
        sync::LazyLock,
    };
    use tempfile::Builder;

    static AUTHORED: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"(?m)^(?:@\[[^\]]*\]\s*)*(?:protected\s+)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+([A-Za-z_][\p{L}\p{N}_'.]*)").unwrap()
    });
    static GENERATED: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"\.(eq_def|eq_\d+|match_\d+(_\d+)*|proof_\d+(_\d+)*|sizeOf_spec|_sizeOf_inst|_sizeOf_\d+|_f|_sunfold|_unsafe_rec|_mutual|injEq|inj|noConfusion\w*|noConfusionType|rec|recOn|casesOn|mk\.\w+|below|brecOn|ibelow|binductionOn|ctorIdx|_flat_ctor)$|\._sizeOf").unwrap()
    });
    static PARTS: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"\d+:([^)]+)\)").unwrap());
    const UNAVAILABLE: &str = "(内核判形不可用:边提取失败,本表退化为仅事件字段)\n";
    fn authored(source: &str) -> impl Iterator<Item = &str> {
        AUTHORED
            .captures_iter(source)
            .map(|m| m.get(1).unwrap().as_str())
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct State {
        #[serde(rename = "statement_id")]
        _statement_id: String,
        declarations: Vec<Declaration>,
    }
    #[derive(Deserialize)]
    struct Declaration {
        #[serde(default)]
        declaration_name_key: String,
        #[serde(default)]
        kind: String,
    }
    #[derive(Deserialize, Default)]
    struct Kernel {
        #[serde(default)]
        edges: BTreeMap<String, serde_json::Value>,
        #[serde(default)]
        numeric_certificate: BTreeMap<String, Option<bool>>,
        #[serde(default)]
        external_deps: BTreeMap<String, Vec<String>>,
        #[serde(default)]
        axioms: BTreeMap<String, Vec<String>>,
    }
    fn backticks<'a>(names: impl Iterator<Item = &'a str>) -> String {
        let quoted = names
            .collect::<BTreeSet<_>>()
            .into_iter()
            .map(|n| format!("`{n}`"))
            .collect::<Vec<_>>();
        if quoted.is_empty() {
            "无".into()
        } else {
            quoted.join(", ")
        }
    }
    fn python_string(name: &str) -> String {
        let quote = if name.contains('\'') && !name.contains('"') {
            '"'
        } else {
            '\''
        };
        let mut repr = String::from(quote);
        for c in name.chars() {
            match c {
                '\\' => repr.push_str("\\\\"),
                '\t' => repr.push_str("\\t"),
                '\r' => repr.push_str("\\r"),
                '\n' => repr.push_str("\\n"),
                c if c == quote => {
                    repr.push('\\');
                    repr.push(c)
                }
                c if c.is_control() && (c as u32) < 256 => {
                    write!(repr, "\\x{:02x}", c as u32).unwrap();
                }
                c => repr.push(c),
            }
        }
        repr.push(quote);
        repr
    }
    fn render(
        module: &str,
        source: &str,
        state: &State,
        kernel: &Kernel,
    ) -> Result<String, String> {
        let authors = authored(source).collect::<BTreeSet<_>>();
        let module_parts = module.split('.').collect::<Vec<_>>();
        let mut rows = String::new();
        let mut witnesses = String::new();
        let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
        for decl in &state.declarations {
            let full = PARTS
                .captures_iter(&decl.declaration_name_key)
                .map(|m| m.get(1).unwrap().as_str())
                .collect::<Vec<_>>();
            let name = full
                .strip_prefix(module_parts.as_slice())
                .unwrap_or(&full)
                .join(".");
            let kind = decl.kind.as_str();
            let selected = row(
                authors.contains(name.as_str()),
                GENERATED.is_match(&name),
                kind == "theorem",
            );
            if selected == Row::Omit {
                continue;
            }
            let inner = match kernel.edges.get(&name) {
                Some(v) => {
                    let list = v
                        .as_array()
                        .ok_or_else(|| format!("invalid proof edges for {name}"))?;
                    let mut names = Vec::new();
                    for item in list {
                        names.push(
                            item.as_str()
                                .ok_or_else(|| format!("invalid proof edge for {name}"))?,
                        );
                    }
                    backticks(names.into_iter())
                }
                None => "无".into(),
            };
            let outer = backticks(
                kernel
                    .external_deps
                    .get(&name)
                    .into_iter()
                    .flatten()
                    .map(String::as_str),
            );
            let ax = kernel
                .axioms
                .get(&name)
                .map(|names| {
                    format!(
                        "[{}]",
                        names
                            .iter()
                            .map(|n| python_string(n))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                })
                .unwrap_or_else(|| "?".into());
            let numeric = kernel.numeric_certificate.get(&name).copied().flatten();
            let closed = kernel
                .numeric_certificate
                .get(&format!("{name}::closed"))
                .copied()
                .unwrap_or(numeric);
            writeln!(
                rows,
                "| `{name}` | {kind} | {} | {} | {inner} | {outer} | {ax} |",
                if closed.is_some() { "是" } else { "—" },
                if numeric == Some(true) { "是" } else { "否" }
            )
            .unwrap();
            *counts
                .entry(if kind.is_empty() { "?" } else { kind })
                .or_default() += 1;
            if selected == Row::Theorem {
                writeln!(witnesses, "| `{name}` |  |  |").unwrap();
            }
        }
        let total: usize = counts.values().sum();
        let pending = if total == 0 {
            String::new()
        } else {
            let summary = counts
                .iter()
                .map(|(k, n)| format!("{n} 条 {k}"))
                .collect::<Vec<_>>()
                .join("、");
            format!("本表共 {total} 条公开声明({summary})待判词段处理。")
        };
        let (head, rest) = table_text().split_once("{{ROWS}}").unwrap();
        let (explanation, rest) = rest.split_once("{{PENDING}}").unwrap();
        let (checklist, tail) = rest.split_once("{{WITNESSES}}").unwrap();
        Ok(format!(
            "{head}{rows}{explanation}{pending}{checklist}{witnesses}{tail}"
        ))
    }

    fn report(
        tree: &Path,
        module: &str,
        work: &Path,
        collect: impl FnOnce(&mut Command) -> io::Result<bool>,
        changed: impl FnOnce(&mut Command) -> io::Result<Vec<u8>>,
    ) -> Result<String, String> {
        fs::create_dir_all(work).map_err(|e| e.to_string())?;
        let work = work.canonicalize().map_err(|e| e.to_string())?;
        let scratch = Builder::new()
            .prefix("deposit-table-")
            .tempdir_in(&work)
            .map_err(|e| e.to_string())?;
        let proof = scratch.path().join("edges.json");
        let mut extractor = Command::new("trureturing-proof-edges");
        extractor.arg(tree).arg(module).arg(&proof);
        if !collect(&mut extractor).unwrap_or(false) {
            return Ok(UNAVAILABLE.into());
        }
        let opened = fs::File::open(&proof).map_err(|e| e.to_string())?;
        let basename = format!("edges-{}.json", module.replace('.', "_"));
        if Path::new(&basename).file_name() != Some(OsStr::new(&basename)) {
            return Err("invalid module filename".into());
        }
        fs::rename(&proof, work.join(basename)).map_err(|e| e.to_string())?;
        let module_path = module.replace('.', "/") + ".lean";
        let relative = format!("Golden/Frozen/state/{module_path}.json");
        let mut git = Command::new("git");
        git.arg("-C")
            .arg(tree)
            .args(["diff", "--name-only", "-z", "origin/dev...HEAD"]);
        let diff = changed(&mut git).map_err(|e| e.to_string())?;
        if !diff.split(|&b| b == 0).any(|p| p == relative.as_bytes()) {
            return Err(format!(
                "shapes.sh: committed delta carries no state record for {module_path}"
            ));
        }
        let state = fs::read(tree.join(&relative)).map_err(|e| e.to_string())?;
        let state = serde_json::from_slice(&state)
            .map_err(|_| "shapes.sh: invalid frozen state schema".to_owned())?;
        let kernel: Kernel = serde_json::from_reader(opened).map_err(|e| e.to_string())?;
        let source = match fs::read_to_string(tree.join(&module_path)) {
            Ok(src) => src,
            Err(e) if e.kind() == io::ErrorKind::NotFound => String::new(),
            Err(e) => return Err(e.to_string()),
        };
        render(module, &source, &state, &kernel)
    }
    pub fn run(args: &[OsString]) -> Result<(), String> {
        if args == [OsStr::new("authored-names")] {
            let mut input = String::new();
            io::stdin()
                .read_to_string(&mut input)
                .map_err(|e| e.to_string())?;
            for name in authored(&input) {
                println!("{name}");
            }
            return Ok(());
        }
        let [tree, module] = args else {
            return Err("usage: trureturing-deposit-table WORKTREE MODULE | authored-names".into());
        };
        let module = module.to_str().ok_or("invalid module name")?;
        let tree = Path::new(tree);
        let work = env::var_os("WORK")
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| env::temp_dir().join("deposit-evidence"));
        let text = report(
            tree,
            module,
            &work,
            |cmd| {
                use std::os::fd::{AsFd, OwnedFd};
                let stderr: OwnedFd = io::stderr().as_fd().try_clone_to_owned()?;
                Ok(cmd.stdout(Stdio::from(stderr)).status()?.success())
            },
            |cmd| Ok(cmd.output()?.stdout),
        )?;
        print!("{text}");
        Ok(())
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[derive(Deserialize)]
        struct Sample {
            module: String,
            source: String,
            state: serde_json::Value,
            proof: serde_json::Value,
            expected: String,
        }

        #[test]
        fn original_deposit_worktrees() {
            for fixture in [
                include_str!("../fixtures/polettini.json"),
                include_str!("../fixtures/knutson.json"),
            ] {
                let sample: Sample = serde_json::from_str(fixture).unwrap();
                let tree = tempfile::tempdir().unwrap();
                let scratch = tempfile::tempdir().unwrap();
                let module_path = sample.module.replace('.', "/") + ".lean";
                let state_path = format!("Golden/Frozen/state/{module_path}.json");
                for (file, data) in [
                    (&module_path, sample.source.clone()),
                    (&state_path, sample.state.to_string()),
                ] {
                    let path = tree.path().join(file);
                    fs::create_dir_all(path.parent().unwrap()).unwrap();
                    fs::write(path, data).unwrap();
                }
                let collect = |cmd: &mut Command| {
                    assert_eq!(cmd.get_program(), "trureturing-proof-edges");
                    let args: Vec<_> = cmd.get_args().collect();
                    assert_eq!(args[0], tree.path().as_os_str());
                    assert_eq!(args[1], sample.module.as_str());
                    assert!(Path::new(args[2]).starts_with(scratch.path().canonicalize().unwrap()));
                    fs::write(args[2], sample.proof.to_string())?;
                    Ok(true)
                };
                let diff = |cmd: &mut Command| {
                    assert_eq!(cmd.get_program(), "git");
                    assert_eq!(
                        cmd.get_args().collect::<Vec<_>>(),
                        [
                            OsStr::new("-C"),
                            tree.path().as_os_str(),
                            OsStr::new("diff"),
                            OsStr::new("--name-only"),
                            OsStr::new("-z"),
                            OsStr::new("origin/dev...HEAD")
                        ]
                    );
                    Ok(format!("{state_path}\0").into_bytes())
                };
                assert_eq!(
                    report(tree.path(), &sample.module, scratch.path(), collect, diff).unwrap(),
                    sample.expected
                );
                let retained = scratch
                    .path()
                    .join(format!("edges-{}.json", sample.module.replace('.', "_")));
                assert_eq!(
                    fs::read_to_string(retained).unwrap(),
                    sample.proof.to_string()
                );
                let no_change =
                    report(tree.path(), &sample.module, scratch.path(), collect, |_| {
                        Ok(Vec::new())
                    })
                    .unwrap_err();
                assert!(no_change.contains("committed delta carries no state record"));
                fs::write(
                    tree.path().join(&state_path),
                    r#"{"declarations":[],"statement_id":"id","extra":true}"#,
                )
                .unwrap();
                assert_eq!(
                    report(tree.path(), &sample.module, scratch.path(), collect, diff).unwrap_err(),
                    "shapes.sh: invalid frozen state schema"
                );
                assert_eq!(
                    report(
                        tree.path(),
                        &sample.module,
                        scratch.path(),
                        |_| Ok(false),
                        |_| panic!("unavailable kernel queried Git")
                    )
                    .unwrap(),
                    UNAVAILABLE
                );
            }
        }

        #[test]
        fn shared_author_parser() {
            let cases = [
                ("theorem plain_one : True := trivial", Some("plain_one")),
                (
                    "@[simp] theorem attributed : True := trivial",
                    Some("attributed"),
                ),
                (
                    "@[simp, norm_cast] theorem two_attributes : True := trivial",
                    Some("two_attributes"),
                ),
                (
                    "protected theorem protected_one : True := trivial",
                    Some("protected_one"),
                ),
                (
                    "@[simp] protected theorem attributed_protected : True := trivial",
                    Some("attributed_protected"),
                ),
                ("noncomputable def ncdef : Nat := 0", Some("ncdef")),
                ("structure Pair where", Some("Pair")),
                ("private theorem hidden : True := trivial", None),
                ("private def hidden_def : Nat := 0", None),
                (
                    "  theorem indented_is_not_top_level : True := trivial",
                    None,
                ),
                ("example : True := trivial", None),
                (
                    "@[simp] theorem formula_append_zero_zero : True := trivial",
                    Some("formula_append_zero_zero"),
                ),
            ];
            // Python's source-facts pattern accepts Unicode letters and numbers after
            // the initial ASCII identifier character, and stops before combining marks.
            assert_eq!(
                authored("def aβ₃ : Nat := 0\ndef e\u{301} : Nat := 0").collect::<Vec<_>>(),
                ["aβ₃", "e"]
            );
            for (source, expected) in cases {
                assert_eq!(
                    authored(source).collect::<Vec<_>>(),
                    expected.into_iter().collect::<Vec<_>>()
                );
            }
        }
    }
}
#[cfg(not(verus_keep_ghost))]
fn main() {
    if let Err(reason) = deposit::run(&std::env::args_os().skip(1).collect::<Vec<_>>()) {
        eprintln!("{reason}");
        std::process::exit(1);
    }
}
