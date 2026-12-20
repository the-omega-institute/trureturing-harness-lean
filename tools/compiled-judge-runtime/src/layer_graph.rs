//! Checkout identity and scoped Lean header observations for compiler layers.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (head_bytes > 0 && status_bytes == 0)
))]
fn clean_checkout(head_bytes: usize, status_bytes: usize) -> bool {
    head_bytes != 0 && status_bytes == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(include => ensures
    include == (d5 || reg || top_level)
))]
fn release_root(d5: bool, reg: bool, top_level: bool) -> bool {
    d5 || reg || top_level
}

#[cfg_attr(verus_keep_ghost, verus_spec(size => ensures
    size == if remaining <= 512 { remaining } else { 512 },
    remaining > 0 ==> 0 < size && size <= 512
))]
fn batch_size(remaining: usize) -> usize {
    if remaining > 512 {
        512
    } else {
        remaining
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (requested > 0 && requested <= 512 && received == requested)
))]
fn complete(requested: usize, received: usize) -> bool {
    requested > 0 && requested <= 512 && received == requested
}

#[cfg_attr(verus_keep_ghost, verus_spec(add => ensures
    add == (in_workspace && !scheduled)
))]
fn discover(in_workspace: bool, scheduled: bool) -> bool {
    in_workspace && !scheduled
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{batch_size, clean_checkout, complete, discover, release_root};
    use serde::Deserialize;
    use serde_json::Value;
    use std::collections::{BTreeMap, BTreeSet};
    use std::io::Write;
    use std::path::{Component, Path};
    use std::process::{Command, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Modules = BTreeMap<String, Value>;
    type Graph = BTreeMap<String, BTreeSet<String>>;

    fn observe_checkout(mut git: impl FnMut(&[&str]) -> Result<Vec<u8>>) -> Result<String> {
        let head = git(&["rev-parse", "--verify", "HEAD"])?;
        let source = std::str::from_utf8(&head)?.trim();
        let dirty = git(&[
            "status",
            "--porcelain=v1",
            "--untracked-files=all",
            "--",
            "*.lean",
            "lean-toolchain",
            "*lake-manifest.json",
            "*lakefile.toml",
            "Meta/tools-release.json",
            "lean-report-inputs.json",
            "src/D5Checks/*.py",
            "src/OmegaChecks/*.py",
        ])?;
        if !clean_checkout(source.len(), dirty.len()) {
            return Err("compile inputs differ from the checked-out commit".into());
        }
        Ok(source.to_owned())
    }

    pub(crate) fn checkout() -> Result<String> {
        observe_checkout(|args| {
            let output = Command::new("git")
                .args(args)
                .env("GIT_OPTIONAL_LOCKS", "0")
                .stderr(Stdio::inherit())
                .output()?;
            if !output.status.success() {
                return Err(format!("git {} failed: {}", args[0], output.status).into());
            }
            Ok(output.stdout)
        })
    }

    fn source(row: &Value) -> Result<&str> {
        let name = row["source"].as_str().ok_or("missing module source")?;
        let name = name.trim_start_matches("./");
        // One relative file per stdin line, in the same order as the returned headers.
        if name.is_empty()
            || name.contains(['\r', '\n', '\0'])
            || !Path::new(name)
                .components()
                .all(|c| matches!(c, Component::Normal(_)))
        {
            return Err("invalid compiler module source".into());
        }
        Ok(name)
    }

    fn release_roots(modules: &Modules) -> Result<BTreeSet<String>> {
        let mut roots = BTreeSet::new();
        for (name, row) in modules {
            let path = Path::new(source(row)?);
            if release_root(
                path.starts_with("D5"),
                path.starts_with("Reg"),
                path == Path::new("Trureturing.lean"),
            ) {
                roots.insert(name.clone());
            }
        }
        Ok(roots)
    }

    #[derive(Deserialize)]
    struct Readings {
        imports: Vec<Reading>,
    }

    #[derive(Deserialize)]
    struct Reading {
        errors: Vec<Value>,
        result: Option<Header>,
    }

    #[derive(Deserialize)]
    struct Header {
        imports: Vec<Import>,
    }

    #[derive(Deserialize)]
    struct Import {
        module: String,
    }

    fn lean_headers(input: &str) -> Result<Vec<u8>> {
        let mut child = Command::new("lean")
            .args(["--deps-json", "--stdin"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut stdin = child.stdin.take().ok_or("missing Lean input pipe")?;
        // Drain stdout while sending the paths so neither pipe blocks the other.
        let output = std::thread::scope(|scope| -> Result<_> {
            let writer = scope.spawn(move || stdin.write_all(input.as_bytes()));
            let out = child.wait_with_output();
            writer.join().map_err(|_| "Lean header writer failed")??;
            Ok(out?)
        })?;
        if !output.status.success() {
            return Err(format!("Lean header reader failed: {}", output.status).into());
        }
        Ok(output.stdout)
    }

    fn scoped_imports(
        modules: &Modules,
        targets: &[String],
        mut read: impl FnMut(&str) -> Result<Vec<u8>>,
    ) -> Result<Graph> {
        let mut pending = if targets.is_empty() {
            release_roots(modules)?
        } else {
            targets.iter().cloned().collect()
        };
        let unknown: Vec<_> = pending
            .iter()
            .filter(|n| !modules.contains_key(*n))
            .collect();
        if !unknown.is_empty() {
            return Err(format!("unknown Lean modules: {unknown:?}").into());
        }

        let mut graph = Graph::new();
        let mut scheduled = pending.clone();
        while !pending.is_empty() {
            let wave: Vec<_> = std::mem::take(&mut pending).into_iter().collect();
            for batch in wave.chunks(batch_size(wave.len())) {
                let mut input = String::new();
                for name in batch {
                    input.push_str(source(&modules[name])?);
                    input.push('\n');
                }
                let data: Readings = serde_json::from_slice(&read(&input)?)?;
                if !complete(batch.len(), data.imports.len()) {
                    return Err("wrong number of Lean headers".into());
                }
                for (name, reading) in batch.iter().zip(data.imports) {
                    if !reading.errors.is_empty() {
                        return Err(format!(
                            "invalid Lean module header for {name}: {:?}",
                            reading.errors
                        )
                        .into());
                    }
                    let mut local = BTreeSet::new();
                    for import in reading.result.ok_or("missing Lean header")?.imports {
                        let dep = import.module;
                        if dep.is_empty() {
                            return Err("empty imported module name".into());
                        }
                        let internal = modules.contains_key(&dep);
                        if discover(internal, scheduled.contains(&dep)) {
                            scheduled.insert(dep.clone());
                            pending.insert(dep.clone());
                        }
                        if internal {
                            local.insert(dep);
                        }
                    }
                    graph.insert(name.clone(), local);
                }
            }
        }
        Ok(graph)
    }

    pub(crate) fn imports(modules: &Modules, targets: &[String]) -> Result<Graph> {
        scoped_imports(modules, targets, lean_headers)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        fn row(source: &str) -> Value {
            json!({"package":"fixture", "build":".", "source":source})
        }

        fn header(imports: &[&str]) -> Value {
            let items: Vec<_> = imports.iter().map(|name| json!({"module":name})).collect();
            json!({"errors":[], "result":{"imports":items}})
        }

        #[test]
        fn checkout_checks_the_release_inputs_and_fails_closed() -> Result<()> {
            let sha = "a".repeat(40);
            let mut calls = Vec::new();
            let source = observe_checkout(|args| {
                calls.push(args.join(" "));
                Ok(if args[0] == "rev-parse" {
                    format!("{sha}\n").into_bytes()
                } else {
                    Vec::new()
                })
            })?;
            assert_eq!(source, sha);
            assert_eq!(
                calls,
                [
                    "rev-parse --verify HEAD",
                    "status --porcelain=v1 --untracked-files=all -- *.lean lean-toolchain \
                     *lake-manifest.json *lakefile.toml Meta/tools-release.json \
                     lean-report-inputs.json src/D5Checks/*.py src/OmegaChecks/*.py"
                ]
            );
            for dirty in [
                "?? D5/New.lean\n",
                " M lean-toolchain\n",
                "M  Reg/lakefile.toml\n",
            ] {
                let error = observe_checkout(|args| {
                    Ok(if args[0] == "status" { dirty } else { &sha }
                        .as_bytes()
                        .to_vec())
                })
                .unwrap_err();
                assert!(error.to_string().contains("compile inputs differ"));
            }
            assert!(observe_checkout(|_| Err("git failed".into())).is_err());
            assert!(observe_checkout(|_| Ok(Vec::new())).is_err());
            Ok(())
        }

        #[test]
        fn roots_use_source_components_and_keep_only_workspace_edges() -> Result<()> {
            let modules = BTreeMap::from([
                ("A".into(), row("Reg/A.lean")),
                ("B".into(), row("./D5/Sub/B.lean")),
                ("C".into(), row("Trureturing.lean")),
                ("Shared".into(), row("src/Shared.lean")),
                ("Reg.Other".into(), row("Registry/Other.lean")),
                ("D5.Other".into(), row("D50/Other.lean")),
                ("Nested".into(), row("src/Trureturing.lean")),
            ]);
            let graph = scoped_imports(&modules, &[], |input| {
                let rows = match input {
                    "Reg/A.lean\nD5/Sub/B.lean\nTrureturing.lean\n" => vec![
                        header(&["Shared", "Init", "Shared"]),
                        header(&["Shared"]),
                        header(&["A"]),
                    ],
                    "src/Shared.lean\n" => vec![header(&["A"])],
                    _ => panic!("unexpected batch {input:?}"),
                };
                Ok(serde_json::to_vec(&json!({"imports":rows}))?)
            })?;
            assert_eq!(graph.len(), 4);
            assert_eq!(graph["A"], BTreeSet::from(["Shared".to_owned()]));
            assert_eq!(graph["B"], graph["A"]);
            assert_eq!(graph["C"], BTreeSet::from(["A".to_owned()]));
            assert_eq!(graph["Shared"], graph["C"]);
            Ok(())
        }

        #[test]
        fn explicit_targets_are_sorted_deduplicated_and_batched_by_wave() -> Result<()> {
            let mut modules = BTreeMap::from([("Other".into(), row("D5/Other.lean"))]);
            let mut targets = vec![];
            for i in (0..513).rev() {
                let name = format!("M{i:03}");
                modules.insert(name.clone(), row(&format!("src/{name}.lean")));
                targets.push(name);
            }
            targets.push("M000".into());
            modules.insert("Dep".into(), row("src/Dep.lean"));
            let mut sizes = Vec::new();
            let graph = scoped_imports(&modules, &targets, |input| {
                let mut rows = Vec::new();
                for path in input.lines() {
                    rows.push(match path {
                        "src/M000.lean" => header(&["M512", "Dep"]),
                        "src/M512.lean" => header(&["Dep"]),
                        _ => header(&[]),
                    });
                }
                sizes.push(rows.len());
                Ok(serde_json::to_vec(&json!({"imports":rows}))?)
            })?;
            assert_eq!(sizes, [512, 1, 1]);
            assert_eq!(graph.len(), 514);
            assert!(!graph.contains_key("Other"));
            assert!(graph["M000"].contains("M512"));
            assert!(graph["Dep"].is_empty());
            Ok(())
        }

        #[test]
        fn reject_unknown_targets_and_unsafe_lines_before_launch() {
            let mut modules = BTreeMap::from([("A".into(), row("src/A.lean"))]);
            let never = |_: &str| -> Result<Vec<u8>> { panic!("unexpected Lean command") };
            assert!(scoped_imports(&modules, &[], never).unwrap().is_empty());
            let error = scoped_imports(&modules, &["A".into(), "Z".into()], never).unwrap_err();
            assert!(error.to_string().contains("unknown Lean modules"));
            for path in [
                "",
                "A.lean\nB.lean",
                "A\r.lean",
                "/A.lean",
                "../A.lean",
                "A\0.lean",
            ] {
                modules.insert("A".into(), row(path));
                assert!(scoped_imports(&modules, &["A".into()], never).is_err());
            }
        }

        #[test]
        fn reject_failed_missing_extra_or_invalid_readings() {
            let modules = BTreeMap::from([("A".into(), row("D5/A.lean"))]);
            for rows in [
                json!([]),
                json!([header(&[]), header(&[])]),
                json!([{"errors":["bad import"],"result":{"imports":[]}}]),
                json!([{"errors":[]}]),
                json!([{"errors":[],"result":{"imports":[{}]}}]),
                json!([header(&[""])]),
            ] {
                let output = json!({"imports":rows}).to_string();
                assert!(scoped_imports(&modules, &[], |_| Ok(output.as_bytes().to_vec())).is_err());
            }
            assert!(scoped_imports(&modules, &[], |_| Err("lean failed".into())).is_err());
        }
    }
}
