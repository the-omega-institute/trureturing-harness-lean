//! Checkout identity and scoped Lean header observations for compiler layers.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (status_bytes == 0)
))]
fn clean_checkout(status_bytes: usize) -> bool {
    status_bytes == 0
}

enum Observation {
    DecodeFailed,
    ChildFailed,
    InputFailed,
    Read,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Observation::DecodeFailed) <==> !decoded,
    (result == Observation::ChildFailed) <==> (decoded && !success),
    (result == Observation::InputFailed) <==> (decoded && success && !sent && !closed),
    (result == Observation::Read) <==> (decoded && success && (sent || closed)),
))]
fn observation(decoded: bool, success: bool, sent: bool, closed: bool) -> Observation {
    if !decoded {
        Observation::DecodeFailed
    } else if !success {
        Observation::ChildFailed
    } else if !sent && !closed {
        Observation::InputFailed
    } else {
        Observation::Read
    }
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
    use super::{
        batch_size, clean_checkout, complete, discover, observation, release_root, Observation,
    };
    use serde_json::Value;
    use std::collections::{BTreeMap, BTreeSet};
    use std::ffi::{OsStr, OsString};
    use std::io::{self, Write};
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;
    use std::process::{Command, ExitStatus, Output, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Modules = BTreeMap<String, Value>;
    type Graph = BTreeMap<String, BTreeSet<String>>;

    #[derive(Debug)]
    pub(crate) struct ObserverExit(pub ExitStatus);

    impl std::fmt::Display for ObserverExit {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(f, "compiler workspace observation exited {}", self.0)
        }
    }

    impl std::error::Error for ObserverExit {}

    #[derive(Debug)]
    pub(crate) struct HeaderError(&'static str);

    impl std::fmt::Display for HeaderError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(self.0)
        }
    }

    impl std::error::Error for HeaderError {}

    fn observed(output: Output, sent: io::Result<()>, text: bool) -> Result<Vec<u8>> {
        // A child can exit before reading stdin. Its status takes precedence
        // over EPIPE, as in subprocess.run(input=..., check=True).
        let closed = matches!(&sent, Err(error) if error.kind() == io::ErrorKind::BrokenPipe);
        let error = if text {
            std::str::from_utf8(&output.stdout).err()
        } else {
            None
        };
        match observation(
            error.is_none(),
            output.status.success(),
            sent.is_ok(),
            closed,
        ) {
            Observation::DecodeFailed => {
                Err(decode_error(&output.stdout, error.expect("decode failed")).into())
            }
            Observation::ChildFailed => Err(ObserverExit(output.status).into()),
            Observation::InputFailed => sent.map(|()| output.stdout).map_err(Into::into),
            Observation::Read => Ok(output.stdout),
        }
    }

    pub(crate) fn checked(command: &mut Command) -> Result<Vec<u8>> {
        observed(command.stderr(Stdio::inherit()).output()?, Ok(()), false)
    }

    // subprocess.run(text=True) decodes stdout before checking the return code.
    // status, ls-files and the inventory use byte pipes and skip this step.
    fn decode_error(bytes: &[u8], error: std::str::Utf8Error) -> String {
        let start = error.valid_up_to();
        let byte = bytes[start];
        let (count, reason) = match error.error_len() {
            None => (bytes.len() - start, "unexpected end of data"),
            Some(n) if (0xc2..=0xf4).contains(&byte) => (n, "invalid continuation byte"),
            Some(n) => (n, "invalid start byte"),
        };
        let position = if count == 1 {
            format!("byte 0x{byte:02x} in position {start}")
        } else {
            format!("bytes in position {start}-{}", start + count - 1)
        };
        format!("'utf-8' codec can't decode {position}: {reason}")
    }

    pub(crate) fn checked_text(command: &mut Command) -> Result<Vec<u8>> {
        observed(command.stderr(Stdio::inherit()).output()?, Ok(()), true)
    }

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
        if !clean_checkout(dirty.len()) {
            return Err("compile inputs differ from the checked-out commit".into());
        }
        Ok(source.to_owned())
    }

    pub(crate) fn checkout() -> Result<String> {
        observe_checkout(|args| {
            let mut git = Command::new("git");
            git.args(args);
            if args[0] == "rev-parse" {
                checked_text(&mut git)
            } else {
                checked(&mut git)
            }
        })
    }

    fn source(row: &Value) -> Result<&str> {
        row["source"]
            .as_str()
            .ok_or_else(|| "missing module source".into())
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

    fn header_imports<'a>(name: &str, header: &'a Value) -> Result<&'a [Value]> {
        // project_imports tests the truth value of errors, then iterates imports.
        let errors = header
            .get("errors")
            .ok_or(HeaderError("KeyError: 'errors'"))?;
        let failed = match errors {
            Value::Null => false,
            Value::Bool(b) => *b,
            Value::Number(n) => n.as_f64() != Some(0.0),
            Value::String(s) => !s.is_empty(),
            Value::Array(a) => !a.is_empty(),
            Value::Object(o) => !o.is_empty(),
        };
        if failed {
            return Err(format!("invalid Lean module header for {name}: {errors}").into());
        }
        match &header["result"]["imports"] {
            Value::Array(items) => Ok(items),
            Value::String(s) if s.is_empty() => Ok(&[]),
            Value::Object(o) if o.is_empty() => Ok(&[]),
            _ => Err("missing or invalid Lean header imports".into()),
        }
    }

    fn lean_headers(input: &str) -> Result<Vec<u8>> {
        let mut child = Command::new("lean")
            .args(["--deps-json", "--stdin"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut stdin = child.stdin.take().ok_or("missing Lean input pipe")?;
        // Drain stdout while sending the paths so neither pipe blocks the other.
        std::thread::scope(|scope| -> Result<_> {
            let writer = scope.spawn(move || stdin.write_all(input.as_bytes()));
            let out = child.wait_with_output();
            let sent = writer.join().map_err(|_| "Lean header writer failed")?;
            observed(out?, sent, true)
        })
    }

    // Python displays undecodable argv bytes as escaped low surrogates.
    fn target_repr(name: &OsStr) -> String {
        let bytes = name.as_bytes();
        let quote = if bytes.contains(&b'\'') && !bytes.contains(&b'"') {
            '"'
        } else {
            '\''
        };
        let mut rendered = quote.to_string();
        for chunk in bytes.utf8_chunks() {
            rendered.push_str(
                &chunk
                    .valid()
                    .replace('\\', "\\\\")
                    .replace(quote, &format!("\\{quote}"))
                    .replace('\n', "\\n")
                    .replace('\r', "\\r")
                    .replace('\t', "\\t"),
            );
            for byte in chunk.invalid() {
                rendered.push_str(&format!("\\udc{byte:02x}"));
            }
        }
        rendered.push(quote);
        rendered
    }

    fn scoped_imports(
        modules: &Modules,
        targets: &[OsString],
        mut read: impl FnMut(&str) -> Result<Vec<u8>>,
    ) -> Result<Graph> {
        let mut pending = if targets.is_empty() {
            release_roots(modules)?
        } else {
            BTreeSet::new()
        };
        let mut unknown = BTreeSet::new();
        for target in targets {
            match target.to_str() {
                Some(name) if modules.contains_key(name) => {
                    pending.insert(name.to_owned());
                }
                _ => {
                    unknown.insert(target);
                }
            }
        }
        if !unknown.is_empty() {
            let names = unknown
                .iter()
                .map(|name| target_repr(name))
                .collect::<Vec<_>>()
                .join(", ");
            return Err(format!("unknown Lean modules: [{names}]").into());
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
                // json.loads retains the last occurrence of each object key.
                let data: Value = serde_json::from_slice(&read(&input)?)?;
                let headers = data["imports"].as_array().ok_or("missing Lean headers")?;
                if !complete(batch.len(), headers.len()) {
                    return Err("wrong number of Lean headers".into());
                }
                for (name, header) in batch.iter().zip(headers) {
                    let mut local = BTreeSet::new();
                    for import in header_imports(name, header)? {
                        // Only strings can intersect the set of workspace names.
                        let dep = match import.get("module") {
                            Some(Value::String(dep)) => dep,
                            Some(Value::Null | Value::Number(_) | Value::Bool(_)) => continue,
                            Some(Value::Array(_)) => {
                                return Err(HeaderError("TypeError: unhashable type: 'list'").into())
                            }
                            Some(Value::Object(_)) => {
                                return Err(HeaderError("TypeError: unhashable type: 'dict'").into())
                            }
                            None => return Err(HeaderError("KeyError: 'module'").into()),
                        };
                        let internal = modules.contains_key(dep);
                        if discover(internal, scheduled.contains(dep)) {
                            scheduled.insert(dep.clone());
                            pending.insert(dep.clone());
                        }
                        if internal {
                            local.insert(dep.clone());
                        }
                    }
                    graph.insert(name.clone(), local);
                }
            }
        }
        Ok(graph)
    }

    pub(crate) fn imports(modules: &Modules, targets: &[OsString]) -> Result<Graph> {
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
        fn early_pipe_close_preserves_child_status_and_output() -> Result<()> {
            use std::os::unix::process::ExitStatusExt;
            let output = |raw| Output {
                status: ExitStatus::from_raw(raw),
                stdout: b"headers".to_vec(),
                stderr: vec![],
            };
            let closed = || Err(io::ErrorKind::BrokenPipe.into());
            for raw in [42 << 8, libc::SIGTERM] {
                let error = observed(output(raw), closed(), true).unwrap_err();
                assert_eq!(error.downcast::<ObserverExit>()?.0.into_raw(), raw);
                let invalid = || Output {
                    stdout: vec![0xff],
                    ..output(raw)
                };
                let error = observed(invalid(), closed(), true).unwrap_err();
                assert_eq!(
                    error.to_string(),
                    "'utf-8' codec can't decode byte 0xff in position 0: invalid start byte"
                );
                let error = observed(invalid(), closed(), false).unwrap_err();
                assert_eq!(error.downcast::<ObserverExit>()?.0.into_raw(), raw);
            }
            assert_eq!(observed(output(0), closed(), true)?, b"headers");
            let failed = Err(io::ErrorKind::WriteZero.into());
            let error = observed(output(0), failed, true).unwrap_err();
            assert_eq!(
                error.downcast::<io::Error>()?.kind(),
                io::ErrorKind::WriteZero
            );
            Ok(())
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
            assert_eq!(observe_checkout(|_| Ok(Vec::new()))?, "");
            Ok(())
        }

        #[test]
        fn roots_use_source_components_and_keep_only_workspace_edges() -> Result<()> {
            let modules = BTreeMap::from([
                ("A".into(), row("Reg/A.lean")),
                ("B".into(), row("D5/Sub/B.lean")),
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
                targets.push(name.into());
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
        fn reject_unknown_targets_before_launch() {
            let modules = BTreeMap::from([("A".into(), row("src/A.lean"))]);
            let never = |_: &str| -> Result<Vec<u8>> { panic!("unexpected Lean command") };
            assert!(scoped_imports(&modules, &[], never).unwrap().is_empty());
            let error = scoped_imports(&modules, &["A".into(), "Z".into()], never).unwrap_err();
            assert!(error.to_string().contains("unknown Lean modules"));
        }

        #[test]
        fn pass_inventory_paths_to_lean_and_ignore_external_imports() -> Result<()> {
            let modules = BTreeMap::from([("A".into(), row("src/../src/A.lean"))]);
            let graph = scoped_imports(&modules, &["A".into()], |input| {
                assert_eq!(input, "src/../src/A.lean\n");
                Ok(serde_json::to_vec(
                    &json!({"imports":[header(&["", "Init"])]}),
                )?)
            })?;
            assert!(graph["A"].is_empty());
            Ok(())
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
            ] {
                let output = json!({"imports":rows}).to_string();
                assert!(scoped_imports(&modules, &[], |_| Ok(output.as_bytes().to_vec())).is_err());
            }
            assert!(scoped_imports(&modules, &[], |_| Err("lean failed".into())).is_err());
        }
    }
}
