//! Select the first compatible verification Release in GitHub's publication order.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn observer_script() -> &'static str {
    include_str!("../sparse_observer.py")
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (expected_path && schema_v1 && target_matches),
))]
fn accepts_marker(expected_path: bool, schema_v1: bool, target_matches: bool) -> bool {
    expected_path && schema_v1 && target_matches
}

enum PrepareRoute {
    Sparse,
    Verified,
    Publisher,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route is Sparse) == marked,
    (route is Verified) == (!marked && verification && indexed && same_checkout && pinned),
    (route is Publisher) == (!marked && !(verification && indexed && same_checkout && pinned)),
))]
fn prepare_route(
    marked: bool,
    verification: bool,
    indexed: bool,
    same_checkout: bool,
    pinned: bool,
) -> PrepareRoute {
    if marked {
        PrepareRoute::Sparse
    } else if verification && indexed && same_checkout && pinned {
        PrepareRoute::Verified
    } else {
        PrepareRoute::Publisher
    }
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::{
    check_marker, install, install_sparse, main, prepare_release, prepare_sparse, select_packaged,
};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use crate::publication_policy::{
        accept_verification_base, inspect_compatible_base, inspect_sparse_base,
    };
    use serde::Deserialize;
    use serde_json::json;
    use std::error::Error;
    use std::ffi::OsString;
    use std::io::{BufRead, BufReader, Write};
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::path::PathBuf;
    use std::process::{Command, ExitCode, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    #[derive(Deserialize)]
    #[serde(tag = "kind", rename_all = "snake_case")]
    enum Observation {
        Source {
            scope: String,
            commit: String,
        },
        Candidate {
            schema: String,
            scope: String,
            producer: String,
        },
        Observed {
            verified: bool,
            expected: String,
            actual: String,
        },
        Manifest {
            producer: String,
            digest: String,
        },
        InstallInputs {
            schema: String,
            verified: bool,
            expected: String,
            actual: String,
            native: bool,
            sparse: bool,
        },
        Sparse {
            installed: bool,
        },
        End,
        Result {
            code: u8,
            receipt: String,
        },
    }

    fn read(input: &mut impl BufRead) -> Result<Observation> {
        let mut line = String::new();
        if input.read_line(&mut line)? == 0 {
            return Err("verification observer stopped before completing its request".into());
        }
        Ok(serde_json::from_str(&line)?)
    }

    fn respond(output: &mut impl Write, command: &str) -> Result<()> {
        writeln!(output, "{command}")?;
        output.flush()?;
        Ok(())
    }

    fn select(
        input: &mut impl BufRead,
        output: &mut impl Write,
        strict: bool,
        named: bool,
    ) -> Result<(u8, String)> {
        let mut requested_source = None;
        let mut inspecting = None;
        let mut finished = false;
        loop {
            match read(input)? {
                Observation::Result { code: 2, receipt } => return Ok((2, receipt)),
                Observation::Result { code: 0, receipt } if finished => return Ok((0, receipt)),
                Observation::Source { scope, commit } if requested_source.is_none() => {
                    requested_source = Some((scope, commit));
                }
                Observation::Candidate {
                    schema,
                    scope,
                    producer,
                } if inspecting.is_none() && !finished && requested_source.is_some() => {
                    let (requested, commit) = requested_source.as_ref().expect("protected source");
                    let physical = schema == "lean-release-seed-v6";
                    let indexed = physical || schema == "lean-release-seed-v5";
                    let inspect = if named {
                        inspect_sparse_base(
                            physical,
                            requested.as_bytes(),
                            scope.as_bytes(),
                            strict,
                            commit.as_bytes(),
                            producer.as_bytes(),
                        )
                    } else {
                        inspect_compatible_base(
                            indexed || schema == "lean-release-seed-v4",
                            strict,
                            commit.as_bytes(),
                            producer.as_bytes(),
                        )
                    };
                    inspecting = inspect.then_some(indexed);
                    respond(output, if inspect { "inspect" } else { "next" })?;
                }
                Observation::Observed {
                    verified,
                    expected,
                    actual,
                } if inspecting.is_some() && !finished => {
                    let indexed = inspecting.take().expect("observed a requested candidate");
                    finished = accept_verification_base(
                        verified,
                        indexed,
                        expected.as_bytes(),
                        actual.as_bytes(),
                    );
                    respond(output, if finished { "finish" } else { "next" })?;
                }
                Observation::End
                    if requested_source.is_some() && inspecting.is_none() && !finished =>
                {
                    finished = true;
                    respond(output, "miss")?;
                }
                _ => return Err("verification observer returned an unexpected operation".into()),
            }
        }
    }

    fn installation(
        input: &mut impl BufRead,
        output: &mut impl Write,
        producer: &str,
        digest: &str,
    ) -> Result<(u8, String)> {
        use crate::publication_policy::{selected_verification_base, sparse_verification_install};
        let manifest = read(input)?;
        match manifest {
            Observation::Result { code, receipt } => return Ok((code, receipt)),
            Observation::Manifest {
                producer: actual,
                digest: downloaded,
            } => {
                let matches = selected_verification_base(
                    producer.as_bytes(),
                    actual.as_bytes(),
                    digest.as_bytes(),
                    downloaded.as_bytes(),
                );
                respond(output, if matches { "inspect" } else { "reject" })?;
                if !matches {
                    return result(input);
                }
            }
            _ => return Err("expected a selected verification manifest".into()),
        }
        let (physical, native, sparse) = match read(input)? {
            Observation::Result { code: 2, receipt } => return Ok((2, receipt)),
            Observation::InstallInputs {
                schema,
                verified,
                expected,
                actual,
                native,
                sparse,
            } => {
                let physical = schema == "lean-release-seed-v6";
                let indexed = physical || schema == "lean-release-seed-v5";
                if !accept_verification_base(
                    verified,
                    indexed,
                    expected.as_bytes(),
                    actual.as_bytes(),
                ) {
                    respond(output, "miss")?;
                    return result(input);
                }
                (physical, native, sparse)
            }
            _ => return Err("expected protected publisher and Lake inputs".into()),
        };
        if sparse_verification_install(physical, native, sparse) {
            respond(output, "sparse")?;
            match read(input)? {
                Observation::Sparse { installed } => {
                    respond(output, if installed { "finish" } else { "full" })?;
                }
                Observation::Result { code: 2, receipt } => return Ok((2, receipt)),
                _ => return Err("expected the result of sparse installation".into()),
            }
        } else {
            respond(output, "full")?;
        }
        result(input)
    }

    fn result(input: &mut impl BufRead) -> Result<(u8, String)> {
        match read(input)? {
            Observation::Result { code, receipt } => Ok((code, receipt)),
            _ => Err("expected the verification operation receipt".into()),
        }
    }

    fn observe(
        mode: &[&str],
        apply: impl FnOnce(
            &mut BufReader<std::process::ChildStdout>,
            &mut std::process::ChildStdin,
        ) -> Result<(u8, String)>,
    ) -> Result<ExitCode> {
        let mut process = Command::new("python3")
            .args(["-I", "-B", "-c", super::observer_script()])
            .args(mode)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut input = BufReader::new(process.stdout.take().expect("piped stdout"));
        let mut output = process.stdin.take().expect("piped stdin");
        let selection = apply(&mut input, &mut output);
        drop(output);
        drop(input);
        let status = process.wait()?;
        if !status.success() {
            return Err(format!(
                "could not observe the protected verification source and its releases ({status})"
            )
            .into());
        }
        let (code, receipt) = selection?;
        print!("{receipt}");
        Ok(ExitCode::from(code))
    }

    fn run(args: &[OsString], named: bool, mode: Option<&str>) -> Result<ExitCode> {
        let strict = match args {
            [] => false,
            [flag] if flag == "--previous-commit-only" => true,
            _ => return Err("Release selectors accept only [--previous-commit-only]".into()),
        };
        let mut command = vec![if named { "named" } else { "compatible" }];
        let inputs;
        if let Some(mode) = mode {
            inputs = packaged_inputs()?;
            command.extend([
                mode,
                inputs
                    .to_str()
                    .ok_or("invalid installed publication path")?,
            ]);
        }
        observe(&command, |input, output| {
            select(input, output, strict, named)
        })
    }

    pub fn select_packaged(args: &[OsString]) -> ExitCode {
        let Some((mode, rest)) = args.split_first() else {
            eprintln!("usage: select-release-base MODE [--previous-commit-only]");
            return ExitCode::from(2);
        };
        let mode = match mode.to_str() {
            Some(mode @ ("production" | "verification")) => mode,
            _ => {
                eprintln!("usage: select-release-base MODE [--previous-commit-only]");
                return ExitCode::from(2);
            }
        };
        let named = std::env::var_os("LEAN_CACHE_RELEASE_SPARSE_ONLY").as_deref()
            == Some(std::ffi::OsStr::new("1"));
        report_selection(run(rest, named, Some(mode)), mode)
    }

    fn install_base(args: &[OsString], mode: Option<&str>) -> ExitCode {
        fn run(args: &[OsString], mode: Option<&str>) -> Result<ExitCode> {
            let [tag, producer, digest] = args else {
                return Err(
                    "install-verification-base requires TAG PRODUCER MANIFEST_SHA256".into(),
                );
            };
            let (tag, producer, digest) = (
                tag.to_str().ok_or("invalid verification tag")?,
                producer.to_str().ok_or("invalid verification producer")?,
                digest
                    .to_str()
                    .ok_or("invalid verification manifest digest")?,
            );
            if tag.is_empty()
                || !crate::publication_policy::commit_id(producer.as_bytes())
                || digest.len() != 64
                || !digest
                    .bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            {
                return Err(
                    "install-base requires an exact Release tag and producer commit".into(),
                );
            }
            let mut command = vec!["install", tag];
            let inputs;
            if let Some(mode) = mode {
                inputs = packaged_inputs()?;
                let path = inputs
                    .to_str()
                    .ok_or("invalid installed publication path")?;
                command.extend([mode, path]);
            }
            observe(&command, |input, output| {
                installation(input, output, producer, digest)
            })
        }
        run(args, mode).unwrap_or_else(|error| {
            println!(
                "LEAN_CACHE_INSTALL-BASE {}",
                json!({"status":"failed","reason":format!("{}{error}", if mode == Some("production") { "" } else { "verification: " })})
            );
            ExitCode::from(2)
        })
    }

    fn packaged_inputs() -> Result<PathBuf> {
        let exe = std::env::current_exe()?;
        let bin = exe
            .parent()
            .ok_or("missing compiler publication binary directory")?;
        Ok(bin.join("../lib/publication/tools/scripts/worktree"))
    }

    pub fn install(args: &[OsString]) -> ExitCode {
        install_base(args, None)
    }

    pub fn install_sparse(args: &[OsString]) -> ExitCode {
        match args.split_first() {
            Some((mode, rest)) if mode == "production" => install_base(rest, Some("production")),
            Some((mode, rest)) if mode == "verification" => {
                install_base(rest, Some("verification"))
            }
            _ => {
                eprintln!("usage: install-sparse-base MODE TAG PRODUCER MANIFEST_SHA256");
                ExitCode::from(2)
            }
        }
    }

    pub fn check_marker(args: &[OsString]) -> ExitCode {
        let [marker, configured, schema, head, target] = args else {
            return ExitCode::from(2);
        };
        let path_matches = configured.is_empty() || marker == configured;
        let schema_matches = schema == "lean-release-sparse-plan-v1";
        let target_matches = head == target;
        if super::accepts_marker(path_matches, schema_matches, target_matches) {
            return ExitCode::SUCCESS;
        }
        if !path_matches {
            println!("sparse Release plan does not belong to this workspace");
        } else {
            println!("sparse Release plan does not match the target checkout");
        }
        ExitCode::from(2)
    }

    fn sparse_command(mode: &str) -> Result<Command> {
        let mut command = Command::new("python3");
        command
            .args(["-I", "-B", "-c", super::observer_script(), "prepare", mode])
            .arg(packaged_inputs()?)
            .arg(std::env::current_exe()?);
        Ok(command)
    }

    pub fn prepare_sparse(args: &[OsString]) -> ExitCode {
        let mode = match args {
            [mode] if mode == "production" => "production",
            [mode] if mode == "verification" => "verification",
            _ => {
                eprintln!("usage: prepare-sparse-base MODE");
                return ExitCode::from(2);
            }
        };
        let result = sparse_command(mode).and_then(|mut command| {
            let status = command.status()?;
            Ok(ExitCode::from(
                status
                    .code()
                    .unwrap_or_else(|| 128 + status.signal().unwrap_or(0)) as u8,
            ))
        });
        result.unwrap_or_else(|error| {
            eprintln!("prepare-sparse-base: {error}");
            ExitCode::from(2)
        })
    }

    pub fn prepare_release(args: &[OsString]) -> ExitCode {
        fn run(args: &[OsString]) -> Result<ExitCode> {
            use super::PrepareRoute;
            use std::{env, fs, io};

            let [driver] = args else {
                return Err("usage: prepare-release-compiler DRIVER".into());
            };
            let driver = fs::canonicalize(driver)?;
            let checkout = env::current_dir()?.canonicalize()?;
            let mode = env::var("LEAN_CACHE_MODE").unwrap_or_default();
            let mode = if mode.is_empty() { "production" } else { &mode };
            let verification = mode == "verification";
            let source = if verification {
                let reference = env::var("GITHUB_REF")?;
                let sha = env::var("GITHUB_SHA")?;
                if reference.is_empty() || sha.is_empty() {
                    return Err("verification requires GITHUB_REF and GITHUB_SHA".into());
                }
                Some((reference, sha))
            } else {
                None
            };
            let indexed = env::var_os("LEAN_CACHE_INDEXED").is_some_and(|v| v == "1");
            let configured = env::var_os("LEAN_CACHE_SPARSE_PLAN").is_some_and(|v| !v.is_empty());
            let marked = configured
                || match fs::symlink_metadata(checkout.join(".lake/lean-release-sparse-plan.json"))
                {
                    Ok(_) => true,
                    Err(error) if error.kind() == io::ErrorKind::NotFound => false,
                    Err(error) => return Err(error.into()),
                };
            let profile = driver.join("Meta/verified-release-compiler");
            let mut command = match super::prepare_route(
                marked,
                verification,
                indexed,
                checkout == driver,
                profile.join("mise.toml").is_file(),
            ) {
                PrepareRoute::Sparse => sparse_command(mode)?,
                PrepareRoute::Verified => {
                    let mut command = Command::new("mise");
                    command
                        .env("MISE_ACTIVATE_AGGRESSIVE", "1")
                        .arg("-C")
                        .arg(profile)
                        .args([
                            "exec",
                            "http:trureturing-compiled-judge-runtime",
                            "--",
                            "/usr/bin/env",
                            "-C",
                        ])
                        .arg(&checkout)
                        .args(["trureturing-compiled-judge-runtime", "--host-root"])
                        .arg(&checkout)
                        .arg("prepare-verified-release");
                    command
                }
                PrepareRoute::Publisher => {
                    let mut command = Command::new("bash");
                    command
                        .arg(driver.join("tools/scripts/worktree/lean-cache-publish.sh"))
                        .args([
                            "publish",
                            "--repository",
                            ".",
                            "--mode",
                            mode,
                            "--prepare-only",
                        ]);
                    if let Some((reference, sha)) = source {
                        command
                            .arg("--source-ref")
                            .arg(reference)
                            .arg("--source-commit")
                            .arg(sha);
                    }
                    if indexed {
                        command.arg("--indexed");
                    }
                    command
                }
            };
            Err(command
                .env("FULL_BUILD", "1")
                .env("PYTHONUNBUFFERED", "1")
                .env("STRATALINT_ACCEPT_COLD_BUILD", "1")
                .exec()
                .into())
        }
        run(args).unwrap_or_else(|error| {
            eprintln!("prepare-release-compiler: {error}");
            ExitCode::from(2)
        })
    }

    pub fn main(args: &[OsString], named: bool) -> ExitCode {
        report_selection(run(args, named, None), "verification")
    }

    fn report_selection(result: Result<ExitCode>, mode: &str) -> ExitCode {
        match result {
            Ok(code) => code,
            Err(e) => {
                println!(
                    "LEAN_CACHE_SELECT-BASE {}",
                    json!({"status": "failed", "reason": format!("{mode}: {e}")})
                );
                ExitCode::from(2)
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::{Result, select};
        use serde_json::{Value, json};

        #[test]
        fn marker_must_match_the_workspace_schema_and_checkout() {
            for (configured, schema, target, code) in [
                ("", "lean-release-sparse-plan-v1", "head", 0),
                ("marker", "lean-release-sparse-plan-v1", "head", 0),
                ("other", "lean-release-sparse-plan-v1", "head", 2),
                ("marker", "lean-release-sparse-plan-v2", "head", 2),
                ("marker", "lean-release-sparse-plan-v1", "other", 2),
            ] {
                let args = ["marker", configured, schema, "head", target].map(Into::into);
                assert_eq!(
                    super::check_marker(&args),
                    std::process::ExitCode::from(code)
                );
            }
            assert_eq!(super::check_marker(&[]), std::process::ExitCode::from(2));
        }

        fn run(events: &[Value], strict: bool) -> Result<(u8, String, String)> {
            run_with_scope(events, strict, true)
        }

        fn run_with_scope(
            events: &[Value],
            strict: bool,
            named: bool,
        ) -> Result<(u8, String, String)> {
            let mut stream = Vec::new();
            for event in events {
                serde_json::to_writer(&mut stream, event)?;
                stream.push(b'\n');
            }
            let mut commands = Vec::new();
            let (code, result) = select(&mut stream.as_slice(), &mut commands, strict, named)?;
            Ok((code, result, String::from_utf8(commands)?))
        }

        #[test]
        fn install_requires_selected_identity_and_routes_only_compatible_snapshots() {
            let manifest = json!({"kind":"manifest","producer":"base","digest":"manifest"});
            let result = json!({"kind":"result","code":0,"receipt":"final"});
            let failed = json!({"kind":"result","code":2,"receipt":"failure"});
            for (schema, native, requested, verified, actual, sparse_result, commands) in [
                (
                    "lean-release-seed-v6",
                    true,
                    true,
                    true,
                    "lake",
                    Some(true),
                    "inspect\nsparse\nfinish\n",
                ),
                (
                    "lean-release-seed-v6",
                    true,
                    true,
                    true,
                    "lake",
                    Some(false),
                    "inspect\nsparse\nfull\n",
                ),
                (
                    "lean-release-seed-v6",
                    false,
                    true,
                    true,
                    "lake",
                    None,
                    "inspect\nfull\n",
                ),
                (
                    "lean-release-seed-v6",
                    true,
                    false,
                    true,
                    "lake",
                    None,
                    "inspect\nfull\n",
                ),
                (
                    "lean-release-seed-v5",
                    true,
                    true,
                    true,
                    "lake",
                    None,
                    "inspect\nfull\n",
                ),
                (
                    "lean-release-seed-v4",
                    true,
                    true,
                    true,
                    "other",
                    None,
                    "inspect\nfull\n",
                ),
                (
                    "lean-release-seed-v6",
                    true,
                    true,
                    false,
                    "lake",
                    None,
                    "inspect\nmiss\n",
                ),
                (
                    "lean-release-seed-v5",
                    true,
                    true,
                    true,
                    "other",
                    None,
                    "inspect\nmiss\n",
                ),
            ] {
                let mut events = vec![
                    manifest.clone(),
                    json!({"kind":"install_inputs","schema":schema,
                    "verified":verified,"expected":"lake","actual":actual,"native":native,"sparse":requested}),
                ];
                if let Some(installed) = sparse_result {
                    events.push(json!({"kind":"sparse","installed":installed}));
                }
                events.push(result.clone());
                let bytes = events
                    .iter()
                    .map(Value::to_string)
                    .collect::<Vec<_>>()
                    .join("\n");
                let mut output = Vec::new();
                assert_eq!(
                    super::installation(&mut bytes.as_bytes(), &mut output, "base", "manifest")
                        .unwrap()
                        .0,
                    0
                );
                assert_eq!(String::from_utf8(output).unwrap(), commands);
            }
            for (producer, digest) in [("different", "manifest"), ("base", "different")] {
                let bytes = format!("{manifest}\n{failed}\n");
                let mut output = Vec::new();
                assert_eq!(
                    super::installation(&mut bytes.as_bytes(), &mut output, producer, digest)
                        .unwrap()
                        .0,
                    2
                );
                assert_eq!(output, b"reject\n");
            }
        }

        #[test]
        fn general_lookup_accepts_legacy_and_checks_lake_for_indexed_archives() {
            for (schema, verified, actual, expected_command) in [
                ("lean-release-seed-v4", true, "different", "finish"),
                ("lean-release-seed-v4", false, "", "next"),
                ("lean-release-seed-v5", true, "lake", "finish"),
                ("lean-release-seed-v5", true, "different", "next"),
                ("lean-release-seed-v6", true, "lake", "finish"),
            ] {
                let mut events = vec![
                    json!({"kind":"source","scope":"","commit":"head"}),
                    json!({"kind":"candidate","schema":schema,"scope":"a different namespace","producer":"prior"}),
                    json!({"kind":"observed","verified":verified,"expected":"lake","actual":actual}),
                ];
                if expected_command == "next" {
                    events.push(json!({"kind":"end"}));
                }
                events.push(json!({"kind":"result","code":0,"receipt":"finished"}));
                let (code, _, commands) = run_with_scope(&events, true, false).unwrap();
                assert_eq!(code, 0);
                assert_eq!(
                    commands.lines().take(2).collect::<Vec<_>>(),
                    ["inspect", expected_command]
                );
            }
        }

        #[test]
        fn selects_the_first_verified_volume_from_the_named_namespace() {
            let source = "a10e25472bbceb8d3078e923a8969612f0561021";
            let producer = "310894667554b636ea4aea3401f7cb86ab9c91cf";
            let scope = "native31553-310894667554";
            let start = json!({"kind":"source","scope":scope,"commit":source});
            let candidate = |schema, scope, producer| {
                json!({"kind":"candidate","schema":schema,
                                                         "scope":scope,"producer":producer})
            };
            let observed = |verified, actual| json!({"kind":"observed","verified":verified,"expected":"lake","actual":actual});
            let physical = "lean-release-seed-v6";
            let events = [
                start,
                candidate("lean-release-seed-v5", scope, producer),
                candidate(physical, "other", producer),
                candidate(physical, scope, source),
                candidate(physical, scope, producer),
                observed(false, ""),
                candidate(physical, scope, producer),
                observed(true, "different"),
                candidate(physical, scope, producer),
                observed(true, "lake"),
                json!({"kind":"result","code":0,"receipt":"selected previously published fixture"}),
            ];
            let (code, _, commands) = run(&events, true).unwrap();
            assert_eq!(code, 0);
            assert_eq!(
                commands,
                "next\nnext\nnext\ninspect\nnext\ninspect\nnext\ninspect\nfinish\n"
            );
            let same = [
                events[0].clone(),
                events[3].clone(),
                events[9].clone(),
                events[10].clone(),
            ];
            assert_eq!(run(&same, false).unwrap().2, "inspect\nfinish\n");
        }

        #[test]
        fn distinguishes_exhaustion_from_invalid_or_incomplete_observations() {
            let start = json!({"kind":"source","commit":"head","scope":"handoff-38586"});
            let end = json!({"kind":"end"});
            let success = json!({"kind":"result","code":0,"receipt":"miss"});
            let error = json!({"kind":"result","code":2,"receipt":"invalid publisher"});
            assert_eq!(
                run(&[start.clone(), end.clone(), success.clone()], false).unwrap(),
                (0, "miss".into(), "miss\n".into())
            );
            assert_eq!(
                run(&[error], false).unwrap(),
                (2, "invalid publisher".into(), String::new())
            );
            assert!(run(&[success.clone()], false).is_err());
            assert!(run(&[start.clone(), success], false).is_err());
            assert!(run(&[start, end], false).is_err());
        }
    }
}
