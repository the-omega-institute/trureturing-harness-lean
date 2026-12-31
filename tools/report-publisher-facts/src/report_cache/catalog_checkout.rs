//! Resolve missing Report catalog siblings through the pinned checkout reader.
#![cfg(not(verus_keep_ghost))]
use super::{batch::canonical, catalog_policy::starts_object};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs, io,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Rows = BTreeMap<String, BTreeMap<String, Value>>;
type Keys = BTreeMap<String, Option<String>>;

const HOST: &str = "TRURETURING_CACHE_RUNTIME_HOST";
const FILES: &str = "TRURETURING_CACHE_RUNTIME_FILES";

#[derive(Deserialize)]
struct Reply {
    targets: Rows,
}

#[derive(Serialize)]
struct Checkout<'a> {
    requested: Vec<&'a str>,
    restore_only: bool,
    scope_roots: BTreeSet<&'a str>,
    targets: Rows,
}

pub(super) fn supplement(root: &Path, manifest: &Path, missing: &[String]) -> Result<Keys> {
    let reader = env::var_os("TRURETURING_REPORT_TARGETS").map(PathBuf::from);
    checkout(reader.as_deref(), root, manifest, missing, Command::output)
}

fn checkout(
    reader: Option<&Path>,
    root: &Path,
    manifest: &Path,
    missing: &[String],
    mut run: impl FnMut(&mut Command) -> io::Result<Output>,
) -> Result<Keys> {
    let reader = reader
        .filter(|path| path.is_absolute())
        .ok_or("TRURETURING_REPORT_TARGETS must be an absolute path")?;
    let mut read = |command: &mut Command| -> Result<Rows> {
        let output = run(command.current_dir(root).stderr(Stdio::inherit()))?;
        if !output.status.success() {
            return Err(format!("Report checkout reader failed: {}", output.status).into());
        }
        if !starts_object(&output.stdout) {
            return Err("Expected a checkout response object".into());
        }
        Ok(serde_json::from_slice::<Reply>(&output.stdout)?.targets)
    };

    // The compiler needs the ignored Inspector sources from the hosted runtime.
    let targets = read(
        Command::new(reader)
            .arg("compiler-source-keys")
            .env(HOST, root.canonicalize()?)
            .env(
                FILES,
                fs::read_to_string(manifest)?
                    .replace("\r\n", "\n")
                    .replace('\r', "\n"),
            ),
    )?;
    let mut requested: Vec<_> = missing.iter().map(String::as_str).collect();
    requested.sort_unstable();
    let directory = tempfile::tempdir()?;
    let request = std::path::absolute(directory.path())?.join("checkout.json");
    fs::write(
        &request,
        canonical(Checkout {
            scope_roots: requested.iter().copied().collect(),
            requested,
            restore_only: true,
            targets,
        })?,
    )?;
    let rows = read(
        Command::new(reader)
            .arg("checkout-report-targets")
            .arg(request)
            .env_remove(HOST)
            .env_remove(FILES),
    )?;

    // The caller intersects the full projection with the recorded catalog.
    rows.into_iter()
        .map(|(name, mut row)| {
            let key = match row.remove("key") {
                Some(Value::String(key)) => Some(key),
                Some(Value::Null) | None => None,
                _ => return Err("Invalid Report checkout key".into()),
            };
            Ok((name, key))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{ffi::OsStr, os::unix::process::ExitStatusExt, process::ExitStatus};

    const READER: &str = "/pinned/trureturing-compiler-publication";
    const COMPILER: &str = concat!(
        r#"{"modules":{},"targets":{"Ω":{"key":"c","deps":["B"]},"#,
        r#""B":{"key":"b","deps":[]},"A":{"key":"a","deps":[]}}}"#
    );
    const REPORT: &str = concat!(
        r#"{"targets":{"A":{"key":null},"B":{"key":"b"},"Ω":{"key":"report"},"Other":{}},"#,
        r#""reported":{},"utilities":{},"scope_roots":["A","B","Ω"]}"#
    );

    fn reply(code: i32, body: &str) -> Output {
        Output {
            status: ExitStatus::from_raw(code << 8),
            stdout: body.as_bytes().to_vec(),
            stderr: b"reader diagnostic".to_vec(),
        }
    }

    #[test]
    fn scoped_checkout_preserves_compiler_rows_and_nullable_keys() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("host");
        fs::create_dir(&root)?;
        let root = root.join("../host");
        let manifest = dir.path().join("runtime-files.txt");
        fs::write(&manifest, "Inspector.lean\r\nOther.lean\r")?;
        let missing = ["Ω".into(), "A".into(), "A".into()];
        let mut request = PathBuf::new();
        let mut calls = 0;
        let keys = checkout(Some(Path::new(READER)), &root, &manifest, &missing, |cmd| {
            calls += 1;
            assert_eq!(cmd.get_program(), OsStr::new(READER));
            assert_eq!(cmd.get_current_dir(), Some(root.as_path()));
            let args: Vec<_> = cmd.get_args().collect();
            let vars: BTreeMap<_, _> = cmd.get_envs().collect();
            if calls == 1 {
                assert_eq!(args, [OsStr::new("compiler-source-keys")]);
                assert_eq!(
                    vars[OsStr::new(HOST)],
                    Some(root.canonicalize()?.as_os_str())
                );
                assert_eq!(
                    vars[OsStr::new(FILES)],
                    Some(OsStr::new("Inspector.lean\nOther.lean\n"))
                );
                return Ok(reply(0, COMPILER));
            }
            assert_eq!(calls, 2);
            assert_eq!(args.len(), 2);
            assert_eq!(args[0], OsStr::new("checkout-report-targets"));
            assert_eq!(vars[OsStr::new(HOST)], None);
            assert_eq!(vars[OsStr::new(FILES)], None);
            request = PathBuf::from(args[1]);
            assert!(request.is_absolute());
            assert_eq!(request.file_name(), Some(OsStr::new("checkout.json")));
            assert_eq!(
                fs::read_to_string(&request)?,
                concat!(
                    r#"{"requested":["A","A","\u03a9"],"restore_only":true,"scope_roots":["A","\u03a9"],"#,
                    r#""targets":{"A":{"deps":[],"key":"a"},"B":{"deps":[],"key":"b"},"#,
                    r#""\u03a9":{"deps":["B"],"key":"c"}}}"#,
                    "\n"
                )
            );
            Ok(reply(0, REPORT))
        })?;
        assert_eq!(calls, 2);
        assert!(!request.parent().unwrap().exists());
        assert_eq!(
            keys,
            BTreeMap::from([
                ("A".into(), None),
                ("B".into(), Some("b".into())),
                ("Ω".into(), Some("report".into())),
                ("Other".into(), None),
            ])
        );
        Ok(())
    }

    #[test]
    fn missing_binding_or_manifest_never_starts_a_reader() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let manifest = root.join("runtime-files.txt");
        let unused =
            |_: &mut Command| -> io::Result<Output> { panic!("unexpected checkout command") };
        let names = ["A".into()];
        assert!(checkout(Some(Path::new(READER)), root, &manifest, &names, unused).is_err());
        fs::write(&manifest, "")?;
        for reader in [None, Some(Path::new("trureturing-compiler-publication"))] {
            assert!(checkout(reader, root, &manifest, &names, unused).is_err());
        }
        Ok(())
    }

    #[test]
    fn failed_or_malformed_replies_stop_at_the_failing_command() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let manifest = root.join("runtime-files.txt");
        fs::write(&manifest, "Inspector.lean\n")?;
        let reader = Some(Path::new(READER));
        let names = ["A".into()];
        for (step, code, body) in [
            (1, 1, COMPILER),
            (1, 0, r#"[{"A":{}}]"#),
            (1, 0, r#"{"targets":[]}"#),
            (2, 1, REPORT),
            (2, 0, "{}"),
            (2, 0, r#"{"targets":{"A":[]}}"#),
            (2, 0, r#"{"targets":{"A":{"key":false}}}"#),
            (2, 0, r#"{"targets":{}} {}"#),
        ] {
            let mut calls = 0;
            let mut request = None;
            let result = checkout(reader, root, &manifest, &names, |cmd| {
                calls += 1;
                if calls == 2 {
                    request = cmd.get_args().nth(1).map(PathBuf::from);
                }
                Ok(if calls == step {
                    reply(code, body)
                } else {
                    reply(0, COMPILER)
                })
            });
            assert!(result.is_err(), "step {step}, status {code}, body {body}");
            assert_eq!(calls, step);
            if step == 2 {
                assert!(!request.unwrap().parent().unwrap().exists());
            }
        }
        Ok(())
    }
}
