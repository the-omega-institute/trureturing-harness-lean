#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[path = "../operation_budget.rs"]
mod operation_budget;
#[path = "../route_policy.rs"]
mod route_policy;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/fixtures/fetch_commands.rs"]
mod fetch_commands;

#[cfg(not(verus_keep_ghost))]
use {
    route_policy::{Checkout, Profile, Reader, Route},
    serde_json::{Value, json},
    std::{
        env,
        ffi::{OsStr, OsString},
        io,
        os::unix::process::CommandExt,
        path::Path,
        process::{Command, ExitCode, Output},
    },
};

#[cfg(not(verus_keep_ghost))]
const TIMEOUT: &str = "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS";

// CI installs these exact adapter sources beside the native executables.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn package_scripts(destination: &std::path::Path) -> std::io::Result<()> {
    let scripts: &[(&str, &[u8])] = &[
        ("fetch.py", include_bytes!("../../fetch.py")),
        ("exact.py", include_bytes!("../../exact.py")),
        ("restore.py", include_bytes!("../../restore.py")),
        ("report.py", include_bytes!("../../report.py")),
        (
            "ModuleArtifactHashes.lean",
            include_bytes!("../../ModuleArtifactHashes.lean"),
        ),
    ];
    for (name, bytes) in scripts {
        std::fs::write(destination.join(name), bytes)?;
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn selects_the_numeric_release_operation_budget() {
    use operation_budget::operation_timeout;

    assert_eq!(operation_timeout(None), Some(1800));
    for (input, seconds) in [
        (b"1".as_slice(), 1),
        (b"00001", 1),
        (b"21600", 21600),
        (b"00021600", 21600),
    ] {
        assert_eq!(operation_timeout(Some(input)), Some(seconds));
    }
    for input in [
        b"".as_slice(),
        b"0",
        b"00000",
        b"21601",
        b"99999999999999999999",
        b"+1",
        b"1\n",
        "１".as_bytes(),
        &[0xff],
    ] {
        assert_eq!(operation_timeout(Some(input)), None);
    }
    // The Python adapter applies the active interpreter's digit limit.
    let leading_zeros = format!("{}1", "0".repeat(5000));
    assert_eq!(operation_timeout(Some(leading_zeros.as_bytes())), Some(1));
}

#[cfg(not(verus_keep_ghost))]
struct Request<'a> {
    root: &'a Path,
    tag: &'a str,
    targets: Vec<&'a OsStr>,
    refresh: bool,
    reader: Reader,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Request<'a> {
    fn parse(args: &'a [OsString], repo: Option<&OsStr>) -> Option<Self> {
        let value = |arg: &'a OsStr| {
            (!arg.is_empty() && !arg.as_encoded_bytes().starts_with(b"--")).then_some(arg)
        };
        let mut args = args.iter().map(OsString::as_os_str).peekable();
        let reentry = args
            .next_if(|arg| *arg == "--compatibility-reader")
            .is_some();
        let mut root = None;
        let mut tag = None;
        let mut targets = Vec::new();
        let mut refresh = false;
        let mut production = true;
        let mut indexed = false;
        let mut source_override = false;
        while let Some(arg) = args.next() {
            match arg.to_str()? {
                "--repository" if root.is_none() => root = Some(Path::new(value(args.next()?)?)),
                "--mode" => production &= args.next()? == "production",
                "--tag" if tag.is_none() => tag = Some(args.next()?.to_str()?),
                "--target" => targets.push(value(args.next()?)?),
                "--source-ref" | "--source-commit" => source_override |= !args.next()?.is_empty(),
                "--indexed" => indexed = true,
                "--refresh-stale" => refresh = true,
                _ => return None,
            }
        }
        let tag = tag.unwrap_or_default();
        let reader = route_policy::select(
            production,
            indexed,
            source_override,
            repo.is_none_or(|v| v == "the-omega-institute/trureturing"),
            tag.as_bytes(),
            targets.len(),
            reentry,
        )?;
        Some(Self {
            root: root.unwrap_or(Path::new(".")),
            tag,
            targets,
            refresh,
            reader,
        })
    }
}

#[cfg(not(verus_keep_ghost))]
fn checkout(
    root: &Path,
    tag: &str,
    mut output: impl FnMut(&mut Command) -> io::Result<Output>,
) -> io::Result<Checkout> {
    let root = root.canonicalize()?;
    let mut git = |args: &[&str]| -> io::Result<String> {
        let result = output(
            Command::new("git")
                .arg("-C")
                .arg(&root)
                .arg("rev-parse")
                .args(args),
        )?;
        if !result.status.success() {
            return Err(io::Error::other(String::from_utf8_lossy(&result.stderr)));
        }
        Ok(String::from_utf8(result.stdout)
            .map_err(io::Error::other)?
            .trim_end()
            .to_owned())
    };
    let at_root = Path::new(&git(&["--show-toplevel"])?) == root;
    let common = git(&["--path-format=absolute", "--git-common-dir"])?;
    let linked = git(&["--absolute-git-dir"])? != common;
    let head = git(&["--verify", "HEAD"])?;
    Ok(Checkout {
        at_root,
        ci: env::var_os("GITHUB_ACTIONS").is_some_and(|v| v == "true"),
        linked,
        seeded: env::var("STRATALINT_ACTIONS_CACHE_SEEDED")
            .is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true")),
        producer: route_policy::addressed_tag(tag.as_bytes(), Some(head.as_bytes())),
    })
}

#[cfg(not(verus_keep_ghost))]
fn reader_command(
    reader: Reader,
    executable: &Path,
    request: &Request,
    args: &[OsString],
    timeout: Option<&OsStr>,
) -> io::Result<Command> {
    let raw = timeout.map(OsStr::as_encoded_bytes);
    let seconds = operation_budget::operation_timeout(raw)
        .ok_or_else(|| io::Error::other(format!("{TIMEOUT} must be 1..21600")))?;
    let component = executable
        .parent()
        .ok_or_else(|| io::Error::other("missing installation directory"))?;
    match reader {
        Reader::Local => {
            let mut command = Command::new(component.join("trureturing-compiler-publication"));
            command
                .current_dir(request.root)
                .arg("fetch-local-compiler")
                .arg(request.tag)
                .arg(if request.refresh { "refresh" } else { "keep" })
                .args(&request.targets);
            Ok(command)
        }
        Reader::Addressed => {
            let mut command = Command::new("python3");
            command
                .arg(component.join("fetch.py"))
                .arg(request.root)
                .arg(request.tag)
                .arg(request.targets[0])
                .arg(seconds.to_string())
                .arg(raw.map_or(0, <[u8]>::len).to_string())
                .arg(executable)
                .args(args);
            Ok(command)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn receipt(record: Value) {
    println!("LEAN_CACHE_FETCH {record}");
}

#[cfg(not(verus_keep_ghost))]
fn run() -> io::Result<ExitCode> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args.len() == 2 && args[0] == "--package-scripts" {
        package_scripts(Path::new(&args[1]))?;
        return Ok(ExitCode::SUCCESS);
    }
    let req = Request::parse(&args, env::var_os("STRATALINT_CACHE_REPO").as_deref())
        .ok_or_else(|| io::Error::other("expected an indexed production fetch"))?;
    let route = route_policy::route(
        req.reader,
        || checkout(req.root, req.tag, Command::output),
        || {
            Ok(Profile {
                registered: req
                    .root
                    .join("Meta/checkpoint-workspace/mise.toml")
                    .is_file(),
                archive: req.root.join("Meta/tools-release.json").try_exists()?,
            })
        },
    )?;
    let reason = match route {
        Route::Unregistered => {
            return Err(io::Error::other("expected a registered local checkout"));
        }
        Route::NotRoot => return Err(io::Error::other("expected repository root")),
        Route::SkipCi => "CI does not consume Release seeds",
        Route::SkipSeeded => "Actions supplied an applicable seed",
        Route::RefuseLinked => {
            receipt(
                json!({"status":"refused", "reason":"linked worktree: release archive disabled"}),
            );
            return Ok(ExitCode::FAILURE);
        }
        Route::Read(reader) => {
            // The writer guard and its children must receive cancellation directly.
            return Err(reader_command(
                reader,
                &env::current_exe()?,
                &req,
                &args,
                env::var_os(TIMEOUT).as_deref(),
            )?
            .exec());
        }
    };
    receipt(json!({"status":"skipped", "reason":reason}));
    Ok(ExitCode::SUCCESS)
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    run().unwrap_or_else(|error| {
        receipt(json!({"status":"miss","reason":error.to_string()}));
        ExitCode::FAILURE
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::process::ExitStatusExt;
    use std::process::ExitStatus;

    const HEAD: &str = "0123456789abcdef0123456789abcdef01234567";
    const TAG: &str = "lean-modules-0123456789abcdef0123456789abcdef01234567";
    const MODULE: &str = "D5.S0.Example";

    #[test]
    fn rejects_unsupported_requests_before_checkout() {
        for args in [
            &["--mode", "production"][..],
            &["--indexed", "--mode", "candidate", "--mode", "production"],
            &["--indexed", "--source-ref", "dev", "--source-ref", ""],
            &["--indexed", "--source-commit", HEAD],
            &["--indexed", "--approved-tag", TAG],
            &["--indexed", "--target", "--approved-producer"],
            &["--indexed", "--local-assets", "."],
            &["--indexed", "--tag", "lean-modules-short"],
            &[
                "--indexed",
                "--tag",
                &format!("lean-modules-{}", HEAD.to_uppercase()),
            ],
            &["--indexed", "--tag", TAG, "--tag", ""],
            &["--indexed", "--target"],
            &[
                "--compatibility-reader",
                "--compatibility-reader",
                "--indexed",
            ],
        ] {
            let raw: Vec<_> = args.iter().map(OsString::from).collect();
            assert!(Request::parse(&raw, None).is_none(), "{args:?}");
        }
        assert!(Request::parse(&["--indexed".into()], Some(OsStr::new("other/repo"))).is_none());
    }

    fn primary() -> io::Result<Checkout> {
        Ok(Checkout {
            at_root: true,
            ci: false,
            linked: false,
            seeded: false,
            producer: true,
        })
    }

    fn current() -> io::Result<Profile> {
        Ok(Profile {
            registered: true,
            archive: false,
        })
    }

    #[test]
    fn preserves_make_arguments_and_rechecks_registration_on_reentry() {
        let exe = Path::new("/fixture/bin/trureturing-lean-cache-fetch");
        let mut args = [
            "--repository",
            "work tree",
            "--mode",
            "production",
            "--source-ref",
            "",
            "--source-commit",
            "",
            "--tag",
            TAG,
            "--refresh-stale",
            "--indexed",
            "--target",
            MODULE,
        ]
        .map(OsString::from)
        .to_vec();
        let req = Request::parse(&args, None).unwrap();
        let Route::Read(reader) =
            route_policy::route(req.reader, primary, || panic!("historical checkout")).unwrap()
        else {
            panic!()
        };
        assert!(reader_command(reader, exe, &req, &args, Some(OsStr::new("0"))).is_err());
        let command = reader_command(reader, exe, &req, &args, Some(OsStr::new("00001"))).unwrap();
        assert_eq!(command.get_program(), "python3");
        let mut expected = vec![
            "/fixture/bin/fetch.py",
            "work tree",
            TAG,
            MODULE,
            "1",
            "5",
            exe.to_str().unwrap(),
        ];
        expected.extend(args.iter().map(|a| a.to_str().unwrap()));
        assert!(command.get_args().eq(expected));

        args.insert(0, "--compatibility-reader".into());
        let req = Request::parse(&args, None).unwrap();
        for (registered, archive) in [(false, false), (true, true)] {
            let route = route_policy::route::<io::Error, _, _>(
                req.reader,
                || panic!("invalid profile"),
                || {
                    Ok(Profile {
                        registered,
                        archive,
                    })
                },
            )
            .unwrap();
            assert_eq!(route, Route::Unregistered);
        }
        let Route::Read(reader) = route_policy::route(req.reader, primary, current).unwrap() else {
            panic!()
        };
        let command = reader_command(reader, exe, &req, &args, None).unwrap();
        assert_eq!(
            command.get_program(),
            "/fixture/bin/trureturing-compiler-publication"
        );
        assert_eq!(command.get_current_dir(), Some(req.root));
        assert!(
            command
                .get_args()
                .eq(["fetch-local-compiler", TAG, "refresh", MODULE])
        );
    }

    #[test]
    fn recovers_from_git_failure_and_checks_the_actual_producer() {
        let root = env::temp_dir().canonicalize().unwrap();
        let mock = |status, head: &str| {
            checkout(&root, TAG, |command| {
                assert_eq!(command.get_program(), "git");
                let mut args = command.get_args();
                assert_eq!(args.next().unwrap(), "-C");
                assert_eq!(args.next().unwrap(), root.as_os_str());
                assert_eq!(args.next().unwrap(), "rev-parse");
                let query = args.map(|a| a.to_str().unwrap()).collect::<Vec<_>>();
                let (text, code) = match query.as_slice() {
                    ["--show-toplevel"] => (root.to_str().unwrap(), 0),
                    ["--path-format=absolute", "--git-common-dir"] | ["--absolute-git-dir"] => {
                        ("/fixture/.git", 0)
                    }
                    ["--verify", "HEAD"] => (head, status),
                    _ => panic!("unexpected Git query {query:?}"),
                };
                Ok(Output {
                    status: ExitStatus::from_raw(code << 8),
                    stdout: format!("{text}\n").into_bytes(),
                    stderr: if code == 0 {
                        vec![]
                    } else {
                        b"failed after HEAD".to_vec()
                    },
                })
            })
        };
        let run = |status, head: &str| {
            route_policy::route(
                Reader::Addressed,
                || {
                    let mut facts = mock(status, head)?;
                    facts.ci = false;
                    facts.seeded = false;
                    Ok(facts)
                },
                current,
            )
        };
        assert_eq!(run(23, HEAD).unwrap_err().to_string(), "failed after HEAD");
        assert_eq!(run(0, HEAD).unwrap(), Route::Read(Reader::Addressed));
        assert_eq!(run(0, &"f".repeat(40)).unwrap(), Route::Read(Reader::Local));
    }

    #[test]
    fn uses_the_local_reader_for_latest_and_multiple_targets() {
        for (argv, selection) in [
            (&["--indexed"][..], &["", "keep"][..]),
            (
                &["--indexed", "--tag", "", "--target", MODULE],
                &["", "keep", MODULE],
            ),
            (
                &[
                    "--indexed",
                    "--tag",
                    TAG,
                    "--target",
                    MODULE,
                    "--target",
                    "B",
                    "--refresh-stale",
                ],
                &[TAG, "refresh", MODULE, "B"],
            ),
        ] {
            let args = argv.iter().map(OsString::from).collect::<Vec<_>>();
            let req =
                Request::parse(&args, Some(OsStr::new("the-omega-institute/trureturing"))).unwrap();
            let Route::Read(reader) = route_policy::route(req.reader, primary, current).unwrap()
            else {
                panic!()
            };
            let exe = Path::new("/fixture/bin/trureturing-lean-cache-fetch");
            assert!(reader_command(reader, exe, &req, &args, Some(OsStr::new("21601"))).is_err());
            let command = reader_command(reader, exe, &req, &args, None).unwrap();
            assert!(
                command
                    .get_args()
                    .eq(std::iter::once("fetch-local-compiler").chain(selection.iter().copied()))
            );
        }
    }
}
