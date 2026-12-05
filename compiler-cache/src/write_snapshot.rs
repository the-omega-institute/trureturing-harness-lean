//! The checkout supplies staged archives and observes the remote draft, recovery and final read-back.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn observer_script() -> &'static str {
    include_str!("../write_snapshot.py")
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use serde::Deserialize;
    use std::ffi::OsString;
    use std::io::{self, BufRead, Write};
    use std::os::unix::process::CommandExt;
    use std::process::{Command, ExitCode};

    #[derive(Deserialize)]
    #[serde(tag = "observed", rename_all = "snake_case", deny_unknown_fields)]
    enum Observation {
        Staged {
            tag: String,
            bytes: u64,
        },
        Draft {
            tag: String,
            id: u64,
            draft: bool,
        },
        Scoped {
            modules: u64,
            bytes: u64,
            identical: bool,
        },
        Restored {
            installed: bool,
        },
        Published {
            tag: String,
            draft: bool,
            confirmed: bool,
            physical: bool,
            previous: String,
        },
    }

    fn receive(input: &mut impl BufRead) -> Result<Observation, Box<dyn std::error::Error>> {
        let mut line = String::new();
        if input.read_line(&mut line)? == 0 {
            return Err("verification writer lost its observation".into());
        }
        Ok(serde_json::from_str(&line)?)
    }

    fn send(output: &mut impl Write, command: &str) -> io::Result<()> {
        writeln!(output, "{command}")?;
        output.flush()
    }

    fn sequence() -> Result<(), Box<dyn std::error::Error>> {
        use crate::publication_policy::*;
        let (mut input, mut output) = (io::stdin().lock(), io::stdout().lock());
        let Observation::Staged {
            tag,
            bytes: archive,
        } = receive(&mut input)?
        else {
            return Err("expected the staged verification snapshot".into());
        };
        if tag.is_empty() || archive == 0 {
            return Err("empty staged verification snapshot".into());
        }
        send(&mut output, "upload-draft")?;
        let Observation::Draft {
            id,
            tag: actual,
            draft,
        } = receive(&mut input)?
        else {
            return Err("expected the uploaded Release draft".into());
        };
        let identified = verification_draft(tag.as_bytes(), actual.as_bytes(), id, draft);
        if !identified {
            return Err("uploaded Release draft identity is unavailable".into());
        }
        send(&mut output, "restore-scoped")?;
        let Observation::Scoped {
            modules,
            bytes,
            identical,
        } = receive(&mut input)?
        else {
            return Err("expected the scoped verification restore".into());
        };
        if modules == 0 || bytes == 0 || bytes >= archive {
            return Err("indexed verification did not restore a strict subset".into());
        }
        if !identical {
            return Err("scoped restore bytes differ from the producer".into());
        }
        send(&mut output, "restore-full")?;
        let Observation::Restored { installed } = receive(&mut input)? else {
            return Err("expected the full verification restore".into());
        };
        if !promote_verification(identified, modules, bytes, archive, identical, installed) {
            return Err("native verification did not install the remote build".into());
        }
        send(&mut output, "promote")?;
        let Observation::Published {
            tag: actual,
            draft,
            confirmed,
            physical,
            previous,
        } = receive(&mut input)?
        else {
            return Err("expected the published snapshot read-back".into());
        };
        if !confirmed || draft || tag != actual {
            return Err("new snapshot is not readable as published".into());
        }
        let retire = retire_verification(
            tag.as_bytes(),
            actual.as_bytes(),
            draft,
            confirmed,
            physical,
            previous.as_bytes(),
        );
        send(&mut output, if retire { "retire" } else { "finish" })?;
        Ok(())
    }

    pub fn run(args: &[OsString], internal: bool) -> ExitCode {
        if internal && args.is_empty() {
            return match sequence() {
                Ok(()) => ExitCode::SUCCESS,
                Err(error) => {
                    eprintln!("{error}");
                    ExitCode::FAILURE
                }
            };
        }
        let [root, reference, source] = args else {
            eprintln!("publish-verified-indexed requires REPOSITORY SOURCE_REF SOURCE_SHA");
            return ExitCode::from(2);
        };
        if internal {
            return ExitCode::from(2);
        }
        let executable = match std::env::current_exe() {
            Ok(path) => path,
            Err(error) => {
                eprintln!("{error}");
                return ExitCode::from(2);
            }
        };
        let error = Command::new("python3")
            .args(["-I", "-B", "-c", super::observer_script()])
            .arg(executable)
            .args([root, reference, source])
            .exec();
        eprintln!("could not run verification snapshot observations: {error}");
        ExitCode::from(2)
    }
}
