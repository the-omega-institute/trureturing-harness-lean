//! Rust owns the v4 transaction. The release supplies the pinned Lake and GitHub observers.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn observer() -> &'static str {
    include_str!("../custom_v4.py")
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use crate::publication_policy::{
        CustomAction, CustomObservation, custom_v4_failure, custom_v4_next,
    };
    use std::ffi::OsString;
    use std::io::{self, BufRead, Write};
    use std::os::unix::process::CommandExt;
    use std::process::{Command, ExitCode};

    fn sequence(candidate: bool) -> Result<(), Box<dyn std::error::Error>> {
        use CustomAction::*;
        let mut phase = CheckSource;
        let mut input = io::stdin().lock();
        loop {
            let mut row = String::new();
            if input.read_line(&mut row)? == 0 {
                return if matches!(
                    phase,
                    RefuseDraft | RefuseExisting | Exists | Prune | Recovered
                ) {
                    Ok(())
                } else {
                    Err("incomplete custom publication observations".into())
                };
            }
            let observed: CustomObservation = serde_json::from_str(&row)?;
            if matches!(observed, CustomObservation::Failed) {
                println!("{}", custom_v4_failure(&phase, candidate));
                return Ok(());
            }
            phase = custom_v4_next(&phase, &observed, candidate);
            let command = match phase {
                Inspect => "inspect-release",
                RefuseDraft => "refuse-draft",
                RefuseExisting => "refuse-existing",
                ValidateExisting => "validate-existing",
                Exists => "exists",
                Pack => "pack",
                Create => "create",
                Upload => "upload",
                Promote => "promote",
                ReadBack => "read-back",
                Recover => "recover",
                Recovered => "finish",
                Prune => "prune",
                Invalid | CheckSource => {
                    return Err("unexpected custom publication observation".into());
                }
            };
            println!("{command}");
            io::stdout().flush()?;
        }
    }

    pub fn run(args: &[OsString], internal: bool, candidate: bool) -> ExitCode {
        if internal && args.is_empty() {
            return match sequence(candidate) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("{e}");
                    ExitCode::from(2)
                }
            };
        }
        let [root, reference, source] = args else {
            let command = if candidate {
                "publish-candidate-v4"
            } else {
                "publish-custom-v4"
            };
            eprintln!("{command} requires REPOSITORY SOURCE_REF SOURCE_COMMIT");
            return ExitCode::from(2);
        };
        let exe = match std::env::current_exe() {
            Ok(v) => v,
            Err(e) => {
                eprintln!("{e}");
                return ExitCode::from(2);
            }
        };
        let e = Command::new("python3")
            .args(["-I", "-B", "-c", super::observer()])
            .arg(exe)
            .arg(if candidate { "candidate" } else { "production" })
            .args([root, reference, source])
            .exec();
        eprintln!("could not start v4 publication observations: {e}");
        ExitCode::from(2)
    }
}
