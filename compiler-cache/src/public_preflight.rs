//! The Make publisher uses the observed install lock and resolved package list before rejecting a public write.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn observer() -> &'static str {
    include_str!("../public_preflight.py")
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use crate::publication_policy::{
        PublicPreflight, commit_id, public_preflight, resolved_mathlib,
    };
    use serde::Deserialize;
    use std::ffi::OsString;
    use std::io::{self, BufRead, Write};
    use std::os::unix::process::CommandExt;
    use std::process::{Command, ExitCode};

    #[derive(Deserialize)]
    struct Package {
        name: Vec<u8>,
        revision: Vec<u8>,
    }

    fn decide(
        reference: &std::ffi::OsStr,
        source: &std::ffi::OsStr,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let destination = std::env::var_os("STRATALINT_CACHE_REPO")
            .unwrap_or_else(|| "the-omega-institute/trureturing".into());
        let shared = destination
            .as_encoded_bytes()
            .eq_ignore_ascii_case(b"the-omega-institute/trureturing");
        let explicit = !reference.is_empty() || !source.is_empty();
        match public_preflight(shared, explicit, false, false, false) {
            PublicPreflight::WrongDestination => {
                println!("public production preflight requires the shared destination")
            }
            PublicPreflight::ExplicitSource => {
                println!("explicit source parameters require verification mode")
            }
            PublicPreflight::ReadManifest => {
                println!("read-manifest");
                io::stdout().flush()?;
                let mut input = String::new();
                io::stdin().lock().read_line(&mut input)?;
                let packages: Option<Vec<Package>> = serde_json::from_str(&input)?;
                let valid = packages.as_deref().is_some_and(|rows| {
                    let names: Vec<_> = rows.iter().map(|row| row.name.as_slice()).collect();
                    resolved_mathlib(&names).is_some_and(|i| commit_id(&rows[i].revision))
                });
                match public_preflight(shared, explicit, true, packages.is_some(), valid) {
                    PublicPreflight::MalformedPackages => {
                        println!("manifest packages must be an array of objects")
                    }
                    PublicPreflight::InvalidMathlib => println!(
                        "manifest requires exactly one mathlib package with a resolved 40-hex revision"
                    ),
                    PublicPreflight::SharedPublication => {
                        println!("shared Lean cache publication requires Cache Release Publish")
                    }
                    _ => return Err("unexpected public preflight after reading manifest".into()),
                }
            }
            _ => return Err("unexpected public preflight before reading manifest".into()),
        }
        Ok(())
    }

    pub fn run(args: &[OsString], internal: bool) -> ExitCode {
        if internal {
            let [reference, source] = args else {
                return ExitCode::from(2);
            };
            return match decide(reference, source) {
                Ok(()) => ExitCode::SUCCESS,
                Err(error) => {
                    eprintln!("{error}");
                    ExitCode::from(2)
                }
            };
        }
        let [root, reference, source] = args else {
            eprintln!("public-production-preflight requires REPOSITORY SOURCE_REF SOURCE_COMMIT");
            return ExitCode::from(2);
        };
        let exe = match std::env::current_exe() {
            Ok(exe) => exe,
            Err(error) => {
                eprintln!("could not locate public cache preflight: {error}");
                return ExitCode::from(2);
            }
        };
        let error = Command::new("python3")
            .args(["-I", "-B", "-c", super::observer()])
            .arg(exe)
            .args([root, reference, source])
            .exec();
        eprintln!("could not observe public cache preflight: {error}");
        ExitCode::from(2)
    }
}
