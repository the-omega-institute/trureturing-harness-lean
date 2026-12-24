#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod actions_identity;
mod actions_index;
mod actions_plan;
mod actions_scope;
// Exercise the private reader before changing the install transaction.
#[cfg(any(test, verus_keep_ghost))]
mod actions_stage;
mod leaf;
mod legacy_seed;
mod module_settings;
mod observer_io;
mod policy;
mod shard;

#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn admission_fixtures() -> &'static str {
    include_str!("../tests/admission.py")
}

#[cfg(test)]
fn fixture_json<T: serde::de::DeserializeOwned>(suite: &str, name: &str) -> T {
    let value = suite
        .lines()
        .find_map(|line| line.strip_prefix(name))
        .expect("missing command fixture");
    serde_json::from_str(value.trim_matches('\'')).expect("invalid command fixture")
}

#[cfg(test)]
#[test]
fn rejects_changed_archive_readings_from_command_suite() {
    use sha2::{Digest, Sha256};

    let [original, modified, empty]: [String; 3] =
        fixture_json(admission_fixtures(), "ADMISSION_ARCHIVES = ");
    let identity = policy::Identity {
        module: b"D5.Example".to_vec(),
        environment: b"lean".to_vec(),
        input: b"compiler input".to_vec(),
    };
    let members = [identity.module.clone()];
    let required_sha = format!("{:x}", Sha256::digest(&original));
    for (archive, accepted) in [(original.clone(), true), (modified, false), (empty, false)] {
        let sha = format!("{:x}", Sha256::digest(&archive));
        assert_eq!(
            policy::allow_restore(
                &identity,
                &identity,
                &members,
                required_sha.as_bytes(),
                sha.as_bytes(),
                original.len() as u64,
                archive.len() as u64,
            ),
            accepted
        );
    }
}

#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::fs::File;
#[cfg(not(verus_keep_ghost))]
use std::io::BufReader;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Request {
    module: String,
    environment: (String, Vec<String>, String),
    compiler_input: String,
}

#[cfg(not(verus_keep_ghost))]
impl Request {
    fn identity(self) -> Result<policy::Identity, serde_json::Error> {
        Ok(policy::Identity {
            module: self.module.into_bytes(),
            environment: serde_json::to_vec(&self.environment)?,
            input: self.compiler_input.into_bytes(),
        })
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, PartialEq)]
struct Publication {
    schema: String,
    kind: String,
    version: String,
    source: String,
    mathlib: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Target {
    key: String,
    compiler_input: Option<String>,
    shard: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Shard {
    artifact_kind: String,
    members: Vec<String>,
    origins: Option<serde_json::Value>,
    group: Option<String>,
    bytes: u64,
    sha256: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Index {
    #[serde(flatten)]
    publication: Publication,
    targets: BTreeMap<String, Target>,
    shards: BTreeMap<String, Shard>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct CompilerDag {
    environment: (String, Vec<String>, String),
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct CompilerPlan {
    #[serde(flatten)]
    publication: Publication,
    compiler_dag: CompilerDag,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct FileInput {
    kind: String,
    path: String,
    presence: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Observation {
    presence: String,
    sha256: String,
    length: u64,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct MeasuredFile {
    declaration: FileInput,
    observation: Observation,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct CachePlan {
    schema: String,
    consumer: String,
    inputs: BTreeMap<String, serde_json::Value>,
}

#[cfg(not(verus_keep_ghost))]
fn read<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T, Box<dyn Error>> {
    Ok(serde_json::from_reader(BufReader::new(File::open(path)?))?)
}

#[cfg(not(verus_keep_ghost))]
fn digest(text: &str) -> bool {
    text.len() == 64
        && text
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}

#[cfg(not(verus_keep_ghost))]
fn admit(
    req: &Path,
    index: &Path,
    plan: &Path,
    observation: &Path,
) -> Result<(String, Index), Box<dyn Error>> {
    let request: Request = read(req)?;
    let index: Index = read(index)?;
    let compiler: CompilerPlan = read(plan)?;
    let cache: CachePlan = read(observation)?;
    if index.publication != compiler.publication
        || index.publication.schema != "lean-module-shards-v1"
        || index.publication.kind != "compiler"
        || index.publication.version.is_empty()
        || request.module.is_empty()
        || request.environment.0.is_empty()
        || !digest(&request.compiler_input)
    {
        return Err("invalid compiler publication or current module inputs".into());
    }
    if cache.schema != "chrono-cache-plan/v2" || cache.consumer != "lean.restore" {
        return Err("wrong Chrono cache plan".into());
    }
    let measured: MeasuredFile = serde_json::from_value(
        cache
            .inputs
            .get("shard")
            .ok_or("missing shard reading")?
            .clone(),
    )?;
    if measured.declaration.kind != "file"
        || measured.declaration.path != "shard.tar.gz"
        || measured.declaration.presence != "present"
        || measured.observation.presence != "present"
    {
        return Err("shard reading does not identify the staged archive".into());
    }
    let (module, target) = index
        .targets
        .get_key_value(&request.module)
        .ok_or("module missing from index")?;
    let shard = index
        .shards
        .get(&target.shard)
        .ok_or("shard missing from index")?;
    if shard.artifact_kind != "compiler" || !digest(&shard.sha256) {
        return Err("invalid compiler shard descriptor".into());
    }
    let published = Request {
        module: module.clone(),
        environment: compiler.compiler_dag.environment,
        compiler_input: target
            .compiler_input
            .as_ref()
            .unwrap_or(&target.key)
            .clone(),
    };
    let members: Vec<_> = shard
        .members
        .iter()
        .map(|s| s.as_bytes().to_vec())
        .collect();
    let module = request.module.clone();
    if !policy::allow_restore(
        &request.identity()?,
        &published.identity()?,
        &members,
        shard.sha256.as_bytes(),
        measured.observation.sha256.as_bytes(),
        shard.bytes,
        measured.observation.length,
    ) {
        return Err("compiler inputs, member or physical shard differ".into());
    }
    Ok((module, index))
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    let paths: Vec<_> = std::env::args_os()
        .skip(1)
        .map(std::path::PathBuf::from)
        .collect();
    let result = match paths.as_slice() {
        [command, root, state, args @ ..]
            if matches!(
                command.to_str(),
                Some("actions-shard-restore-plan" | "actions-shard-install")
            ) =>
        {
            if !matches!(state.to_str(), Some("complete" | "resume")) {
                eprintln!("expected complete or resume shard state");
                return std::process::ExitCode::from(2);
            }
            let result = if command.as_os_str() == "actions-shard-install" {
                legacy_seed::runtime::checkout_install(root, state, args)
            } else {
                legacy_seed::runtime::checkout_plan(root, state, args)
            };
            match result {
                Ok(status) => return status,
                Err(error) => {
                    eprintln!("Actions shard {}: {error}", command.display());
                    return std::process::ExitCode::FAILURE;
                }
            }
        }
        [command, root, state] if command.as_os_str() == "actions-shard-identity" => {
            if !matches!(state.to_str(), Some("complete" | "resume")) {
                eprintln!("expected complete or resume shard state");
                return std::process::ExitCode::from(2);
            }
            match legacy_seed::runtime::checkout_identity(root, state) {
                Ok(identity) => println!("{identity}"),
                Err(error) => {
                    eprintln!("Actions shard identity: {error}");
                    return std::process::ExitCode::FAILURE;
                }
            }
            Ok(())
        }
        [command, index] if command.as_os_str() == "legacy-seed-key" => {
            match legacy_seed::runtime::validate(index) {
                Ok(key) => println!("{key}"),
                Err(error) => {
                    eprintln!("legacy seed: {error}");
                    return std::process::ExitCode::FAILURE;
                }
            }
            Ok(())
        }
        [command, root, name] if command.as_os_str() == "leaf-input" => {
            let resolved = serde_json::from_reader(std::io::stdin().lock())
                .map_err(Box::<dyn Error>::from)
                .and_then(|environment| {
                    leaf::input(root, name.to_str().ok_or("non-UTF8 module")?, &environment)
                });
            return match resolved {
                Ok(value) => {
                    println!("{value}");
                    std::process::ExitCode::SUCCESS
                }
                Err(error) => {
                    eprintln!("compiler input: {error}");
                    if error.is::<leaf::HeaderObservationError>() {
                        std::process::ExitCode::FAILURE
                    } else {
                        std::process::ExitCode::from(2)
                    }
                }
            };
        }
        [req, index, plan, observation] => admit(req, index, plan, observation).map(|_| ()),
        [
            command,
            req,
            index,
            plan,
            observation,
            archive,
            stage,
            destination,
            chrono,
        ] if command.as_os_str() == "install" => {
            admit(req, index, plan, observation).and_then(|(name, index)| {
                shard::install(&index, &name, archive, stage, destination, chrono)
            })
        }
        _ => {
            Err("usage: trureturing-compiler-cache REQUEST INDEX COMPILER_PLAN CHRONO_PLAN".into())
        }
    };
    match result {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("compiler restore: {error}");
            std::process::ExitCode::from(2)
        }
    }
}

// A child can transiently inherit another test's file locks before exec
// closes its descriptors. File-lock fixtures share the read side so they
// can still run together. Take the write side only for test child calls.
#[cfg(test)]
static TEST_PROCESS: std::sync::RwLock<()> = std::sync::RwLock::new(());
