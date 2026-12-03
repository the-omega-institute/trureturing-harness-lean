mod leaf;
mod policy;
mod shard;

use serde::Deserialize;
use std::collections::BTreeMap;
use std::error::Error;
use std::fs::File;
use std::io::BufReader;
use std::path::Path;

#[derive(Deserialize)]
struct Request {
    module: String,
    environment: (String, Vec<String>, String),
    compiler_input: String,
}

impl Request {
    fn identity(self) -> Result<policy::Identity, serde_json::Error> {
        Ok(policy::Identity {
            module: self.module.into_bytes(),
            environment: serde_json::to_vec(&self.environment)?,
            input: self.compiler_input.into_bytes(),
        })
    }
}

#[derive(Deserialize, PartialEq)]
struct Publication {
    schema: String,
    kind: String,
    version: String,
    source: String,
    mathlib: String,
}

#[derive(Deserialize)]
struct Target {
    key: String,
    compiler_input: Option<String>,
    shard: String,
}

#[derive(Deserialize)]
struct Shard {
    artifact_kind: String,
    members: Vec<String>,
    origins: Option<serde_json::Value>,
    group: Option<String>,
    bytes: u64,
    sha256: String,
}

#[derive(Deserialize)]
struct Index {
    #[serde(flatten)]
    publication: Publication,
    targets: BTreeMap<String, Target>,
    shards: BTreeMap<String, Shard>,
}

#[derive(Deserialize)]
struct CompilerDag {
    environment: (String, Vec<String>, String),
}

#[derive(Deserialize)]
struct CompilerPlan {
    #[serde(flatten)]
    publication: Publication,
    compiler_dag: CompilerDag,
}

#[derive(Deserialize)]
struct FileInput {
    kind: String,
    path: String,
    presence: String,
}

#[derive(Deserialize)]
struct Observation {
    presence: String,
    sha256: String,
    length: u64,
}

#[derive(Deserialize)]
struct MeasuredFile {
    declaration: FileInput,
    observation: Observation,
}

#[derive(Deserialize)]
struct CachePlan {
    schema: String,
    consumer: String,
    inputs: BTreeMap<String, serde_json::Value>,
}

fn read<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T, Box<dyn Error>> {
    Ok(serde_json::from_reader(BufReader::new(File::open(path)?))?)
}

fn digest(text: &str) -> bool {
    text.len() == 64
        && text
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}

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

fn main() -> std::process::ExitCode {
    let paths: Vec<_> = std::env::args_os()
        .skip(1)
        .map(std::path::PathBuf::from)
        .collect();
    if let [command, root, name] = paths.as_slice()
        && command.as_os_str() == "leaf-input"
    {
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
    let result = match paths.as_slice() {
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
