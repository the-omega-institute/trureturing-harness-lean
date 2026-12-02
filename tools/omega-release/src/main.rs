#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod policy;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{
    env,
    error::Error,
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn Error>>;
#[cfg(not(verus_keep_ghost))]
const REPO: &str = "the-omega-institute/omegamath";
#[cfg(not(verus_keep_ghost))]
const ARCHIVE: &str = "omegamath-aarch64-unknown-linux-gnu.tar.gz";

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Package {
    name: String,
    inherited: Option<bool>,
    rev: Option<String>,
    url: Option<String>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Manifest {
    #[serde(rename = "packagesDir")]
    packages_dir: Option<PathBuf>,
    packages: Vec<Package>,
}
#[cfg(not(verus_keep_ghost))]
impl Manifest {
    fn package(&self, name: &str) -> Result<&Package> {
        let mut matches = self.packages.iter().filter(|p| p.name == name);
        let one = matches
            .next()
            .ok_or_else(|| format!("missing dependency {name}"))?;
        if matches.next().is_some() {
            return Err(format!("duplicate dependency {name}").into());
        }
        Ok(one)
    }
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Product {
    #[serde(default)]
    require: Vec<Dependency>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Dependency {
    name: String,
}

#[cfg(not(verus_keep_ghost))]
fn json<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T> {
    Ok(serde_json::from_reader(fs::File::open(path)?)?)
}
#[cfg(not(verus_keep_ghost))]
fn field<'a>(document: &'a Value, name: &str) -> Result<&'a str> {
    document
        .get(name)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("missing string field {name}").into())
}
#[cfg(not(verus_keep_ghost))]
fn run(command: &mut Command) -> Result<()> {
    let status = command.status()?;
    if !status.success() {
        return Err(format!(
            "{} exited with {status}",
            command.get_program().to_string_lossy()
        )
        .into());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
fn output(command: &mut Command, input: Option<&[u8]>) -> Result<String> {
    command.stdout(Stdio::piped());
    if input.is_some() {
        command.stdin(Stdio::piped());
    }
    let mut child = command.spawn()?;
    if let Some(data) = input {
        child
            .stdin
            .take()
            .ok_or("missing child input")?
            .write_all(data)?;
    }
    let result = child.wait_with_output()?;
    if !result.status.success() {
        return Err(format!(
            "{} exited with {}",
            command.get_program().to_string_lossy(),
            result.status
        )
        .into());
    }
    Ok(String::from_utf8(result.stdout)?.trim().to_owned())
}
/// Numeric version and release-candidate components contain at least one ASCII digit.
#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid ==
    (bytes.len() > 0 && forall|i: int| 0 <= i < bytes.len() ==> 48 <= #[trigger] bytes@[i] <= 57)))]
fn numeric_component(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(), forall|j: int| 0 <= j < i ==> 48 <= #[trigger] bytes@[j] <= 57,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        if bytes[i] < 48 || bytes[i] > 57 {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn valid_tag(tag: &str) -> bool {
    let Some(tag) = tag.strip_prefix('v') else {
        return false;
    };
    let (version, rc) = tag
        .split_once("-rc.")
        .map_or((tag, None), |(v, r)| (v, Some(r)));
    let digits = |part: &str| numeric_component(part.as_bytes());
    version.split('.').count() == 3
        && version.split('.').all(digits)
        && rc.is_none_or(|r| digits(r) && !r.starts_with('0'))
}
#[cfg(not(verus_keep_ghost))]
fn digest(path: &Path) -> Result<String> {
    let mut file = fs::File::open(path)?;
    let mut hash = Sha256::new();
    io::copy(&mut file, &mut hash)?;
    Ok(format!("{:x}", hash.finalize()))
}
#[cfg(not(verus_keep_ghost))]
fn fetch(
    tag: &str,
    asset: &str,
    destination: &Path,
    identity: &str,
    expected: &std::ffi::OsStr,
) -> Result<()> {
    run(Command::new("chrono-distribution")
        .args([
            "fetch-release",
            "--repository",
            REPO,
            "--tag",
            tag,
            "--asset",
            asset,
            "--output",
        ])
        .arg(destination)
        .arg(identity)
        .arg(expected)
        .stdout(Stdio::null()))
}

#[cfg(not(verus_keep_ghost))]
fn verify(root: &Path, install_only: bool) -> Result<()> {
    let primary: Manifest = json(&root.join("lake-manifest.json"))?;
    let reg: Manifest = json(&root.join("Reg/lake-manifest.json"))?;
    let mut published: Value = json(&root.join("Meta/omegamath-release.json"))?;
    let source = field(&published, "source")?.to_owned();
    let tag = field(&published, "tag")?.to_owned();
    let toolchain = fs::read_to_string(root.join("lean-toolchain"))?;
    let root_mathlib = primary.package("mathlib")?;
    let reg_mathlib = reg.package("mathlib")?;
    if !policy::mathlib(
        root_mathlib.inherited == Some(false),
        root_mathlib
            .rev
            .as_deref()
            .ok_or("missing Mathlib revision")?
            .as_bytes(),
        reg_mathlib
            .rev
            .as_deref()
            .ok_or("missing Reg Mathlib revision")?
            .as_bytes(),
    ) {
        return Err("trureturing must directly pin the Mathlib revision used by Reg".into());
    }
    for lock in [&primary, &reg] {
        let omega = lock.package("omegamath")?;
        let url = omega
            .url
            .as_deref()
            .ok_or("missing OmegaMath dependency URL")?;
        if !policy::omega(
            url.strip_suffix(".git").unwrap_or(url).as_bytes(),
            omega
                .rev
                .as_deref()
                .ok_or("missing dependency revision")?
                .as_bytes(),
            source.as_bytes(),
        ) {
            return Err(
                "OmegaMath release receipt differs from the pinned source in root or Reg".into(),
            );
        }
    }
    if !policy::receipt(
        field(&published, "repository")?.as_bytes(),
        field(&published, "toolchain")?.as_bytes(),
        toolchain.trim().as_bytes(),
    ) {
        return Err("OmegaMath release receipt differs from the toolchain or repository".into());
    }
    run(Command::new("lake").args(["env", "true"]).current_dir(root))?;
    let package = root
        .join(
            primary
                .packages_dir
                .as_deref()
                .ok_or("missing packagesDir in root Lake manifest")?,
        )
        .join("omegamath");
    let head = output(
        Command::new("git")
            .args(["rev-parse", "HEAD"])
            .current_dir(&package),
        None,
    )?;
    if head != source {
        return Err(format!("OmegaMath checkout differs from the lock: {head}").into());
    }
    let product_lock: Manifest = json(&package.join("lake-manifest.json"))?;
    let product: Product = toml::from_str(&fs::read_to_string(package.join("lakefile.toml"))?)?;
    if product.require.iter().any(|p| p.name == "mathlib")
        || product_lock.packages.iter().any(|p| p.name == "mathlib")
    {
        return Err("OmegaMath release includes Mathlib in its product dependencies".into());
    }
    let host_archive = output(
        Command::new("lean").arg("--stdin").current_dir(root),
        Some(b"import Lake\n#eval IO.println (Lake.defaultBuildArchive `omegamath)\n"),
    )?;
    let native = host_archive == ARCHIVE;
    let expected = field(&published["assets"], ARCHIVE)?
        .strip_prefix("sha256:")
        .ok_or("invalid archive digest")?
        .to_owned();
    if !valid_tag(&tag) || !policy::valid_digest(expected.as_bytes()) {
        return Err("invalid OmegaMath release tag or pinned archive digest".into());
    }
    if !install_only {
        published
            .as_object_mut()
            .ok_or("invalid receipt")?
            .remove("tag");
        let temporary = tempfile::tempdir()?;
        let expected = temporary.path().join("expected.json");
        fs::write(&expected, serde_json::to_vec(&published)?)?;
        fetch(
            &tag,
            "omegamath-release.json",
            &temporary.path().join("published.json"),
            "--expected-json",
            expected.as_os_str(),
        )?;
    }
    let lake_dir = package.join(".lake");
    fs::create_dir_all(&lake_dir)?;
    let archive = lake_dir.join(ARCHIVE);
    if !archive.is_file() || digest(&archive)? != expected {
        fetch(&tag, ARCHIVE, &archive, "--sha256", expected.as_ref())?;
    }
    let build = lake_dir.join("build");
    fs::create_dir_all(&build)?;
    let mut unpack = Command::new("tar");
    unpack.arg("-xzf").arg(&archive).arg("-C").arg(&build);
    if !native {
        unpack.args(["--exclude", "*.c.o*", "./lib/lean", "./ir"]);
    }
    run(&mut unpack)?;
    println!("OMEGAMATH_RELEASE {head} {ARCHIVE} sha256:{expected}");
    let planner = "@omegamath/omegaBackendPlan";
    if !install_only {
        let mut check = Command::new("lake");
        check.current_dir(root).args([
            "--no-cache",
            "--no-build",
            "build",
            "@omegamath/OmegaInit",
            "@omegamath/OmegaMathlib",
            "@omegamath/OmegaMath",
            "@omegamath/OmegaBuild",
        ]);
        if native {
            check.arg(planner);
        }
        run(&mut check)?;
    }
    if !native {
        run(Command::new("lake")
            .current_dir(root)
            .args(["--no-cache", "build", planner]))?;
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let outcome = match args.as_slice() {
        [flag] if flag == "--version" => {
            println!("trureturing-omega-release {}", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
        [flag] if flag == "--help" || flag == "-h" => {
            println!("usage: trureturing-omega-release [--install-only]");
            Ok(())
        }
        [] => verify(Path::new("."), false),
        [flag] if flag == "--install-only" => verify(Path::new("."), true),
        _ => Err("usage: trureturing-omega-release [--install-only]".into()),
    };
    if let Err(error) = outcome {
        eprintln!("OMEGAMATH_RELEASE_ERROR {error}");
        std::process::exit(1);
    }
}

// Cargo exercises the executable's actual parser with the same accepted and
// rejected inputs that the command-boundary suite passes to the binary.
#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn command_suite() -> &'static str {
    include_str!("../../../tests/omega_release.py")
}

#[cfg(test)]
mod admission_tests {
    use super::*;

    #[test]
    fn command_suite_exercises_parser_boundaries() {
        let suite = command_suite();
        let literal = |name: &str| {
            suite
                .lines()
                .find_map(|line| line.strip_prefix(name))
                .expect("missing CLI fixture")
        };
        let accepted: String = serde_json::from_str(literal("ACCEPTED_INPUT = ")).unwrap();
        let rejected: Vec<String> = serde_json::from_str(literal("REJECTED_INPUTS = ")).unwrap();
        let accepts = |value: &str| valid_tag(value);
        assert!(accepts(&accepted), "expected acceptance of {accepted:?}");
        assert!(!rejected.is_empty());
        for value in rejected {
            assert!(!accepts(&value), "expected rejection of {value:?}");
        }
    }
}
