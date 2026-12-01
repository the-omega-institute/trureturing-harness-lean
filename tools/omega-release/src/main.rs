mod assignment;
mod policy;

use serde::Deserialize;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    env,
    error::Error,
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;
const REPO: &str = "the-omega-institute/omegamath";
const ARCHIVE: &str = "omegamath-aarch64-unknown-linux-gnu.tar.gz";

#[derive(Deserialize)]
struct Package {
    name: String,
    inherited: Option<bool>,
    rev: Option<String>,
    url: Option<String>,
}
#[derive(Deserialize)]
struct Manifest {
    #[serde(rename = "packagesDir")]
    packages_dir: Option<PathBuf>,
    packages: Vec<Package>,
}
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
#[derive(Deserialize)]
struct Product {
    #[serde(default)]
    require: Vec<Dependency>,
}
#[derive(Deserialize)]
struct Dependency {
    name: String,
}

fn json<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T> {
    Ok(serde_json::from_reader(fs::File::open(path)?)?)
}
fn field<'a>(document: &'a Value, name: &str) -> Result<&'a str> {
    document
        .get(name)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("missing string field {name}").into())
}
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
fn valid_tag(tag: &str) -> bool {
    let Some(tag) = tag.strip_prefix('v') else {
        return false;
    };
    let (version, rc) = tag
        .split_once("-rc.")
        .map_or((tag, None), |(v, r)| (v, Some(r)));
    let digits = |part: &str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
    version.split('.').count() == 3
        && version.split('.').all(digits)
        && rc.is_none_or(|r| digits(r) && !r.starts_with('0'))
}
fn digest(path: &Path) -> Result<String> {
    let mut file = fs::File::open(path)?;
    let mut hash = Sha256::new();
    io::copy(&mut file, &mut hash)?;
    Ok(format!("{:x}", hash.finalize()))
}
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

fn verify(root: &Path, install_only: bool) -> Result<PathBuf> {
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
    let packages = root.join(
        primary
            .packages_dir
            .as_deref()
            .ok_or("missing packagesDir in root Lake manifest")?,
    );
    let package = packages.join("omegamath");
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
    Ok(packages)
}
fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let outcome = match args.as_slice() {
        [flag] if flag == "--version" => {
            println!("trureturing-omega-release {}", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
        [flag] if flag == "--help" || flag == "-h" => {
            println!("usage: trureturing-omega-release [--install-only | --install-for-assignment PLAN ASSIGNMENT MATCHED_SEED]");
            Ok(())
        }
        [] => verify(Path::new("."), false).map(drop),
        [flag] if flag == "--install-only" => verify(Path::new("."), true).map(drop),
        [flag, plan, units, seed] if flag == "--install-for-assignment" => assignment::install(
            Path::new("."), Path::new(plan), Path::new(units), !seed.is_empty(),
        ),
        _ => Err("usage: trureturing-omega-release [--install-only | --install-for-assignment PLAN ASSIGNMENT MATCHED_SEED]".into()),
    };
    if let Err(error) = outcome {
        eprintln!("OMEGAMATH_RELEASE_ERROR {error}");
        std::process::exit(1);
    }
}
