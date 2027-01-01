//! Private descriptors for the three Omega backends and mixed witnesses.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(route => ensures
    route.0 == (basis && strict),
    route.1 == (hosted && foundation)
))]
fn route(basis: bool, strict: bool, hosted: bool, foundation: bool) -> (bool, bool) {
    (basis && strict, hosted && foundation)
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::frozen::{graph::*, native::*, prepare::Prepared};
    use crate::workspace::native::{require_file, Result};
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::{
        collections::BTreeMap,
        ffi::OsString,
        fs,
        path::{Path, PathBuf},
        process::Command,
    };

    const STRICT: &str = ".lake/build/omega-strict";

    pub(in crate::frozen) enum Backend<'a> {
        Official,
        Strict,
        Reference,
        Witness(&'a Path, &'a str),
    }

    pub(in crate::frozen) struct Layout {
        pub libs: BTreeMap<String, PathBuf>,
        args: Vec<OsString>,
    }

    fn config(dir: &Path) -> Result<Value> {
        Ok(toml::from_str(&fs::read_to_string(
            dir.join("lakefile.toml"),
        )?)?)
    }

    fn seed(r: &Reader, p: &Prepared, inputs: &mut Inputs) -> Result<PathBuf> {
        let base = r.omega.join("src/OmegaChecks/InitPort");
        let prefix = PathBuf::from(r.text(clean(&r.omega, &p.lean).arg("--print-prefix"))?);
        let mut hash = Sha256::new();
        hash.update(prefix.as_os_str().as_encoded_bytes());
        let source = base.join("byte_seed.c");
        for path in [
            &source,
            &base.join("strict_byte_array.h"),
            &base.join("strict_nat.h"),
            &prefix.join("include/lean/lean.h"),
            &r.omega.join("lean-toolchain"),
        ] {
            inputs.track(path)?;
            hash.update(fs::read(path)?);
        }
        let dir = r.omega.join(STRICT).join("native");
        fs::create_dir_all(&dir)?;
        let object = dir.join(format!("byte_seed-{:x}.o", hash.finalize()));
        if !object.try_exists()? {
            let temp = tempfile::tempdir_in(dir)?;
            let out = temp.path().join("byte_seed.o");
            r.call(
                clean(&r.omega, prefix.join("bin/leanc"))
                    .args(["-fPIC", "-DLEAN_EXPORTING", "-c"])
                    .arg(&source)
                    .arg("-o")
                    .arg(&out),
            )?;
            require_file(&out)?;
            fs::rename(out, &object)?;
        }
        inputs.track(&object)?;
        Ok(object)
    }

    fn isolate(mut cfg: Value, build: &Path, key: Option<&str>) -> Result<Value> {
        cfg["buildDir"] = json!(build);
        if let Some(key) = key {
            if cfg.get("moreLeanArgs").is_none() {
                cfg["moreLeanArgs"] = json!([]);
            }
            cfg["moreLeanArgs"]
                .as_array_mut()
                .ok_or("invalid moreLeanArgs")?
                .insert(0, json!(format!("-Dweak.omegaHostedBasis={key}")));
        }
        Ok(cfg)
    }

    fn overlay(
        r: &Reader,
        p: &Prepared,
        inputs: &mut Inputs,
        build: &Path,
        strict: bool,
        witness: Option<&Path>,
        key: Option<&str>,
    ) -> Result<Value> {
        let reference = r.omega.join("checks/mathlib");
        let mut cfg = isolate(config(&reference)?, build, key)?;
        cfg["name"] = config(&r.omega)?["name"].clone();
        cfg["preferReleaseBuild"] = json!(false);
        if strict {
            if cfg.get("moreLinkArgs").is_none() {
                cfg["moreLinkArgs"] = json!([]);
            }
            cfg["moreLinkArgs"]
                .as_array_mut()
                .ok_or("invalid moreLinkArgs")?
                .push(json!(seed(r, p, inputs)?));
        }
        if let Some(lib) = witness {
            cfg["leanLibDir"] = json!(lib);
        }
        let mut roots = Names::new();
        for section in ["lean_lib", "lean_exe"] {
            let targets = cfg[section]
                .as_array_mut()
                .ok_or("missing comparison targets")?;
            let mut kept = Vec::new();
            for mut item in targets.drain(..) {
                let name = item["name"]
                    .as_str()
                    .ok_or("unnamed comparison target")?
                    .to_owned();
                let is_lib = section == "lean_lib";
                let (replace, exclude) = route(
                    is_lib && basis(&name),
                    strict,
                    witness.is_some(),
                    is_lib && foundation(&name),
                );
                if is_lib && basis(&name) {
                    roots.insert(name.clone());
                }
                if exclude {
                    continue;
                }
                let src = if replace {
                    r.omega.join("strict")
                } else {
                    reference
                        .join(item["srcDir"].as_str().ok_or("missing comparison source")?)
                        .canonicalize()?
                };
                item["srcDir"] = json!(src);
                if replace && name == "OmegaInit" {
                    item["needs"] = json!([
                        "OmegaChecks.InitCompiler:shared",
                        "+OmegaChecks.InitPort.Alternatives:olean"
                    ]);
                    item["plugins"] = json!(["OmegaChecks.InitCompiler:shared"]);
                }
                kept.push(item);
            }
            *targets = kept;
        }
        if roots.len() != 2 {
            return Err("missing Omega foundations".into());
        }
        Ok(cfg)
    }

    impl Layout {
        pub fn lake(&self, r: &Reader) -> Command {
            let mut cmd = clean(r.root, "lake");
            cmd.arg("--log-level=error").args(&self.args);
            cmd
        }

        pub fn new(
            r: &Reader,
            p: &Prepared,
            inputs: &mut Inputs,
            reg: bool,
            backend: Backend<'_>,
        ) -> Result<Self> {
            let (label, host, package, witness, key) = match backend {
                Backend::Official => (
                    "standard",
                    r.root.join(".lake/build"),
                    r.omega.join(".lake/build"),
                    None,
                    None,
                ),
                Backend::Reference => (
                    "reference",
                    r.root.join(".lake/build/omega-reference"),
                    r.omega.join("checks/mathlib/.lake/build"),
                    None,
                    None,
                ),
                Backend::Strict => (
                    "strict",
                    r.root.join(STRICT),
                    r.omega.join(STRICT),
                    None,
                    None,
                ),
                Backend::Witness(lib, key) => (
                    "witness",
                    r.root.join(STRICT),
                    r.work.join("witness-build"),
                    Some(lib),
                    Some(key),
                ),
            };
            let mut args = Vec::new();
            let mut configs = BTreeMap::new();
            let mut libs = BTreeMap::from([(String::new(), host.join("lib/lean"))]);
            let pkg = witness
                .map(Path::to_owned)
                .unwrap_or_else(|| package.join("lib/lean"));
            for name in [
                "OmegaInit",
                "OmegaMathlib",
                "OmegaMath",
                "OmegaChecks",
                "OmegaBuild",
            ] {
                libs.insert(name.into(), pkg.clone());
            }
            let official = matches!(backend, Backend::Official);
            if !official {
                configs.insert("trureturing", isolate(config(r.root)?, &host, key)?);
                configs.insert(
                    "omegamath",
                    overlay(
                        r,
                        p,
                        inputs,
                        &package,
                        !matches!(backend, Backend::Reference),
                        witness,
                        key,
                    )?,
                );
            }
            let workspace = if reg {
                let dir = r.root.join("Reg");
                args.extend([OsString::from("-d"), dir.clone().into_os_string()]);
                let layout = p.interface.as_ref().ok_or("missing Reg layout")?;
                let reg_cfg = config(&dir)?;
                let (reg_lib, interface_lib) = if official {
                    (
                        dir.join(reg_cfg["buildDir"].as_str().ok_or("missing Reg buildDir")?)
                            .join("lib/lean")
                            .canonicalize()?,
                        r.root.join(&layout.library).canonicalize()?,
                    )
                } else {
                    let reg_dir = host.join("reg");
                    let iface = host.join("leanInspectorInterface");
                    configs.insert("reg", isolate(reg_cfg, &reg_dir, key)?);
                    configs.insert(
                        "leanInspectorInterface",
                        isolate(toml::from_str(&layout.lakefile)?, &iface, key)?,
                    );
                    (reg_dir.join("lib/lean"), iface.join("lib/lean"))
                };
                libs.insert("Reg".into(), reg_lib);
                libs.insert("LeanInformationAuditInterface".into(), interface_lib);
                dir
            } else {
                r.root.to_owned()
            };
            if !official {
                let manifest = load(&workspace.join("lake-manifest.json"))?;
                let mut paths = BTreeMap::new();
                for (name, cfg) in configs {
                    let text = toml::to_string(&cfg)?;
                    if toml::from_str::<Value>(&text)? != cfg {
                        return Err(format!("invalid {name} overlay").into());
                    }
                    let file = r.work.join(format!("{label}-{name}.toml"));
                    fs::write(&file, text)?;
                    inputs.track(&file)?;
                    if name == if reg { "reg" } else { "trureturing" } {
                        args.extend(["-f".into(), file.into_os_string(), "--no-cache".into()]);
                        continue;
                    }
                    paths.insert(name, file);
                }
                // Keep Lake's package order and pin fields. Only the descriptor
                // changes, even when Reg owns the workspace.
                let mut entries = Vec::new();
                for package in manifest["packages"].as_array().ok_or("missing packages")? {
                    let name = package["name"].as_str().ok_or("missing package name")?;
                    if let Some(path) = paths.remove(name) {
                        let mut row = package.clone();
                        row["configFile"] = json!(path);
                        entries.push(row);
                    }
                }
                if let Some(name) = paths.keys().next() {
                    return Err(format!("missing {name} package").into());
                }
                let overrides = r.work.join(format!("{label}-packages.json"));
                fs::write(
                    &overrides,
                    serde_json::to_vec(&json!({"version":manifest["version"],"packages":entries}))?,
                )?;
                inputs.track(&overrides)?;
                args.extend(["--packages".into(), overrides.into_os_string()]);
            }
            Ok(Self { libs, args })
        }
    }
}
