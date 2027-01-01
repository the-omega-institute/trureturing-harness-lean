//! Stage the exact Lake products, consult Omega's planner and request per-group audits.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (known && starts_at_owner && !foundation_port)
))]
fn skip(known: bool, starts_at_owner: bool, foundation_port: bool) -> bool {
    known && starts_at_owner && !foundation_port
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (same_source && same_artifact && !shadowed)
))]
fn selected(same_source: bool, same_artifact: bool, shadowed: bool) -> bool {
    same_source && same_artifact && !shadowed
}

#[cfg_attr(verus_keep_ghost,verus_spec(index => ensures
    (index == 2) <==> mixed,
    (index == 1) <==> (official && !mixed),
    (index == 0) <==> (!official && !mixed)
))]
fn partition(official: bool, mixed: bool) -> u8 {
    if mixed {
        2
    } else if official {
        1
    } else {
        0
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::frozen::{
        graph::*,
        layout::{Backend, Layout},
        measurement::{self, Certified, Group},
        native::*,
        prepare::{self, Inventory, Prepared},
    };
    use crate::workspace::native::{require_file, Result};
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        ffi::{OsStr, OsString},
        fs,
        path::{Path, PathBuf},
    };

    type Skips = BTreeMap<String, Vec<String>>;

    fn tree(dir: &Path) -> Result<BTreeMap<PathBuf, Stamp>> {
        let mut pending = vec![dir.to_owned()];
        let mut snapshot = BTreeMap::new();
        while let Some(path) = pending.pop() {
            for entry in fs::read_dir(path)? {
                let entry = entry?;
                if entry.file_type()?.is_dir() {
                    pending.push(entry.path());
                } else {
                    snapshot.insert(
                        entry.path().strip_prefix(dir)?.to_owned(),
                        stamp(&entry.path())?,
                    );
                }
            }
        }
        Ok(snapshot)
    }

    #[derive(Default)]
    pub(in crate::frozen) struct Snapshots(BTreeMap<PathBuf, BTreeMap<PathBuf, Stamp>>);
    impl Snapshots {
        fn capture(&mut self, path: &Path) -> Result<()> {
            self.0.insert(path.to_owned(), tree(path)?);
            Ok(())
        }
        pub(in crate::frozen) fn verify(&self) -> Result<()> {
            for (path, expected) in &self.0 {
                if &tree(path)? != expected {
                    return Err(format!("changed staged products at {}", path.display()).into());
                }
            }
            Ok(())
        }
    }

    fn copy(src: &Path, dest: &Path) -> Result<()> {
        require_file(src)?;
        if src.canonicalize()? != src {
            return Err(format!("linked compiler product {}", src.display()).into());
        }
        fs::create_dir_all(dest.parent().ok_or("missing artifact directory")?)?;
        fs::copy(src, dest)?;
        Ok(())
    }

    pub(in crate::frozen) fn parts(trace: &Value) -> Result<BTreeMap<String, String>> {
        let outputs = &trace["outputs"];
        let items = outputs["o"]
            .as_array()
            .ok_or("missing Lake trace outputs")?;
        let mut parts = BTreeMap::new();
        for value in items
            .iter()
            .chain(["rs", "r"].iter().filter_map(|k| outputs.get(*k)))
        {
            let (hash, ext) = value
                .as_str()
                .and_then(|s| s.split_once('.'))
                .ok_or("invalid Lake part")?;
            if hash.is_empty()
                || !hash.bytes().all(|b| b.is_ascii_hexdigit())
                || !matches!(
                    ext,
                    "olean" | "olean.server" | "olean.private" | "ir" | "ir.sig"
                )
                || parts.insert(ext.into(), hash.into()).is_some()
            {
                return Err(format!("invalid or duplicate Lake part: {value}").into());
            }
        }
        if !parts.contains_key("olean") {
            return Err("missing Lake olean".into());
        }
        Ok(parts)
    }

    struct Stage<'a, 'b> {
        r: &'a Reader<'b>,
        p: &'a Prepared,
        reg: bool,
        inputs: &'a mut Inputs,
        snapshots: Snapshots,
    }

    impl Stage<'_, '_> {
        fn artifacts(
            &mut self,
            label: &str,
            backend: Backend<'_>,
            sources: &[(String, PathBuf)],
        ) -> Result<OsString> {
            let r = self.r;
            let dir = r.work.join(label);
            fs::create_dir(&dir)?;
            let layout = Layout::new(r, self.p, self.inputs, self.reg, backend)?;
            let mut libs: BTreeSet<_> = layout.libs.values().cloned().collect();
            let manifest = load(&r.root.join("lake-manifest.json"))?;
            let mut expected = libs.clone();
            for row in manifest["packages"]
                .as_array()
                .ok_or("missing package list")?
            {
                let name = row["name"].as_str().ok_or("missing package name")?;
                if name != "omegamath" {
                    expected.insert(
                        r.root
                            .join(".lake/packages")
                            .join(name)
                            .join(".lake/build/lib/lean"),
                    );
                }
            }
            expected.insert(PathBuf::from(
                r.text(clean(r.root, &self.p.lean).arg("--print-libdir"))?,
            ));
            let search = r.text(layout.lake(r).args(["env", "printenv", "LEAN_PATH"]))?;
            let paths = env::split_paths(&search)
                .map(|v| r.root.join(v))
                .collect::<Vec<_>>();
            let normalize = |path: &Path| -> Result<PathBuf> {
                if let Ok(actual) = path.canonicalize() {
                    return Ok(actual);
                }
                let mut result = PathBuf::new();
                for part in path.components() {
                    if part == std::path::Component::ParentDir {
                        result.pop();
                    } else {
                        result.push(part);
                    }
                }
                Ok(result)
            };
            let paths = paths
                .iter()
                .map(|v| normalize(v))
                .collect::<Result<Vec<_>>>()?;
            let expected = expected
                .iter()
                .map(|v| normalize(v))
                .collect::<Result<BTreeSet<_>>>()?;
            if expected.len() != paths.len()
                || paths.iter().cloned().collect::<BTreeSet<_>>() != expected
            {
                return Err(format!("unexpected Lake search path for {label}").into());
            }
            // Lake queries can compile targets. Reject an unexpected search path
            // before the first source or object facet has any side effects.
            let mut cmd = layout.lake(r);
            cmd.arg("query");
            for (name, _) in sources {
                cmd.arg(format!("+{name}:lean"))
                    .arg(format!("+{name}:olean"));
            }
            let response = if sources.is_empty() {
                String::new()
            } else {
                r.text(&mut cmd)?
            };
            let resolved = response
                .lines()
                .map(|line| r.root.join(line).canonicalize())
                .collect::<std::io::Result<Vec<_>>>()?;
            if resolved.len() != sources.len() * 2 {
                return Err("unexpected Lake query count".into());
            }
            let mut hashes = Vec::new();
            let mut files = Vec::new();
            for ((name, src), pair) in sources.iter().zip(resolved.chunks_exact(2)) {
                let rel = PathBuf::from(name.replace('.', "/"));
                let lib = layout.libs.get(root(name)).unwrap_or(&layout.libs[""]);
                let artifact = rel.with_extension("olean");
                let shadow = paths.iter().any(|d| d != lib && d.join(&artifact).exists());
                if !selected(pair[0] == *src, pair[1] == lib.join(&artifact), shadow) {
                    return Err(
                        format!("wrong source, crossed or shadowed artifact: {name}").into(),
                    );
                }
                let trace = lib.join(rel.with_extension("trace"));
                for (ext, hash) in parts(&load(&trace)?)? {
                    let file = rel.with_extension(ext);
                    let staged = dir.join(&file);
                    copy(&lib.join(&file), &staged)?;
                    files.push(staged.to_str().ok_or("invalid staged path")?.to_owned());
                    hashes.push(hash);
                }
            }
            self.snapshots.capture(&dir)?;
            if !files.is_empty() {
                let bytes = r.run.invoke(
                    clean(r.root, &self.p.lean)
                        .arg("--run")
                        .arg(r.omega.join("src/OmegaChecks/Portable/ArtifactHashes.lean")),
                    files.join("\n").as_bytes(),
                )?;
                if !std::str::from_utf8(&bytes)?
                    .lines()
                    .eq(hashes.iter().map(String::as_str))
                {
                    return Err("staged products differ from Lake trace".into());
                }
                if self.snapshots.0[&dir] != tree(&dir)? {
                    return Err("changed staged artifacts".into());
                }
            }
            libs = libs.iter().map(|v| normalize(v)).collect::<Result<_>>()?;
            Ok(env::join_paths(
                std::iter::once(dir).chain(paths.into_iter().filter(|d| !libs.contains(d))),
            )?)
        }

        fn projection(&mut self) -> Result<(PathBuf, String)> {
            let r = self.r;
            let source = r.work.join("strict");
            let view = r.work.join("projection");
            let lib = r.work.join("hosted-lake");
            fs::create_dir(&view)?;
            fs::create_dir(&lib)?;
            let base = r.omega.join("src/OmegaChecks");
            let mut digest = Sha256::new();
            for path in [
                base.join("InitPort/Hosted.lean"),
                r.omega.join("lean-toolchain"),
                base.join("InitPort/HostedProjection.lean"),
                base.join("InitPort/HostedBitwise.lean"),
                base.join("InitCompiler/CompilerMarkers.lean"),
                base.join("Interface.lean"),
                base.join("Interface/Equations.lean"),
            ] {
                self.inputs.track(&path)?;
                digest.update(fs::read(path)?);
            }
            let mut owners = Vec::new();
            let mut files = Vec::new();
            for (path, stamp) in &self.snapshots.0[&source] {
                let name = path
                    .to_str()
                    .ok_or("invalid foundation path")?
                    .replace('/', ".");
                if !foundation(&name) {
                    continue;
                }
                digest.update(path.as_os_str().as_encoded_bytes());
                digest.update([0]);
                digest.update(stamp.hash);
                if let Some(owner) = name.strip_suffix(".olean") {
                    owners.push(owner.to_owned());
                }
                files.push(path);
            }
            if !owners.is_empty() {
                r.call(
                    clean(&r.omega, "lake")
                        .args(["build", "+OmegaChecks.InitPort.HostedProjection"]),
                )?;
                r.call(
                    clean(&r.omega, "lake")
                        .args(["env", "lean", "--run"])
                        .arg(base.join("InitPort/Hosted.lean"))
                        .arg(&source)
                        .arg(&view)
                        .args(owners),
                )?;
            }
            for file in files {
                if !view.join(file).try_exists()? {
                    copy(&source.join(file), &view.join(file))?;
                }
            }
            self.snapshots.capture(&view)?;
            for (file, original) in &self.snapshots.0[&view] {
                let installed = lib.join(file);
                copy(&view.join(file), &installed)?;
                if stamp(&installed)?.hash != original.hash {
                    return Err("changed hosted copy".into());
                }
                self.inputs.track(&installed)?;
            }
            Ok((lib, format!("{:x}", digest.finalize())))
        }
    }

    pub(in crate::frozen) fn restrictions(plan: &Value, compiled: &[String]) -> Result<Skips> {
        let skipped: Skips = serde_json::from_value(plan["mathlibOnly"].clone())?;
        for (name, path) in &skipped {
            if !skip(
                compiled.contains(name),
                path.first() == Some(name),
                basis(name),
            ) {
                return Err(format!("invalid Omega restriction for {name}").into());
            }
        }
        Ok(skipped)
    }

    fn groups(
        graph: &Graph,
        modules: &[String],
        skips: &Skips,
        host: &Names,
        mixed: &Names,
    ) -> Result<Vec<(bool, Names, Vec<String>, Vec<String>)>> {
        let clients = modules
            .iter()
            .filter(|n| !basis(n) && root(n) != "OmegaBuild" && !skips.contains_key(*n))
            .collect::<Vec<_>>();
        let mut groups = Vec::new();
        for i in 0..3 {
            let owners: Names = clients
                .iter()
                .copied()
                .filter(|n| partition(host.contains(*n), mixed.contains(*n)) == i)
                .cloned()
                .collect();
            let needed: Names = closure(graph, owners.iter().map(String::as_str))?
                .into_iter()
                .collect();
            let ports = modules
                .iter()
                .filter(|n| basis(n) && (i == 0 || needed.contains(*n)))
                .cloned()
                .collect::<Vec<_>>();
            if owners.is_empty() && ports.is_empty() {
                continue;
            }
            let names = clients
                .iter()
                .copied()
                .filter(|n| needed.contains(*n))
                .cloned()
                .collect();
            groups.push((i == 2, owners, names, ports));
        }
        Ok(groups)
    }

    pub(in crate::frozen) fn compare(
        r: &Reader,
        p: &Prepared,
        inventory: &Inventory,
        selection: &[String],
        inputs: &mut Inputs,
    ) -> Result<(Vec<Value>, Snapshots)> {
        let graph = &inventory.edges;
        let modules = closure(graph, selection.iter().map(String::as_str))?;
        let (host, mixed) = hosts(graph, &modules);
        let reg = modules
            .iter()
            .any(|n| matches!(root(n), "Reg" | "LeanInformationAuditInterface"));
        let facades = prepare::sources(
            r,
            &r.omega,
            &[
                "src/OmegaInit.lean",
                "src/OmegaInit/*.lean",
                "checks/mathlib/src/OmegaMathlib.lean",
                "checks/mathlib/src/OmegaMathlib/*.lean",
            ],
        )?;
        if !graph.keys().filter(|n| basis(n)).eq(facades.keys()) {
            return Err("different reference foundation inventory".into());
        }
        for file in [
            "checks/mathlib/lakefile.toml",
            "checks/mathlib/lake-manifest.json",
            "src/OmegaChecks/Portable/ArtifactHashes.lean",
            "src/OmegaBuild/Plan.lean",
            "src/OmegaBuild/Commands.lean",
        ] {
            inputs.track(&r.omega.join(file))?;
        }
        let mut official = Vec::new();
        let mut reference = Vec::new();
        for n in &modules {
            let src = if basis(n) {
                r.omega
                    .join("src")
                    .join(n.replace('.', "/"))
                    .with_extension("lean")
            } else {
                inventory.sources[n].clone()
            };
            let reference_file = facades.get(n).unwrap_or(&src);
            inputs.track(&src)?;
            inputs.track(reference_file)?;
            reference.push((n.clone(), reference_file.clone()));
            official.push((n.clone(), src));
        }
        let mut certificates = vec!["OmegaChecks.Interface.Equations"];
        if !mixed.is_empty() {
            certificates.push("OmegaChecks.InitPort.HostedBitwise");
        }
        for n in closure(graph, certificates)? {
            let source = inventory.sources[&n].clone();
            if let Some((_, path)) = reference.iter_mut().find(|(name, _)| name == &n) {
                *path = source;
            } else {
                reference.push((n, source));
            }
        }
        let mut stage = Stage {
            r,
            p,
            reg,
            inputs,
            snapshots: Snapshots::default(),
        };
        let standard = stage.artifacts("standard", Backend::Official, &official)?;
        r.call(clean(r.root, "lake").args(["build", "@omegamath/omegaBackendPlan"]))?;
        let plan = json(
            &r.call(
                clean(r.root, r.omega.join(".lake/build/bin/omegaBackendPlan"))
                    .arg(&standard)
                    .args(&modules),
            )?,
        )?;
        let skipped = restrictions(&plan, &modules)?;
        let strict = modules
            .iter()
            .filter(|n| !skipped.contains_key(*n) && !mixed.contains(*n))
            .map(|n| (n.clone(), inventory.sources[n].clone()))
            .collect::<Vec<_>>();
        let mixed: Names = mixed
            .into_iter()
            .filter(|n| !skipped.contains_key(n))
            .collect();
        let eligible = selection
            .iter()
            .filter(|n| !skipped.contains_key(*n))
            .cloned()
            .collect::<Vec<_>>();
        let mut accepted = Certified::default();
        let strict_path = if !strict.is_empty() || !mixed.is_empty() {
            stage.artifacts("strict", Backend::Strict, &strict)?
        } else {
            OsString::new()
        };
        let hosted = if mixed.is_empty() {
            None
        } else {
            let (lib, key) = stage.projection()?;
            let witnesses = closure(graph, mixed.iter().map(String::as_str))?
                .into_iter()
                .collect::<Names>();
            let files = modules
                .iter()
                .filter(|n| witnesses.contains(*n) && !foundation(n) && !skipped.contains_key(*n))
                .map(|n| (n.clone(), inventory.sources[n].clone()))
                .collect::<Vec<_>>();
            let path = stage.artifacts("witnesses", Backend::Witness(&lib, &key), &files)?;
            Some(env::join_paths(
                std::iter::once(r.work.join("projection")).chain(env::split_paths(&path)),
            )?)
        };
        reference.retain(|(n, _)| !skipped.contains_key(n));
        let groups = groups(graph, &modules, &skipped, &host, &mixed)?;
        let reference_path = if !groups.is_empty() {
            stage.artifacts("reference", Backend::Reference, &reference)?
        } else {
            OsString::new()
        };
        let products = r.measure("standard", selection, &standard)?;
        measurement::verify(&p.original, &products, false)?;
        if !eligible.is_empty() {
            let reference_rows = r.measure("reference", &eligible, &reference_path)?;
            measurement::verify(&products, &reference_rows, true)?;
            r.call(clean(r.root, "lake").args(["build", "@omegamath/omegaAudit"]))?;
            for (i, (is_hosted, owners, clients, ports)) in groups.into_iter().enumerate() {
                let targets = eligible
                    .iter()
                    .filter(|n| owners.contains(*n))
                    .cloned()
                    .collect::<Vec<_>>();
                let path: &OsStr = if is_hosted {
                    hosted.as_deref().ok_or("missing hosted projection")?
                } else {
                    &strict_path
                };
                let strict = if targets.is_empty() {
                    vec![]
                } else {
                    r.measure(&format!("strict-{i}"), &targets, path)?
                };
                let group = Group::pair(&p.original, strict)?;
                let request = r.work.join(format!("inventory-{i}.json"));
                let response = r.work.join(format!("certificate-{i}.json"));
                fs::write(&request, serde_json::to_vec(&group.inventory)?)?;
                let mut audit = clean(r.root, r.omega.join(".lake/build/bin/omegaAudit"));
                if is_hosted {
                    audit
                        .arg("--hosted-consumer")
                        .arg(r.work.join("strict"))
                        .arg(r.work.join("projection"));
                } else {
                    audit.arg("--consumer");
                }
                r.call(
                    audit
                        .arg(path)
                        .arg(&reference_path)
                        .args(clients)
                        .arg("--basis")
                        .args(ports)
                        .env("OMEGA_CACHE_CONSUMER_MODE", "common-interface")
                        .env("OMEGA_FROZEN_INVENTORY", request)
                        .env("OMEGA_FROZEN_CERTIFICATE", &response),
                )?;
                require_file(&response)?;
                group.certify(&fs::read(response)?, &mut accepted)?;
            }
        }
        let result = accepted.finish(
            p.original.clone(),
            &selection.iter().cloned().collect(),
            &skipped,
        )?;
        Ok((result, stage.snapshots))
    }
}
