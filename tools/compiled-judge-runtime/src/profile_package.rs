//! Reissue the registered host profiles without replacing their native commands.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (snapshot == matches_snapshot && archive == matches_archive &&
           symbols == matches_symbols && !(snapshot && archive) &&
           !(symbols && (snapshot || archive))),
))]
fn recipe(
    snapshot: bool,
    archive: bool,
    symbols: bool,
    matches_snapshot: bool,
    matches_archive: bool,
    matches_symbols: bool,
) -> bool {
    if snapshot && archive || symbols && (snapshot || archive) {
        return false;
    }
    snapshot == matches_snapshot && archive == matches_archive && symbols == matches_symbols
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (launcher && metadata && replaced == 39 &&
           if symbols { debug == 3 } else { debug == 0 }),
))]
fn layout(launcher: bool, metadata: bool, replaced: usize, symbols: bool, debug: usize) -> bool {
    launcher && metadata && replaced == 39 && debug == if symbols { 3 } else { 0 }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use release::{assemble, lake_inputs};

#[cfg(not(verus_keep_ghost))]
mod release {
    use super::{layout, recipe};
    use crate::issued_inputs::{original, Issued};
    use crate::native::{package_runtime, publish, write_blob, Result, RUNTIME};
    use sha2::{Digest, Sha256};
    use std::{collections::BTreeSet, fs, path::Path};

    const PINS: &str = include_str!("../profile-inputs.tsv");
    const SNAPSHOT: &str = "tools/StrataLint.Engine/Runtime/GitRepositorySnapshotReader.cs";
    const READER_SHA: &str = "babfccff10f5d611f41c45d49b709368df849cbd5130875425797acc6416cb63";

    struct Pin<'a> {
        version: &'a str,
        build: &'a str,
        symbols: bool,
        digest: &'a str,
    }

    fn select<'a>(pins: &'a str, platform: &str) -> Result<Vec<Pin<'a>>> {
        let index = match platform {
            "linux-x86_64" => 0,
            "linux-aarch64" => 1,
            "macos-aarch64" => 2,
            _ => return Err("unsupported profile platform".into()),
        };
        let mut versions = BTreeSet::new();
        let mut result = Vec::new();
        for line in pins.lines() {
            let [version, build, count, linux, arm, mac]: [&str; 6] = line
                .split('\t')
                .collect::<Vec<_>>()
                .try_into()
                .map_err(|_| "bad profile input")?;
            let digest = [linux, arm, mac][index];
            let symbols = count == "42";
            if !version.starts_with("0.1.0-")
                || !version
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'.' | b'-'))
                || !versions.insert(version)
                || digest.len() != 64
                || !digest.bytes().all(|c| c.is_ascii_hexdigit())
                || !matches!(count, "39" | "42")
                || !matches!(build, "base" | "archive" | "snapshot")
                || !recipe(
                    build == "snapshot",
                    build == "archive",
                    symbols,
                    version == "0.1.0-beta.4.pr.299",
                    matches!(
                        version,
                        "0.1.0-beta.2.pr.448" | "0.1.0-beta.5.pr.451" | "0.1.0-beta.9.pr.526"
                    ),
                    matches!(
                        version,
                        "0.1.0-alpha.10.pr.180" | "0.1.0-alpha.14.pr.279" | "0.1.0-alpha.16.pr.459"
                    ),
                )
            {
                return Err(format!("invalid profile input: {version}").into());
            }
            result.push(Pin {
                version,
                build,
                symbols,
                digest,
            });
        }
        if result.len() != 27 {
            return Err("incomplete profile inputs".into());
        }
        Ok(result)
    }

    // Reuse the authenticated #451 input already fetched for the host
    // profiles. No old binary or managed build participates in this package.
    pub(crate) fn lake_inputs(
        originals: &Path,
        platform: &str,
        payload: &Path,
        dependencies: bool,
    ) -> Result<()> {
        let pin = select(PINS, platform)?
            .into_iter()
            .find(|p| p.version == "0.1.0-beta.5.pr.451")
            .ok_or("missing Lake source profile")?;
        let files = original(
            &originals.join(format!("{}.tar.gz", pin.version)),
            pin.digest,
        )?;
        let names = crate::lake_inputs::manifest(dependencies);
        for name in names.lines() {
            let (data, mode) = files
                .get(name)
                .ok_or_else(|| format!("missing Lake source: {name}"))?;
            if *mode != 0o644 {
                return Err(format!("unexpected Lake source mode: {name}").into());
            }
            write_blob(&payload.join(name), data, *mode)?;
        }
        // The Actions worker has its selection compiled in. The public
        // launcher also validates a manifest on disk.
        if !dependencies {
            write_blob(&payload.join("runtime-files.txt"), names.as_bytes(), 0o644)?;
        }
        Ok(())
    }

    // Only original member names and permissions may enter the output. In
    // particular the private reader overlay never alters the source payload.
    pub(crate) fn assemble(
        issued: &Path,
        originals: &Path,
        output: &Path,
        platform: &str,
    ) -> Result<()> {
        let pins = select(PINS, platform)?;
        if output.try_exists()? {
            return Err("profile output already exists".into());
        }
        let parent = output.parent().ok_or("missing output parent")?;
        let tmp = tempfile::Builder::new()
            .prefix(".profile-")
            .tempdir_in(parent)?;
        let stage = tmp.path().canonicalize()?;
        let ready = stage.join("ready");
        fs::create_dir(&ready)?;
        let inputs = Issued::open(issued, platform)?;
        for build in ["base", "archive", "snapshot"] {
            let root = stage.join(build);
            let source = root.join("source");
            let symbols = root.join("symbols");
            inputs.profile_source(&source, build == "archive")?;
            let mut compiled = false;
            for pin in pins.iter().filter(|p| p.build == build) {
                let name = format!("{}.tar.gz", pin.version);
                let mut files = original(&originals.join(&name), pin.digest)?;
                if !compiled {
                    if build == "snapshot" {
                        let (snapshot, mode) =
                            files.get(SNAPSHOT).ok_or("missing snapshot reader")?;
                        if *mode != 0o644 || format!("{:x}", Sha256::digest(snapshot)) != READER_SHA
                        {
                            return Err("snapshot reader mismatch".into());
                        }
                        fs::write(source.join(SNAPSHOT), snapshot)?;
                    }
                    publish(
                        &source,
                        &root,
                        &root.join("nuget"),
                        (build == "base").then_some(symbols.as_path()),
                    )?;
                    compiled = true;
                }
                let payload = tempfile::tempdir_in(&root)?;
                let mut replaced = 0;
                let mut debug = 0;
                let (launcher, mode) = files.remove(RUNTIME).ok_or("missing profile launcher")?;
                let metadata = files.contains_key("provenance.json")
                    && files.contains_key("runtime-files.txt");
                for (path, (bytes, mode)) in files {
                    let data = match path.strip_prefix("managed/") {
                        Some(file) if file.ends_with(".pdb") => {
                            debug += 1;
                            fs::read(symbols.join(file))?
                        }
                        Some(_) => {
                            replaced += 1;
                            fs::read(root.join(&path))?
                        }
                        None => bytes,
                    };
                    write_blob(&payload.path().join(path), &data, mode)?;
                }
                if !layout(mode == 0o755, metadata, replaced, pin.symbols, debug) {
                    return Err(format!("unexpected profile layout: {name}").into());
                }
                write_blob(&payload.path().join(RUNTIME), &launcher, mode)?;
                package_runtime(payload.path(), &ready.join(name), RUNTIME, &launcher)?;
            }
        }
        fs::rename(ready, output)?;
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn lake_manifest_matches_issued_lean_sources() {
            let inputs = crate::lake_inputs::manifest(true);
            assert_eq!(inputs.lines().count(), 7);
            assert_eq!(
                format!("{:x}", Sha256::digest(inputs.as_bytes())),
                "d2ded7b781ac43f2d66a0c65583578a7036664cb1b854cf20e59b3fb3031d07d"
            );
            let manifest = crate::lake_inputs::manifest(false);
            assert_eq!(manifest.lines().count(), 147);
            assert_eq!(
                format!("{:x}", Sha256::digest(manifest.as_bytes())),
                "2731a22c3d95901a95af40b78ced5c8686487db54513345b8453677adc64af4a"
            );
        }

        #[test]
        fn full_versions_select_readers_and_symbols_independently() -> Result<()> {
            for platform in ["macos-aarch64", "linux-aarch64", "linux-x86_64"] {
                let pins = select(PINS, platform)?;
                assert_eq!(pins.iter().filter(|p| p.symbols).count(), 3);
                assert_eq!(pins.iter().filter(|p| p.build == "archive").count(), 3);
                assert_eq!(pins.iter().filter(|p| p.build == "snapshot").count(), 1);
                assert!(pins
                    .iter()
                    .any(|p| p.version.ends_with("pr.220") && p.build == "base"));
            }
            assert!(select(PINS, "linux").is_err());
            assert!(select(&PINS.replace("base\t42", "base\t39"), "linux-aarch64").is_err());
            assert!(select(&PINS.replace("snapshot", "base"), "macos-aarch64").is_err());
            assert!(select(
                &PINS.replace("beta.3.pr.220", "beta.4.pr.299"),
                "linux-x86_64"
            )
            .is_err());
            assert!(select(&PINS.replace("archive\t39", "archive\t42"), "linux-x86_64").is_err());
            assert!(select(&format!("{PINS}{PINS}"), "linux-x86_64").is_err());
            Ok(())
        }
        #[test]
        #[ignore = "requires the issued build input fixture"]
        fn reject_substituted_archive_before_publishing_any_output() -> Result<()> {
            let platform = std::env::var("TRURETURING_FIXTURE_PLATFORM")?;
            let issued = std::path::PathBuf::from(
                std::env::var_os("TRURETURING_ISSUED_FIXTURE").ok_or("missing fixture")?,
            );
            let tmp = tempfile::tempdir()?;
            let output = tmp.path().join("out");
            let first = &select(PINS, &platform)?[0];
            let original = tmp.path().join(format!("{}.tar.gz", first.version));
            fs::copy(
                issued.join(format!("{RUNTIME}-{platform}.tar.gz")),
                &original,
            )?;
            fs::copy(&original, tmp.path().join("0.1.0-beta.5.pr.451.tar.gz"))?;
            for dependencies in [false, true] {
                assert!(lake_inputs(tmp.path(), &platform, &output, dependencies)
                    .unwrap_err()
                    .to_string()
                    .contains("archive digest mismatch"));
                assert!(!output.exists());
            }
            let error = assemble(&issued, tmp.path(), &output, &platform).unwrap_err();
            assert!(error.to_string().contains("archive digest mismatch"));
            assert!(!output.exists());
            fs::create_dir(&output)?;
            assert!(assemble(&issued, tmp.path(), &output, &platform)
                .unwrap_err()
                .to_string()
                .contains("already exists"));
            Ok(())
        }
        #[test]
        fn refuse_partial_or_mixed_layouts() {
            assert!(layout(true, true, 39, true, 3));
            assert!(layout(true, true, 39, false, 0));
            assert!(!layout(false, true, 39, false, 0));
            assert!(!layout(true, false, 39, true, 3));
            assert!(!layout(true, true, 38, true, 3));
            assert!(!layout(true, true, 39, true, 2));
            assert!(!layout(true, true, 39, false, 3));
        }
    }
}
