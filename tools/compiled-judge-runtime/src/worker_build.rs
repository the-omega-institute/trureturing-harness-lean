//! Build the Report candidate from its two independent local Git revisions.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> first && second && declared,
))]
fn paired(first: bool, second: bool, declared: bool) -> bool {
    first && second && declared
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> !seen && regular && (!executable || (mode & 0o111u32) != 0),
))]
fn member(seen: bool, regular: bool, executable: bool, mode: u32) -> bool {
    !seen && regular && (!executable || mode & 0o111 != 0)
}

#[cfg(not(verus_keep_ghost))]
mod worker_package_source;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    native::run()
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::worker_package_source::{extract, pins::*};
    use super::{member, paired};
    use flate2::read::GzDecoder;
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::env;
    use std::fs::{self, File};
    use std::io::{self, Read};
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitCode};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    const RUNTIME: &str = "trureturing-compiled-judge-runtime";
    const PUBLISHER: &str = "trureturing-compiler-publication";
    const ASSEMBLER: &str = "package-report-worker";
    const RUST: &str = "1.95.0";
    const YAML_DOTNET_OLD: &str = "16.3.0";
    const YAML_DOTNET_NEW: &str = "18.1.2";
    const YAML_DOTNET_LOCK_HASH: &str =
        "tICOyA2dfHxfaz1zYUQuos988sMUk/EMjmZ+BR97Y0I6vdjwSdAsIiZM5ev8abxYc+8Sbej1mYCYT2J3sjJ98w==";
    const YAML_DOTNET_ARCHIVE_SHA512: &str =
        "lR1zX7HbKlNMyjGXZ83oNhqdIBh7GsGw7TZi0O6SSmUty/AESi+xWmUeTKryX03ZWA+mlwm0+aPs/nc46/JURQ==";
    const YAML_DOTNET_SCOPE: [&str; 3] = [
        "Directory.Packages.props",
        "tools/StrataLint.Engine/packages.lock.json",
        "tools/StrataLint.Lean/packages.lock.json",
    ];

    struct Source {
        revision: &'static str,
        lock: &'static str,
        project: &'static str,
        paths: &'static [&'static str],
        bins: &'static [&'static str],
    }

    const WORKER: Source = Source {
        revision: "d9919a4624c3cc6a781a83a57d71dea45be2c6fc",
        lock: "fda3a0425d0f07eca46a3f0b4c15357c7ce056860fa8f176558e3539253ac0ad",
        project: "tools/compiled-judge-runtime",
        paths: &["tools/compiled-judge-runtime"],
        bins: &[RUNTIME, ASSEMBLER],
    };

    const PUBLICATION: Source = Source {
        revision: "af457969f92d9d6fd9567bfc79b7ab618bf699c3",
        lock: "c68a992934f7b943cf17edd24e8cc40c2dd95e6daf90f1fe4e41977b6292e053",
        project: "compiler-cache",
        paths: &[
            "compiler-cache",
            "tools/compiled-judge-runtime/src/inspector_material.rs",
            "tools/compiled-judge-runtime/src/inspector_rows.rs",
            "tools/shared/scoped_install.rs",
        ],
        bins: &[PUBLISHER],
    };

    fn digest(mut input: impl Read) -> io::Result<String> {
        let mut hash = Sha256::new();
        io::copy(&mut input, &mut hash)?;
        Ok(format!("{:x}", hash.finalize()))
    }

    impl Source {
        fn prepare(&self, git: &Path, root: &Path) -> Result<()> {
            extract(git, root, self.paths, self.revision)?;
            self.check_lock(root)
        }

        fn check_lock(&self, root: &Path) -> Result<()> {
            let lock = root.join(self.project).join("Cargo.lock");
            if digest(File::open(&lock)?)? != self.lock {
                return Err(format!("unexpected lock file at {}", lock.display()).into());
            }
            Ok(())
        }

        fn build(&self, source: &Path) -> Result<PathBuf> {
            let target = source.join("target");
            let mut cargo = Command::new("cargo");
            cargo
                .current_dir(source.join(self.project))
                .arg(format!("+{RUST}"))
                .args([
                    "build",
                    "--release",
                    "--locked",
                    "--offline",
                    "--target-dir",
                ])
                .arg(&target);
            for bin in self.bins {
                cargo.args(["--bin", bin]);
            }
            let status = cargo.status()?;
            if !status.success() {
                return Err(format!("{} build failed: {status}", self.project).into());
            }
            Ok(target.join("release"))
        }
    }

    // Resolve these blobs independently of the assembler's source selection.
    fn inspector_hashes(tools: &Path, root: &Path) -> Result<[String; 4]> {
        let inputs = tempfile::tempdir_in(root)?;
        extract(tools, inputs.path(), &INSPECTOR_FILES, REVISION)?;
        let [inspector, lakefile, materials, native] =
            INSPECTOR_FILES.map(|path| digest(File::open(inputs.path().join(path))?));
        Ok([inspector?, lakefile?, materials?, native?])
    }

    fn verify(
        reader: impl Read,
        binaries: &[String; 2],
        sources: &[String; 4],
        expected_shard: &str,
    ) -> Result<Value> {
        let mut archive = tar::Archive::new(reader);
        let mut actual = [None, None, None, None, None, None, None];
        let mut provenance: Option<Value> = None;
        for entry in archive.entries()? {
            let mut entry = entry?;
            let path = entry.path()?;
            let Some(index) = [
                RUNTIME,
                PUBLISHER,
                INSPECTOR_FILES[0],
                INSPECTOR_FILES[1],
                INSPECTOR_FILES[2],
                INSPECTOR_FILES[3],
                SHARD_FILE,
                "provenance.json",
            ]
            .iter()
            .position(|key| path == Path::new(key)) else {
                continue;
            };
            if index == 6 && entry.header().mode()? != 0o644 {
                return Err("unexpected Report shard reader permissions".into());
            }
            let metadata = index == actual.len();
            let seen = if metadata {
                provenance.is_some()
            } else {
                actual[index].is_some()
            };
            let header = entry.header();
            if !member(
                seen,
                header.entry_type().is_file(),
                index < binaries.len(),
                header.mode()?,
            ) {
                return Err(format!("invalid Report worker member: {}", path.display()).into());
            }
            if metadata {
                provenance = Some(serde_json::from_reader(&mut entry)?);
            } else {
                actual[index] = Some(digest(&mut entry)?);
            }
        }
        let record = provenance.ok_or("missing Report worker provenance")?;
        if !paired(
            actual[0].as_ref() == Some(&binaries[0]),
            actual[1].as_ref() == Some(&binaries[1]),
            record["native_sha256"][RUNTIME] == binaries[0]
                && record["native_sha256"][PUBLISHER] == binaries[1],
        ) {
            return Err("Report worker native programs differ from the pinned build".into());
        }
        if !paired(
            actual[2].as_ref() == Some(&sources[0]),
            actual[3].as_ref() == Some(&sources[1]),
            record["revision"] == REVISION,
        ) {
            return Err("Report worker Inspector inputs differ from the pinned sources".into());
        }
        if !paired(
            actual[4].as_ref() == Some(&sources[2]),
            actual[5].as_ref() == Some(&sources[3]),
            record["inspector"]["revision"] == REVISION
                && record["inspector"]["files"] == json!(INSPECTOR_FILES),
        ) {
            return Err("Report worker Python adapters differ from the pinned sources".into());
        }
        let shard = &record["shard_reader"];
        if !paired(
            actual[6].as_deref() == Some(expected_shard),
            shard["original_sha256"] == SHARD_INPUT && shard["installed_sha256"] == expected_shard,
            shard["revision"] == REVISION && shard["files"] == json!([SHARD_FILE]),
        ) {
            return Err("Report shard reader differs from the pinned adapter".into());
        }
        let yaml = &record["yaml_dotnet"];
        if yaml["from"] != YAML_DOTNET_OLD
            || yaml["to"] != YAML_DOTNET_NEW
            || yaml["content_hash"] != YAML_DOTNET_LOCK_HASH
            || yaml["archive_sha512"] != YAML_DOTNET_ARCHIVE_SHA512
            || yaml["scope"] != json!(YAML_DOTNET_SCOPE)
        {
            return Err("Report worker YamlDotNet provenance is not the pinned upgrade".into());
        }
        Ok(record)
    }

    fn build(git: &Path, tools: &Path, root: &Path) -> Result<()> {
        fs::create_dir(root)?;
        let root = root.canonicalize()?;
        let worker = root.join("worker");
        let publication = root.join("publication");
        WORKER.prepare(git, &worker)?;
        PUBLICATION.prepare(git, &publication)?;
        let bins = WORKER.build(&worker)?;
        let runtime = bins.join(RUNTIME);
        let assembler = bins.join(ASSEMBLER);
        let publisher = PUBLICATION.build(&publication)?.join(PUBLISHER);
        let hashes = [
            digest(File::open(&runtime)?)?,
            digest(File::open(&publisher)?)?,
        ];
        let staging = tempfile::tempdir_in(&root)?;
        let archive = staging.path().join("worker.tar.gz");
        let status = Command::new(&assembler)
            .arg(tools)
            .arg(&runtime)
            .arg(&publisher)
            .arg(&archive)
            .status()?;
        if !status.success() {
            return Err(format!("Report worker assembly failed: {status}").into());
        }
        let mut gzip = GzDecoder::new(File::open(&archive)?);
        let sources = inspector_hashes(tools, &root)?;
        let provenance = verify(&mut gzip, &hashes, &sources, SHARD_OUTPUT)?;
        io::copy(&mut gzip, &mut io::sink())?;
        let evidence = json!({
            "worker": {"revision": WORKER.revision, "cargo_lock_sha256": WORKER.lock},
            "publication": {"revision": PUBLICATION.revision, "cargo_lock_sha256": PUBLICATION.lock},
            "rust": RUST, "os": env::consts::OS, "arch": env::consts::ARCH,
            "assembler_sha256": digest(File::open(assembler)?)?,
            "archive_sha256": digest(File::open(&archive)?)?,
            "provenance": provenance,
        });
        fs::write(staging.path().join("build.json"), format!("{evidence:#}\n"))?;
        fs::rename(staging.path(), root.join("candidate"))?;
        Ok(())
    }

    pub(super) fn run() -> ExitCode {
        let args: Vec<_> = env::args_os().skip(1).map(PathBuf::from).collect();
        let [git, tools, root] = args.as_slice() else {
            eprintln!("usage: build-report-worker HARNESS_GIT TOOLS_GIT NEW_BUILD_DIRECTORY");
            return ExitCode::from(2);
        };
        match build(git, tools, root) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("Report worker build: {error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn archive(rows: &[(&str, &[u8], u32)]) -> Result<Vec<u8>> {
            let mut tar = tar::Builder::new(Vec::new());
            for &(name, bytes, mode) in rows {
                let mut header = tar::Header::new_gnu();
                header.set_size(bytes.len() as u64);
                header.set_mode(mode);
                header.set_cksum();
                tar.append_data(&mut header, name, bytes)?;
            }
            Ok(tar.into_inner()?)
        }

        #[test]
        fn requires_unique_executable_members_and_consistent_provenance() -> Result<()> {
            let r = digest(&b"runtime"[..])?;
            let p = digest(&b"publication"[..])?;
            let shard = digest(&b"reader"[..])?;
            let doc = json!({
                "yaml_dotnet": {"from": YAML_DOTNET_OLD, "to": YAML_DOTNET_NEW,
                    "content_hash": YAML_DOTNET_LOCK_HASH,
                    "archive_sha512": YAML_DOTNET_ARCHIVE_SHA512,
                    "scope": YAML_DOTNET_SCOPE},
                "shard_reader": {"revision": REVISION, "files": [SHARD_FILE],
                    "original_sha256": SHARD_INPUT, "installed_sha256": shard},
                "revision": REVISION,
                "inspector": {"revision": REVISION, "files": INSPECTOR_FILES},
                "native_sha256":{(RUNTIME):r, (PUBLISHER):p}
            });
            let binaries = [r, p];
            let sources = [
                digest(&b"inspector"[..])?,
                digest(&b"original lakefile"[..])?,
                digest(&b"materials"[..])?,
                digest(&b"native"[..])?,
            ];
            let bytes = serde_json::to_vec(&doc)?;
            let rows: [(&str, &[u8], u32); 8] = [
                (RUNTIME, b"runtime", 0o755),
                (PUBLISHER, b"publication", 0o755),
                ("provenance.json", &bytes, 0o644),
                (
                    "tools/lean-inspector/lakefile.lean",
                    b"original lakefile",
                    0o644,
                ),
                ("tools/lean-inspector/Inspector.lean", b"inspector", 0o644),
                ("tools/lean-inspector/materials.py", b"materials", 0o644),
                ("tools/lean-inspector/native.py", b"native", 0o644),
                (SHARD_FILE, b"reader", 0o644),
            ];
            let inspect = |items: &[(&str, &[u8], u32)]| {
                verify(archive(items)?.as_slice(), &binaries, &sources, &shard)
            };
            assert_eq!(inspect(&rows)?, doc);
            for i in 0..rows.len() {
                let mut missing = rows.to_vec();
                missing.remove(i);
                assert!(inspect(&missing).is_err());
                let mut duplicate = rows.to_vec();
                duplicate.push(rows[i]);
                assert!(inspect(&duplicate).is_err());
            }
            let mut executable = rows;
            executable[7].2 = 0o755;
            assert!(inspect(&executable).is_err());
            for i in [0, 1, 3, 4, 5, 6, 7] {
                let mut altered = rows;
                altered[i].1 = b"other";
                assert!(inspect(&altered).is_err(), "accepted altered {}", rows[i].0);
            }
            for i in 0..2 {
                let mut stripped = rows;
                stripped[i].2 = 0o644;
                assert!(inspect(&stripped).is_err());
            }
            for (pointer, value) in [
                ("/native_sha256", json!({})),
                ("/yaml_dotnet", json!({})),
                ("/revision", json!("stale")),
                ("/shard_reader/revision", json!("stale")),
                ("/shard_reader/files", json!([])),
                ("/shard_reader/original_sha256", json!("stale")),
                ("/shard_reader/installed_sha256", json!("stale")),
                ("/inspector/revision", json!("stale")),
                ("/inspector/files", json!(&INSPECTOR_FILES[..2])),
                ("/inspector/files", json!(&INSPECTOR_FILES[2..])),
            ] {
                let mut stale = doc.clone();
                *stale.pointer_mut(pointer).unwrap() = value;
                let invalid = serde_json::to_vec(&stale)?;
                let mut wrong = rows;
                wrong[2].1 = &invalid;
                assert!(inspect(&wrong).is_err(), "{pointer}");
            }
            Ok(())
        }

        #[test]
        fn bad_lock_fails_before_compilation() -> Result<()> {
            let dir = tempfile::tempdir()?;
            for pin in [WORKER, PUBLICATION] {
                let project = dir.path().join(pin.project);
                fs::create_dir_all(&project)?;
                fs::write(project.join("Cargo.lock"), "stale")?;
                assert!(pin
                    .check_lock(dir.path())
                    .unwrap_err()
                    .to_string()
                    .contains("unexpected lock"));
            }
            Ok(())
        }

        #[test]
        fn never_reuses_an_existing_build_directory() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let root = dir.path();
            fs::create_dir(root.join("candidate"))?;
            let old = root.join("candidate/worker.tar.gz");
            fs::write(&old, b"previous")?;
            let err = build(root, root, root).unwrap_err();
            assert_eq!(
                err.downcast_ref::<io::Error>().unwrap().kind(),
                io::ErrorKind::AlreadyExists
            );
            assert_eq!(fs::read(old)?, b"previous");
            Ok(())
        }
    }
}
