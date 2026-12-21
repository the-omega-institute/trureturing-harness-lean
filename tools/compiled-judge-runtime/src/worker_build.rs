//! Build the Report candidate from its two independent local Git revisions.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> runtime && publication && declared,
))]
fn paired(runtime: bool, publication: bool, declared: bool) -> bool {
    runtime && publication && declared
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
    use super::{member, paired, worker_package_source::extract};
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

    struct Source {
        revision: &'static str,
        lock: &'static str,
        project: &'static str,
        paths: &'static [&'static str],
        bins: &'static [&'static str],
    }

    const WORKER: Source = Source {
        revision: "5c48af2591459e041daab6ccbb400bdcd1eb2198",
        lock: "fda3a0425d0f07eca46a3f0b4c15357c7ce056860fa8f176558e3539253ac0ad",
        project: "tools/compiled-judge-runtime",
        paths: &["tools/compiled-judge-runtime"],
        bins: &[RUNTIME, ASSEMBLER],
    };

    const PUBLICATION: Source = Source {
        revision: "f7fcbed6aab6e9026b0165c60d8f1b657ff0de64",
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

    // Check the archive itself. A digest in the assembler's JSON alone cannot
    // establish that both installed programs are the files just built.
    fn verify(reader: impl Read, runtime: &str, publisher: &str) -> Result<Value> {
        let mut archive = tar::Archive::new(reader);
        let mut actual = [None, None];
        let mut provenance: Option<Value> = None;
        for entry in archive.entries()? {
            let mut entry = entry?;
            let path = entry.path()?;
            let Some(index) = [RUNTIME, PUBLISHER, "provenance.json"]
                .iter()
                .position(|key| path == Path::new(key))
            else {
                continue;
            };
            let seen = if index == 2 {
                provenance.is_some()
            } else {
                actual[index].is_some()
            };
            let header = entry.header();
            if !member(
                seen,
                header.entry_type().is_file(),
                index != 2,
                header.mode()?,
            ) {
                return Err(format!("invalid Report worker member: {}", path.display()).into());
            }
            if index == 2 {
                provenance = Some(serde_json::from_reader(&mut entry)?);
            } else {
                actual[index] = Some(digest(&mut entry)?);
            }
        }
        let record = provenance.ok_or("missing Report worker provenance")?;
        if !paired(
            actual[0].as_deref() == Some(runtime),
            actual[1].as_deref() == Some(publisher),
            record["native_sha256"][RUNTIME] == runtime
                && record["native_sha256"][PUBLISHER] == publisher,
        ) {
            return Err("Report worker native programs differ from the pinned build".into());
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
        let provenance = verify(&mut gzip, &hashes[0], &hashes[1])?;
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
            let doc = json!({"native_sha256":{(RUNTIME):r, (PUBLISHER):p}});
            let bytes = serde_json::to_vec(&doc)?;
            let rows: [(&str, &[u8], u32); 3] = [
                (RUNTIME, b"runtime", 0o755),
                (PUBLISHER, b"publication", 0o755),
                ("provenance.json", &bytes, 0o644),
            ];
            let inspect = |items: &[(&str, &[u8], u32)]| verify(archive(items)?.as_slice(), &r, &p);
            assert_eq!(inspect(&rows)?, doc);
            for i in 0..rows.len() {
                let mut missing = rows.to_vec();
                missing.remove(i);
                assert!(inspect(&missing).is_err());
                let mut duplicate = rows.to_vec();
                duplicate.push(rows[i]);
                assert!(inspect(&duplicate).is_err());
            }
            for i in 0..2 {
                let mut altered = rows;
                altered[i].1 = b"other";
                assert!(inspect(&altered).is_err());
                let mut stripped = rows;
                stripped[i].2 = 0o644;
                assert!(inspect(&stripped).is_err());
            }
            let mut wrong = rows;
            wrong[2].1 = br#"{"native_sha256":{}}"#;
            assert!(inspect(&wrong).is_err());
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
