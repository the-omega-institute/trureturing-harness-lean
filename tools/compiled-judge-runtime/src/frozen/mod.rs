//! The entire two-file read runs with one checkout and installation lease.
mod graph;
pub(crate) mod inventory;
mod layout;
mod measurement;
mod prepare;
mod stage;
#[cfg(any(test, verus_keep_ghost))]
mod tests;

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (program@ == "lake".spec_bytes())))]
fn lake_reader(program: &[u8]) -> bool {
    crate::byte_match::same_bytes(program, "lake".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (valid_names && unique && !occupied)
))]
fn admit(valid_names: bool, unique: bool, occupied: bool) -> bool {
    valid_names && unique && !occupied
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (complete && stable && !interrupted)
))]
fn publish(complete: bool, stable: bool, interrupted: bool) -> bool {
    complete && stable && !interrupted
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::read;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::{interrupt, public_build, workspace::native::*};
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::{
        collections::BTreeMap,
        env,
        ffi::OsStr,
        fs::{self, File},
        io::{Read, Seek, Write},
        os::unix::fs::MetadataExt,
        path::{Path, PathBuf},
        process::Command,
    };

    #[derive(Debug)]
    struct Failed(u8);
    impl std::fmt::Display for Failed {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(f, "frozen reader child exited {}", self.0)
        }
    }
    impl std::error::Error for Failed {}

    // The process boundary is shared by discovery, staged compiler queries and audit.
    pub(super) trait Execute {
        fn search_path(&self) -> Result<std::ffi::OsString>;
        fn invoke(&self, cmd: &mut Command, input: &[u8]) -> Result<Vec<u8>>;
    }

    pub(super) struct Guards {
        checkout: File,
        installation: File,
    }

    impl Execute for Guards {
        fn search_path(&self) -> Result<std::ffi::OsString> {
            env::var_os("PATH").ok_or_else(|| "missing interface inventory PATH".into())
        }

        fn invoke(&self, cmd: &mut Command, input: &[u8]) -> Result<Vec<u8>> {
            let mut stdin = tempfile::tempfile()?;
            stdin.write_all(input)?;
            stdin.rewind()?;
            let mut output = tempfile::tempfile()?;
            cmd.stdin(stdin).stdout(output.try_clone()?);
            let code = public_build::guarded_launch(cmd, &self.checkout, Some(&self.installation))?;
            if let Some(exit) = interrupt::signal_exit().or((code != 0).then_some(code)) {
                return Err(Box::new(Failed(exit)));
            }
            output.rewind()?;
            let mut bytes = Vec::new();
            output.read_to_end(&mut bytes)?;
            Ok(bytes)
        }
    }

    pub(super) fn clean(root: &Path, program: impl AsRef<OsStr>) -> Command {
        let mut cmd = command(program);
        cmd.current_dir(root)
            .env("PWD", root)
            .env("FULL_BUILD", "0")
            .env("GIT_OPTIONAL_LOCKS", "0")
            .env("GIT_NO_LAZY_FETCH", "1");
        for key in [
            "LEAN_PATH",
            "LEAN_SRC_PATH",
            "OMEGA_CACHE_CONSUMER_MODE",
            "OMEGA_OFFICIAL_AXIOM_REPORT",
            "GIT_DIR",
            "GIT_WORK_TREE",
            "GIT_INDEX_FILE",
            "GIT_COMMON_DIR",
            // The interface inventory and recursive Lean source queries use
            // their own pathspecs, including in Git children of Lake.
            "GIT_LITERAL_PATHSPECS",
            "GIT_GLOB_PATHSPECS",
            "GIT_NOGLOB_PATHSPECS",
            "GIT_ICASE_PATHSPECS",
        ] {
            cmd.env_remove(key);
        }
        for (key, _) in
            env::vars_os().filter(|(key, _)| key.as_encoded_bytes().starts_with(b"OMEGA_FROZEN_"))
        {
            cmd.env_remove(key);
        }
        cmd
    }

    pub(super) fn json(bytes: &[u8]) -> Result<Value> {
        Ok(serde_json::from_slice::<crate::unique_json::Unique>(bytes)?.0)
    }

    pub(super) fn load(path: &Path) -> Result<Value> {
        require_file(path)?;
        json(&fs::read(path)?)
    }

    #[derive(PartialEq, Eq)]
    pub(super) struct Stamp {
        pub hash: [u8; 32],
        dev: u64,
        ino: u64,
        sec: i64,
        nsec: i64,
    }

    pub(super) fn stamp(path: &Path) -> Result<Stamp> {
        require_file(path)?;
        let mut file = File::open(path)?;
        let mut hash = Sha256::new();
        std::io::copy(&mut file, &mut hash)?;
        let m = file.metadata()?;
        Ok(Stamp {
            hash: hash.finalize().into(),
            dev: m.dev(),
            ino: m.ino(),
            sec: m.ctime(),
            nsec: m.ctime_nsec(),
        })
    }

    #[derive(Default)]
    pub(super) struct Inputs(BTreeMap<PathBuf, Stamp>);
    impl Inputs {
        pub fn track(&mut self, path: &Path) -> Result<()> {
            if !self.0.contains_key(path) {
                self.0.insert(path.to_owned(), stamp(path)?);
            }
            Ok(())
        }
        pub fn stable(&self) -> Result<bool> {
            for (path, before) in &self.0 {
                if &stamp(path)? != before {
                    return Err(format!("changed frozen input: {}", path.display()).into());
                }
            }
            Ok(true)
        }
    }

    pub(super) struct Reader<'a> {
        pub root: &'a Path,
        pub work: &'a Path,
        pub omega: PathBuf,
        pub inspector: PathBuf,
        pub run: &'a dyn Execute,
    }

    impl Reader<'_> {
        pub fn call(&self, cmd: &mut Command) -> Result<Vec<u8>> {
            // Lake checks every package with git diff, even for env and --no-build.
            // Only the interface inventory needs the script-only Lake adapter.
            if lake_reader(cmd.get_program().as_encoded_bytes()) {
                inventory::configure_git(
                    cmd,
                    self.root,
                    &self.work.join("reader-bin"),
                    &self.run.search_path()?,
                )?;
            }
            self.run.invoke(cmd, &[])
        }
        pub fn text(&self, cmd: &mut Command) -> Result<String> {
            Ok(String::from_utf8(self.call(cmd)?)?
                .trim_end_matches(['\n', '\r'])
                .to_owned())
        }
        pub fn measure(&self, label: &str, names: &[String], search: &OsStr) -> Result<Vec<Value>> {
            let input = self.work.join(format!("{label}-request.json"));
            let response = self.work.join(format!("{label}-measurement.json"));
            fs::write(&input, serde_json::to_vec(names)?)?;
            self.call(
                clean(self.root, &self.inspector)
                    .env("LEAN_PATH", search)
                    .arg("--frozen-dependencies-v1")
                    .arg(&input)
                    .arg(&response),
            )?;
            require_file(&response)?;
            measurement::decode(&fs::read(response)?, names)
        }
    }

    pub(super) fn transaction(
        root: &Path,
        request: &Path,
        dest: &Path,
        run: &dyn Execute,
    ) -> Result<()> {
        require_file(request)?;
        let mut inputs = Inputs::default();
        inputs.track(request)?;
        let names: Vec<String> = serde_json::from_slice(&fs::read(request)?)?;
        if !admit(
            names.iter().all(|n| crate::inputs::report_name(n)),
            names
                .iter()
                .collect::<std::collections::BTreeSet<_>>()
                .len()
                == names.len(),
            kind(dest)?.is_some(),
        ) {
            return Err("invalid module request or occupied frozen destination".into());
        }
        // macOS can supply /var for a temporary directory under /private/var.
        // Resolve the parent once, before creating any products checked by copy.
        let parent = dest
            .parent()
            .ok_or("missing output directory")?
            .canonicalize()?;
        let stage = tempfile::Builder::new()
            .prefix(".frozen-measure-")
            .tempdir_in(parent)?;
        inventory::git_bin(&stage.path().join("reader-bin"))?;
        let reader = Reader {
            root,
            work: stage.path(),
            omega: root.join(".lake/packages/omegamath"),
            inspector: root.join(".lake/build/lean-inspector/producer/bin/reportInspector"),
            run,
        };
        let prepared = prepare::admit(&reader, &names, &mut inputs)?;
        let graph = prepare::discover(&reader, &prepared, &mut inputs)?;
        let selected = graph::select(&graph.edges, &names)?;
        let (rows, snapshots) = if selected.is_empty() {
            let rows = measurement::Certified::default().finish(
                prepared.original,
                &Default::default(),
                &Default::default(),
            )?;
            (rows, stage::Snapshots::default())
        } else {
            stage::compare(&reader, &prepared, &graph, &selected, &mut inputs)?
        };
        prepare::check_packages(&reader)?;
        snapshots.verify()?;
        let response = stage.path().join("response.json");
        let mut file = File::create_new(&response)?;
        serde_json::to_writer(&mut file, &rows)?;
        file.write_all(b"\n")?;
        drop(file);
        let ordered = rows.len() == names.len()
            && rows
                .iter()
                .zip(&names)
                .all(|(row, name)| row["module"] == *name && row["strictEligible"].is_boolean());
        if !publish(
            ordered,
            inputs.stable()?,
            interrupt::signal_exit().is_some(),
        ) {
            return Err("incomplete or interrupted frozen read".into());
        }
        fs::hard_link(response, dest)?;
        Ok(())
    }

    impl Guards {
        pub(super) fn acquire(root: &Path) -> Result<Self> {
            let (_, installation) = shared_guard(root)?;
            read_guard(&installation, true)?;
            Ok(Self {
                installation,
                checkout: public_build::checked_checkout(root)?,
            })
        }
    }

    pub(crate) fn read(root: &Path, request: &OsStr, dest: &OsStr) -> Result<u8> {
        let guards = Guards::acquire(root)?;
        let scope = interrupt::start(interrupt::record)?;
        let result = transaction(root, &root.join(request), &root.join(dest), &guards);
        if let Some(code) = scope.finish() {
            return Ok(code);
        }
        match result {
            Ok(()) => Ok(0),
            Err(err) => match err.downcast::<Failed>() {
                Ok(failed) => Ok(failed.0),
                Err(e) => Err(e),
            },
        }
    }
}
