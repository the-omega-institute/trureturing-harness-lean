//! A sibling keeps the same relative paths to Reg and the real build outputs.
//! Lake opens the trace or the lock before rebuilding a stale configuration.
use crate::byte_match::same_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(test, derive(Debug, PartialEq))]
enum Entry {
    Link,
    Block,
    Absent,
}

#[cfg_attr(verus_keep_ghost, verus_spec(plan => ensures
    (plan.0 is Link) == olean,
    (plan.0 is Absent) == !olean,
    (plan.1 is Link) == trace,
    (plan.1 is Block) == !trace,
    plan.2 is Block,
))]
fn entries(olean: bool, trace: bool) -> (Entry, Entry, Entry) {
    (
        if olean { Entry::Link } else { Entry::Absent },
        if trace { Entry::Link } else { Entry::Block },
        Entry::Block,
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(local => ensures local == (path && !copy)))]
fn local_path(path: bool, copy: bool) -> bool {
    path && !copy
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (target.len() > 8 && target@[0] == 43 &&
      target@.subrange(target.len() as int - 7, target.len() as int) == ":report".spec_bytes()),
))]
fn report(target: &[u8]) -> bool {
    let len = target.len();
    len > 8 && target[0] == 43 && same_bytes(&target[len - 7..len], ":report".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (count > 0 && ((count == 1 && full) || (!regenerate && sparse))),
))]
fn accept(regenerate: bool, count: usize, full: bool, sparse: bool) -> bool {
    count > 0 && ((count == 1 && full) || (!regenerate && sparse))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{private, private_dir, project, run, targets};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::{
        regenerate::{observed, phase},
        workspace::native::Result,
    };
    use serde::Deserialize;
    use std::{
        collections::BTreeSet,
        env,
        ffi::{OsStr, OsString},
        fs, io,
        os::unix::{
            ffi::OsStrExt,
            fs::{symlink, PermissionsExt},
        },
        path::{Path, PathBuf},
    };

    pub(crate) fn targets(regenerate: bool, args: &[OsString]) -> bool {
        accept(
            regenerate,
            args.len(),
            args.first().is_some_and(|s| s == ":moduleReports"),
            args.iter().all(|s| report(s.as_bytes())),
        )
    }

    #[derive(Deserialize)]
    struct Manifest {
        #[serde(rename = "packagesDir")]
        dir: Option<PathBuf>,
        packages: Vec<Package>,
    }

    #[derive(Deserialize)]
    #[serde(rename_all = "camelCase")]
    struct Package {
        #[serde(rename = "type")]
        kind: String,
        #[serde(default)]
        copy: bool,
        dir: Option<PathBuf>,
        name: Option<String>,
        sub_dir: Option<PathBuf>,
        #[serde(default = "lakefile")]
        config_file: PathBuf,
    }

    fn lakefile() -> PathBuf {
        "lakefile".into()
    }

    impl Package {
        fn source(self, host: &Path, packages: &Path) -> Result<PathBuf> {
            let package = if local_path(self.kind == "path", self.copy) {
                host.join(self.dir.ok_or("missing package dir")?)
            } else {
                packages
                    .join(self.name.ok_or("missing package name")?)
                    .join(self.sub_dir.unwrap_or_default())
            };
            let mut path = package.join(self.config_file);
            if path.extension().is_none() {
                path.set_extension("lean");
            }
            Ok(path)
        }
    }

    fn add_names(names: &mut BTreeSet<OsString>, source: &Path) -> Result<()> {
        if source.extension() != Some(OsStr::new("lean")) {
            return Ok(());
        }
        let mut add = |path: &Path| -> Result<()> {
            let name = path.file_name().ok_or("missing Lake configuration name")?;
            names.insert(Path::new(name).with_extension("olean").into_os_string());
            Ok(())
        };
        add(source)?;
        // A configuration source may be absent, including the destination
        // of a symlink. Retain both spellings in that case too.
        let mut path = source.to_owned();
        loop {
            match path.canonicalize() {
                Ok(full) => return add(&full),
                Err(e) if e.kind() == io::ErrorKind::NotFound => match fs::read_link(&path) {
                    Ok(link) => {
                        path = path
                            .parent()
                            .ok_or("missing configuration parent")?
                            .join(link)
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => return add(&path),
                    Err(e) => return Err(e.into()),
                },
                Err(e) => return Err(e.into()),
            }
        }
    }

    pub(crate) fn project(from: &Path, to: &Path, except: &[&str]) -> Result<()> {
        for member in fs::read_dir(from)? {
            let member = member?;
            let name = member.file_name();
            if !except.iter().any(|skip| name == *skip) {
                symlink(member.path(), to.join(name))?;
            }
        }
        Ok(())
    }

    fn protect(original: &Path, slot: &Path, name: &OsStr) -> Result<()> {
        let olean = original.join(name);
        let trace = olean.with_extension("olean.trace");
        let lock = olean.with_extension("olean.lock");
        let saved = |p: &Path| -> Result<bool> {
            Ok(observed(p, fs::metadata(p))?.is_some_and(|f| f.is_file()))
        };
        let trace_exists = saved(&trace)?;
        let (binary, receipt, guard) = entries(saved(&olean)?, trace_exists);
        for (source, action) in [(trace, receipt), (olean, binary), (lock, guard)] {
            let dest = slot.join(
                source
                    .file_name()
                    .ok_or("missing Lake configuration name")?,
            );
            match action {
                Entry::Link => symlink(source, dest)?,
                Entry::Block => fs::create_dir(dest)?,
                Entry::Absent => (),
            }
        }
        Ok(())
    }

    pub(crate) fn private(root: &Path, view: &Path) -> Result<bool> {
        private_dir(&root.join("tools"), view, b".report-workspace-")
    }

    pub(crate) fn private_dir(parent: &Path, view: &Path, prefix: &[u8]) -> Result<bool> {
        if view.parent() != Some(parent)
            || !view
                .file_name()
                .is_some_and(|name| name.as_bytes().starts_with(prefix))
        {
            return Ok(false);
        }
        let metadata = fs::symlink_metadata(view)?;
        Ok(metadata.is_dir()
            && metadata.permissions().mode() & 0o077 == 0
            && view.canonicalize()? == view)
    }

    fn workspace(root: &Path, view: &Path) -> Result<()> {
        let tools = root.join("tools");
        let host = tools.join("lean-inspector-reg");
        if host.canonicalize()? != host {
            return Err("expected the report Lake workspace".into());
        }
        if !private(root, view)? || fs::read_dir(view)?.next().is_some() {
            return Err("expected an empty private Report workspace".into());
        }
        project(&host, view, &[".lake"])?;
        let cache = view.join(".lake");
        fs::create_dir(&cache)?;
        let original = host.join(".lake");
        if observed(&original, fs::metadata(&original))?.is_some_and(|f| f.is_dir()) {
            project(&original, &cache, &["config"])?;
        }
        let manifest: Manifest =
            serde_json::from_slice(&fs::read(host.join("lake-manifest.json"))?)?;
        let mut entries = manifest.packages;
        let overrides = original.join("package-overrides.json");
        if observed(&overrides, fs::metadata(&overrides))?.is_some() {
            let extra: Manifest = serde_json::from_slice(&fs::read(overrides)?)?;
            entries.extend(extra.packages);
        }
        let dir = host.join(
            manifest
                .dir
                .as_deref()
                .unwrap_or(Path::new(".lake/packages")),
        );
        let mut names = BTreeSet::new();
        add_names(&mut names, &host.join("lakefile.lean"))?;
        let count = entries.len();
        for entry in entries {
            add_names(&mut names, &entry.source(&host, &dir)?)?;
        }
        let config = cache.join("config");
        fs::create_dir(&config)?;
        // Lake 4.35 loads the root and at most one configuration per entry.
        for index in 0..=count {
            let slot = config.join(index.to_string());
            fs::create_dir(&slot)?;
            let saved = original.join("config").join(index.to_string());
            for name in &names {
                protect(&saved, &slot, name)?;
            }
        }
        Ok(())
    }

    pub(crate) fn run(
        root: &Path,
        view: &Path,
        invoke: impl FnOnce(&Path) -> Result<u8>,
    ) -> Result<u8> {
        let log = env::var_os("STRATALINT_INSPECTOR_PHASES");
        let emit = |state| phase("native-prebuilt-workspace", log.as_deref(), state);
        emit(None);
        let result = workspace(root, view).and_then(|()| {
            let status = match crate::interrupt::signal_exit() {
                Some(code) => Ok(code),
                None => invoke(view),
            };
            if matches!(status, Ok(code) if code != 0) {
                eprintln!(concat!(
                    "For missing or stale Lake configurations, run make ",
                    "lean-report-prepare with the same LEAN_TARGETS or FULL_BUILD=1."
                ));
            }
            status
        });
        emit(Some(matches!(result, Ok(0))));
        result
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn run(root: &Path, invoke: impl FnOnce(&Path) -> Result<u8>) -> Result<u8> {
            crate::lake::prebuilt::in_view(root, |view| super::run(root, view, invoke))
        }

        #[test]
        fn callback_cannot_project_into_existing_or_linked_directories() -> Result<()> {
            let fixture = tempfile::tempdir()?;
            let root = fixture.path().canonicalize()?;
            let tools = root.join("tools");
            let host = tools.join("lean-inspector-reg");
            fs::create_dir_all(&host)?;
            fs::write(host.join("lake-manifest.json"), r#"{"packages":[]}"#)?;
            crate::lake::prebuilt::in_view(&root, |view| {
                let alias = tools.join(".report-workspace-alias");
                symlink(view, &alias)?;
                assert!(!private(&root, &alias)?);
                assert!(!private(&root, &host)?);
                fs::write(view.join("other"), "untouched")?;
                assert!(workspace(&root, view).is_err());
                assert_eq!(fs::read(view.join("other"))?, b"untouched");
                assert_eq!(fs::read_dir(view)?.count(), 1);
                Ok(247)
            })
            .map(|code| assert_eq!(code, 247))?;
            assert_eq!(fs::read_dir(&tools)?.count(), 2);
            Ok(())
        }

        #[test]
        fn private_request_only_runs_the_selected_report_build() {
            let valid = |regen, names: &[&str]| {
                targets(regen, &names.iter().map(OsString::from).collect::<Vec<_>>())
            };
            for regen in [false, true] {
                assert!(valid(regen, &[":moduleReports"]));
                for args in [
                    &[][..],
                    &["build"],
                    &["+:report"],
                    &["+a:other"],
                    &[":moduleReports", "+A:report"],
                    &["+A:report", "--help"],
                ] {
                    assert!(!valid(regen, args));
                }
                assert_eq!(valid(regen, &["+A:report", "+B.C:report"]), !regen);
            }
        }

        #[test]
        fn sibling_protects_source_names_and_resolved_aliases_including_overrides() -> Result<()> {
            let fixture = tempfile::tempdir()?;
            let root = fixture.path().canonicalize()?;
            let host = root.join("tools/lean-inspector-reg");
            let original = host.join(".lake/config");
            fs::create_dir_all(original.join("3"))?;
            fs::create_dir_all(host.join(".lake/build"))?;
            fs::write(host.join(".lake/build/module"), "built")?;
            fs::write(original.join("3/pkg.olean"), "saved")?;
            fs::write(original.join("3/alias.olean.trace"), "trace")?;
            fs::write(host.join("lakefile2.lean"), "root")?;
            symlink("lakefile2.lean", host.join("lakefile.lean"))?;
            fs::create_dir_all(root.join("copied/checkout/sub"))?;
            symlink("dest.lean", root.join("copied/checkout/sub/alias.lean"))?;
            fs::write(
                host.join("lake-manifest.json"),
                r#"{"packagesDir":"../../copied","packages":[
                {"type":"path","dir":"../src","configFile":"pkg"},
                {"type":"git","name":"toml","configFile":"ignored.toml"}
            ]}"#,
            )?;
            fs::write(
                host.join(".lake/package-overrides.json"),
                r#"{"packages":[
                {"type":"path","copy":true,"name":"checkout","subDir":"sub","configFile":"alias.lean"}
            ]}"#,
            )?;
            let mut used = PathBuf::new();
            assert_eq!(
                run(&root, |view| {
                    used = view.to_owned();
                    assert_eq!(view.parent(), host.parent());
                    assert_eq!(fs::metadata(view)?.permissions().mode() & 0o077, 0);
                    assert_eq!(fs::read(view.join(".lake/build/module"))?, b"built");
                    for path in [
                        "lake-manifest.json",
                        "lakefile.lean",
                        ".lake/package-overrides.json",
                    ] {
                        assert_eq!(fs::read_link(view.join(path))?, host.join(path));
                    }
                    let config = view.join(".lake/config");
                    assert!(!config.is_symlink());
                    assert_eq!(fs::read_dir(&config)?.count(), 4);
                    for i in 0..4 {
                        let slot = config.join(i.to_string());
                        assert!(!slot.join("ignored.olean.lock").exists());
                        for name in ["lakefile", "lakefile2", "pkg", "alias", "dest"] {
                            let file = slot.join(format!("{name}.olean"));
                            let trace = file.with_extension("olean.trace");
                            let lock = file.with_extension("olean.lock");
                            assert!(lock.is_dir() && fs::File::create(lock).is_err());
                            if name == "alias" && i == 3 {
                                assert!(trace.is_symlink());
                                assert_eq!(fs::read(&trace)?, b"trace");
                            } else {
                                assert!(trace.is_dir() && fs::File::create(trace).is_err());
                            }
                            if name == "pkg" && i == 3 {
                                assert!(file.is_symlink());
                                assert_eq!(fs::read(file)?, b"saved");
                            } else {
                                assert!(!file.try_exists()?);
                            }
                        }
                    }
                    Ok(31)
                })?,
                31
            );
            assert!(!used.exists());
            assert_eq!(fs::read(original.join("3/pkg.olean"))?, b"saved");
            assert_eq!(fs::read(original.join("3/alias.olean.trace"))?, b"trace");
            assert_eq!(fs::read_dir(original.join("3"))?.count(), 2);
            Ok(())
        }

        #[test]
        fn failed_setup_and_spawn_remove_only_the_private_view_then_recover() -> Result<()> {
            let fixture = tempfile::tempdir()?;
            let root = fixture.path().canonicalize()?;
            let tools = root.join("tools");
            let host = tools.join("lean-inspector-reg");
            fs::create_dir_all(&host)?;
            fs::create_dir(tools.join(".report-workspace-neighbor"))?;
            let manifest = host.join("lake-manifest.json");
            for bad in [
                "{",
                r#"{"packages":{}}"#,
                r#"{"packages":[{"type":"path"}]}"#,
            ] {
                fs::write(&manifest, bad)?;
                assert!(run(&root, |_| panic!("invalid configuration ran Lake")).is_err());
                assert_eq!(fs::read_dir(&tools)?.count(), 2);
            }
            fs::write(&manifest, r#"{"packages":[]}"#)?;
            assert_eq!(
                run(&root, |_| Err("launch refused".into()))
                    .unwrap_err()
                    .to_string(),
                "launch refused"
            );
            assert_eq!(
                run(&root, |view| {
                    assert!(view.join(".lake/config/0/lakefile.olean.lock").is_dir());
                    Ok(0)
                })?,
                0
            );
            assert_eq!(fs::read_dir(&tools)?.count(), 2);
            assert!(tools.join(".report-workspace-neighbor").is_dir());
            assert!(!host.join(".lake").exists());
            let renamed = tools.join("redirect");
            fs::rename(&host, &renamed)?;
            symlink(&renamed, &host)?;
            assert!(run(&root, |_| panic!("linked host ran Lake")).is_err());
            Ok(())
        }
    }
}
