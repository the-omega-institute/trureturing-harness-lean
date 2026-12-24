//! The private directory is owned from creation until cleanup, including
//! destination validation and native product checks. Publication is separate.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod cleanup;

enum Install {
    Skip,
    Replace,
    Continue,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Skip) == (!commit || (complete && !unpacked)),
    (result is Replace) == (commit && complete && unpacked),
    (result is Continue) == (commit && !complete),
))]
fn installation(commit: bool, complete: bool, unpacked: bool) -> Install {
    if !commit {
        Install::Skip
    } else if !complete {
        Install::Continue
    } else if unpacked {
        Install::Replace
    } else {
        Install::Skip
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!link && (present ==> directory)),
))]
fn private_target(link: bool, present: bool, directory: bool) -> bool {
    !link && (!present || directory)
}

#[cfg(test)]
pub(super) use runtime::Private;

#[cfg(test)]
mod runtime {
    use super::cleanup::create;
    use super::{Install, installation, private_target};
    use crate::actions_identity::runtime::{file_error, project_paths};
    use crate::actions_stage::continuation::runtime::{Change, install_continuation};
    use crate::actions_stage::guard::Resolve;
    use crate::actions_stage::native::check_native_products;
    use crate::actions_stage::runtime::{Stage, observe_batch};
    use crate::legacy_seed::runtime::Fields;
    use serde_json::{Value, json};
    use std::collections::BTreeSet;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::time::Instant;

    use super::super::{CONTEXT, Result};

    // Python rounds the floating-point number of elapsed seconds, not a
    // separately truncated count of milliseconds. End each clock before cleanup.
    fn seconds(elapsed: f64) -> f64 {
        format!("{elapsed:.3}")
            .parse()
            .expect("finite elapsed time")
    }

    pub(crate) struct Private<'a> {
        workspace: &'a Path,
        preparation: Option<&'a Path>,
        complete: bool,
        semantics: Resolve,
        registrations: Vec<String>,
        target: PathBuf,
        unpacked: PathBuf,
        backup: PathBuf,
        paths: BTreeSet<PathBuf>,
        extracted: f64,
    }

    impl<'a> Private<'a> {
        pub(crate) fn begin(
            workspace: &'a Path,
            preparation: Option<&'a Path>,
            complete: bool,
            semantics: Resolve,
        ) -> Result<(Self, impl FnOnce() -> Result<()> + use<>)> {
            let registrations = project_paths(workspace)?;
            let lake = match preparation {
                Some(dir) => dir.join("native/.lake"),
                None => workspace.join(".lake"),
            };
            if semantics.is_link(&lake)? {
                return Err("ValueError: Actions shards require a private build".into());
            }
            Change::Mkdir(&lake)
                .apply_with(semantics)
                .map_err(|e| e.0.join(CONTEXT))?;
            let (private, cleanup) = create(&lake, semantics)?;
            let stage = Self {
                workspace,
                preparation,
                complete,
                semantics,
                registrations,
                target: lake.join("build"),
                unpacked: private.join("unpacked"),
                backup: private.join("base"),
                paths: BTreeSet::new(),
                extracted: 0.0,
            };
            Ok((stage, cleanup))
        }

        pub(crate) fn observe(
            &mut self,
            selected: &Fields<String>,
            required: &Value,
            quoted: bool,
        ) -> Result<Fields<Option<String>>> {
            let target = &self.target;
            let link = self.semantics.is_link(target)?;
            let present = !link && self.semantics.probe(target, true)?.is_some();
            if !private_target(link, present, present && self.semantics.is_dir(target)?) {
                return Err("ValueError: Actions shards require a private build directory".into());
            }
            if self.complete
                && self.semantics.is_dir(target)?
                && fs::read_dir(target)
                    .and_then(|mut files| files.next().transpose())
                    .map_err(|e| file_error(target.as_os_str(), e))?
                    .is_some()
            {
                return Err("ValueError: Actions shards require an empty build destination".into());
            }
            let stage = Stage {
                workspace: self.workspace,
                preparation: self.preparation,
                unpacked: &self.unpacked,
                registrations: &self.registrations,
                required,
                quoted,
                continuation: !self.complete,
                semantics: self.semantics,
            };
            let start = Instant::now();
            let observed = observe_batch(&stage, selected)?;
            self.extracted = start.elapsed().as_secs_f64();
            self.paths = observed.paths;
            Ok(observed.verified)
        }

        pub(crate) fn finish(
            self,
            commit: bool,
            check: impl FnOnce(&Path) -> Result<()>,
        ) -> Result<Value> {
            let start = Instant::now();
            if commit && self.semantics.is_dir(&self.unpacked)? {
                check(&self.unpacked)?;
                check_native_products(&self.unpacked, self.semantics)?;
            }
            let result = match installation(
                commit,
                self.complete,
                commit && self.complete && self.semantics.is_dir(&self.unpacked)?,
            ) {
                Install::Skip => Ok(()),
                Install::Replace => Change::Rename(&self.unpacked, &self.target).apply(),
                Install::Continue => install_continuation(
                    &self.target,
                    &self.unpacked,
                    &self.paths,
                    &self.backup,
                    self.semantics,
                    &mut |op| op.apply_with(self.semantics),
                ),
            };
            result.map_err(|e| e.0.join(CONTEXT))?;
            let elapsed = start.elapsed().as_secs_f64();
            Ok(
                json!({"extract_seconds":seconds(self.extracted),"install_seconds":seconds(elapsed)}),
            )
        }
    }

    #[test]
    fn cleanup_respects_the_preparation_ancestor_link() -> Result<()> {
        use std::os::unix::fs::symlink;
        let root = std::env::temp_dir()
            .canonicalize()?
            .join(uuid::Uuid::new_v4().to_string());
        let actual = root.join("actual");
        let lake = root.join("native/.lake");
        fs::create_dir_all(actual.join(".lake"))?;
        symlink("actual", root.join("native"))?;
        let (private, cleanup) = create(&lake, Resolve::Python312)?;
        let result = cleanup();
        let removed = !private.try_exists()?;
        let link = root.join("native").is_symlink();
        fs::remove_dir_all(root)?;
        result?;
        assert!(removed && link);
        Ok(())
    }

    #[test]
    fn receipt_rounding_uses_the_elapsed_float_before_cleanup() {
        assert_eq!(seconds(0.0), 0.0);
        assert_eq!(seconds(0.0625), 0.062);
        assert_eq!(seconds(0.1875), 0.188);
        assert_eq!(seconds(0.9999), 1.0);
    }
}
