//! The sparse planner compares the complete table before selecting report
//! roots. Scope and utility files produced later by discovery do not apply.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (local && plan && same_root && same_exe),
))]
pub(crate) fn request(local: bool, plan: bool, same_root: bool, same_exe: bool) -> bool {
    local && plan && same_root && same_exe
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn run(
    root: &std::path::Path,
    profile: crate::cache_profile::Profile,
    producer: Option<&std::ffi::OsStr>,
) -> crate::workspace::native::Result<()> {
    use crate::{
        inspector_prepare::{
            producer_path,
            runtime::{check_producer, publish},
        },
        workspace::native::Result,
    };
    use std::{env, path::Path};

    fn phase<T>(name: &str, work: impl FnOnce() -> Result<T>) -> Result<T> {
        let log = env::var_os("STRATALINT_INSPECTOR_PHASES");
        crate::regenerate::phase(name, log.as_deref(), None);
        let result = if crate::interrupt::signal_exit().is_some() {
            Err("interrupted Inspector preparation".into())
        } else {
            work()
        };
        crate::regenerate::phase(name, log.as_deref(), Some(result.is_ok()));
        result
    }

    phase("native-prepare", || {
        phase("native-inputs", || {
            let inputs = phase("native-input-selection", || {
                Ok(crate::ordinary::selection(root, profile)?)
            })?;
            let file = producer
                .map(Path::new)
                .filter(|p| producer_path(p.is_absolute(), p.is_file()))
                .ok_or("candidate Lean producer must be an existing absolute path")?;
            let snapshot = phase("native-utility-input", || {
                check_producer(file)?;
                crate::utility_inputs::runtime::read(crate::utility_snapshot::runtime::capture(
                    false,
                )?)
            })?;
            phase("native-input-files", || {
                publish(inputs.modules, inputs.config, &snapshot, || {
                    crate::interrupt::signal_exit().is_some()
                })
            })
        })
    })
}

#[cfg(test)]
#[test]
fn only_the_selected_local_reader_can_write_inputs() {
    for bits in 0..16 {
        assert_eq!(
            request(bits & 1 != 0, bits & 2 != 0, bits & 4 != 0, bits & 8 != 0),
            bits == 15
        );
    }
}
