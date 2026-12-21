//! Native directory staging and its LEAN_CACHE receipt.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use std::fs;
#[cfg(not(verus_keep_ghost))]
use std::io;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use std::time::Duration;

#[cfg(not(verus_keep_ghost))]
#[derive(Default, Debug, Clone)]
pub(super) struct Trace {
    pub(super) errnos: Vec<i32>,
    pub(super) attempts: u32,
    pub(super) cleanup: Option<String>,
}

// These are Darwin numbers, including when replaying a receipt on another OS.
#[cfg_attr(verus_keep_ghost, verus_spec(retry => ensures
    !retry <==> (errno == 1 || errno == 2 || errno == 11 || errno == 13 ||
        errno == 17 || errno == 18 || errno == 20 || errno == 22 || errno == 28 ||
        errno == 30 || errno == 45 || errno == 62 || errno == 63 || errno == 107),
))]
fn retryable(errno: i32) -> bool {
    !matches!(
        errno,
        1 | 2 | 11 | 13 | 17 | 18 | 20 | 22 | 28 | 30 | 45 | 62 | 63 | 107
    )
}

// Err means the call was never made. A completed call returns its optional errno.
#[cfg(not(verus_keep_ghost))]
fn clone_once(source: &Path, target: &Path) -> Result<Option<i32>, String> {
    for (name, path) in [("source", source), ("target", target)] {
        if path.to_str().is_some_and(|s| s.trim().is_empty()) {
            return Err(format!(
                "The value cannot be an empty string or composed entirely of whitespace. (Parameter '{name}')"
            ));
        }
    }
    #[cfg(not(target_os = "macos"))]
    {
        Err("clonefile(2) requires macOS".into())
    }
    #[cfg(target_os = "macos")]
    {
        use std::ffi::CString;
        use std::os::unix::ffi::OsStrExt;

        let encode = |p: &Path| CString::new(p.as_os_str().as_bytes()).map_err(|e| e.to_string());
        let source = encode(source)?;
        let target = encode(target)?;
        // SAFETY: both NUL-terminated buffers outlive the call. Read the calling
        // thread's errno before another libc call can overwrite it.
        unsafe {
            let errno = libc::__error();
            *errno = 0;
            if libc::clonefile(source.as_ptr(), target.as_ptr(), 0) == 0 {
                Ok(None)
            } else {
                Ok(Some(*errno))
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn message(errno: i32) -> String {
    let error = io::Error::from_raw_os_error(errno).to_string();
    let description = error
        .strip_suffix(&format!(" (os error {errno})"))
        .unwrap_or(&error);
    format!("clonefile(2) failed: errno={errno} ({description})")
}

#[cfg(not(verus_keep_ghost))]
fn append(first: &mut Option<String>, second: String) {
    match first {
        Some(text) if !text.trim().is_empty() => {
            if !second.trim().is_empty() {
                text.push_str("; ");
                text.push_str(&second);
            }
        }
        _ => *first = Some(second),
    }
}

#[cfg(not(verus_keep_ghost))]
impl Trace {
    /// Each stage produces one receipt. The caller owns the final cleanup.
    pub(super) fn stage(&mut self, source: &Path, target: &Path) -> Result<(), String> {
        self.stage_with(
            target,
            || clone_once(source, target),
            remove,
            std::thread::sleep,
        )
    }

    fn stage_with(
        &mut self,
        target: &Path,
        mut call: impl FnMut() -> Result<Option<i32>, String>,
        mut remove_partial: impl FnMut(&Path) -> super::Result<()>,
        mut wait: impl FnMut(Duration),
    ) -> Result<(), String> {
        *self = Self::default();
        let mut backoffs = [250, 500, 1000, 2000].into_iter();
        loop {
            let result = call()?;
            self.attempts += 1;
            let Some(errno) = result else {
                return Ok(());
            };
            self.errnos.push(errno);
            let Some(delay) = backoffs.next().filter(|_| retryable(errno)) else {
                return Err(message(errno));
            };
            if let Err(error) = remove_partial(target) {
                let detail = error.to_string();
                let failure = format!("{}; retry cleanup failed ({detail})", message(errno));
                self.cleanup = Some(detail);
                return Err(failure);
            }
            wait(Duration::from_millis(delay));
        }
    }

    pub(super) fn cleanup(&mut self, path: &Path, label: &str, warning: &mut Option<String>) {
        if let Err(error) = remove(path) {
            self.cleanup_failed(error.to_string(), label, warning);
        }
    }

    fn cleanup_failed(&mut self, detail: String, label: &str, warning: &mut Option<String>) {
        append(warning, format!("{label} failed ({detail})"));
        append(&mut self.cleanup, detail);
    }

    pub(super) fn combine(&mut self, other: Self) {
        self.attempts += other.attempts;
        self.errnos.extend(other.errnos);
        if self.cleanup.as_deref().is_none_or(str::is_empty) {
            self.cleanup = other.cleanup;
        } else {
            append(&mut self.cleanup, other.cleanup.unwrap_or_default());
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn remove(path: &Path) -> super::Result<()> {
    // Directory.Exists / File.Exists suppress lookup failures. A final
    // symlink is itself the partial entry, even if it points at a directory.
    if let Ok(meta) = fs::symlink_metadata(path) {
        if meta.is_dir() {
            fs::remove_dir_all(path)?;
        } else if let Err(error) = fs::remove_file(path) {
            if error.kind() != io::ErrorKind::NotFound {
                return Err(error.into());
            }
        }
    }
    Ok(())
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use std::os::unix::fs::symlink;
    use tempfile::tempdir;

    #[cfg(target_os = "macos")]
    #[test]
    fn native_clone_is_one_call_and_leaves_existing_target_intact() {
        let tmp = tempdir().unwrap();
        let source = tmp.path().join("source tree");
        let target = tmp.path().join("staged");
        fs::create_dir_all(source.join("lib")).unwrap();
        fs::write(source.join("lib/A.olean"), "original").unwrap();

        let mut first = Trace::default();
        first.stage(&source, &target).unwrap();
        assert_eq!(first.attempts, 1);
        assert!(first.errnos.is_empty());
        assert_eq!(fs::read(target.join("lib/A.olean")).unwrap(), b"original");
        fs::write(target.join("lib/A.olean"), "changed").unwrap();
        assert_eq!(fs::read(source.join("lib/A.olean")).unwrap(), b"original");

        let mut second = Trace::default();
        assert_eq!(
            second.stage(&source, &target).unwrap_err(),
            "clonefile(2) failed: errno=17 (File exists)"
        );
        assert_eq!(second.attempts, 1);
        assert_eq!(second.errnos, [17]);
        assert_eq!(fs::read(target.join("lib/A.olean")).unwrap(), b"changed");
        let missing = tmp.path().join("missing");
        assert_eq!(
            second
                .stage(&missing, &tmp.path().join("other"))
                .unwrap_err(),
            "clonefile(2) failed: errno=2 (No such file or directory)"
        );
        assert_eq!(second.errnos, [2]);
        assert_eq!(second.attempts, 1);
    }

    #[cfg(not(target_os = "macos"))]
    #[test]
    fn unsupported_host_has_no_native_calls_or_fallback_copy() {
        let tmp = tempdir().unwrap();
        let staged = tmp.path().join("staged");
        let mut trace = Trace::default();
        assert_eq!(
            trace.stage(tmp.path(), &staged).unwrap_err(),
            "clonefile(2) requires macOS"
        );
        assert_eq!(trace.attempts, 0);
        assert!(trace.errnos.is_empty());
        assert!(!staged.exists());
    }

    #[test]
    fn permanent_darwin_errors_never_clean_or_wait() {
        let mut trace = Trace::default();
        for errno in [1, 2, 11, 13, 17, 18, 20, 22, 28, 30, 45, 62, 63, 107] {
            let result = trace.stage_with(
                Path::new("unused"),
                || Ok(Some(errno)),
                |_| panic!("unexpected cleanup"),
                |_| panic!("unexpected wait"),
            );
            assert_eq!(result.unwrap_err(), message(errno));
            assert_eq!(trace.attempts, 1);
            assert_eq!(trace.errnos, [errno]);
            assert!(trace.cleanup.is_none());
        }
    }

    #[test]
    fn five_native_failures_leave_the_last_partial_for_the_caller() {
        let tmp = tempdir().unwrap();
        let staged = tmp.path().join("staged");
        let mut errors = [5, 4, 16, 35, 999].into_iter();
        let mut delays = Vec::new();
        let mut trace = Trace::default();
        let result = trace.stage_with(
            &staged,
            || {
                fs::create_dir(&staged).unwrap();
                Ok(Some(errors.next().unwrap()))
            },
            remove,
            |delay| {
                assert!(!staged.exists());
                delays.push(delay.as_millis());
            },
        );
        assert_eq!(result.unwrap_err(), message(999));
        assert_eq!(trace.attempts, 5);
        assert_eq!(trace.errnos, [5, 4, 16, 35, 999]);
        assert_eq!(delays, [250, 500, 1000, 2000]);
        assert!(staged.is_dir());
        let mut warning = Some("clone failed".to_string());
        trace.cleanup(&staged, "staging cleanup", &mut warning);
        assert!(!staged.exists());
        assert_eq!(warning.as_deref(), Some("clone failed"));
        assert!(trace.cleanup.is_none());
    }

    #[test]
    fn successful_call_counts_but_a_boundary_exception_does_not() {
        for last in [Ok(None), Err("could not invoke clonefile".to_owned())] {
            let mut calls = [Ok(Some(5)), Ok(Some(5)), last.clone()].into_iter();
            let mut trace = Trace::default();
            let mut cleaned = 0;
            let result = trace.stage_with(
                Path::new("unused"),
                || calls.next().unwrap(),
                |_| {
                    cleaned += 1;
                    Ok(())
                },
                |_| {},
            );
            assert_eq!(cleaned, 2);
            assert_eq!(trace.attempts, if last.is_ok() { 3 } else { 2 });
            assert_eq!(trace.errnos, [5, 5]);
            assert_eq!(result, last.map(|_| ()));
        }
    }

    #[test]
    fn retry_cleanup_stops_immediately_and_final_warnings_keep_their_labels() {
        let mut trace = Trace::default();
        let result = trace.stage_with(
            Path::new("unused"),
            || Ok(Some(5)),
            |_| Err("partial".into()),
            |_| panic!("wait after cleanup failure"),
        );
        assert_eq!(
            result.unwrap_err(),
            format!("{}; retry cleanup failed (partial)", message(5))
        );
        assert_eq!(trace.attempts, 1);
        assert_eq!(trace.errnos, [5]);
        assert_eq!(trace.cleanup.as_deref(), Some("partial"));
        let mut warning = Some("prior".to_owned());
        trace.cleanup_failed("first".into(), "staging cleanup", &mut warning);
        trace.cleanup_failed("second".into(), "published cache cleanup", &mut warning);
        assert_eq!(trace.cleanup.as_deref(), Some("partial; first; second"));
        assert_eq!(
            warning.as_deref(),
            Some("prior; staging cleanup failed (first); published cache cleanup failed (second)")
        );
    }

    #[test]
    fn combine_appends_receipts_in_call_order_and_preserves_absent_errors() {
        let mut trace = Trace::default();
        trace.combine(Trace::default());
        assert_eq!(trace.cleanup, None);
        let first = Trace {
            attempts: 3,
            errnos: vec![4, 5],
            cleanup: Some("first".into()),
        };
        trace.combine(first.clone());
        trace.combine(Trace {
            attempts: 1,
            errnos: vec![16],
            cleanup: Some("second".into()),
        });
        trace.combine(Trace::default());
        assert_eq!(trace.attempts, 4);
        assert_eq!(trace.errnos, [4, 5, 16]);
        assert_eq!(trace.cleanup.as_deref(), Some("first; second"));
        assert_eq!(first.cleanup.as_deref(), Some("first"));
    }

    #[test]
    fn remove_handles_files_directories_missing_entries_and_links_without_following() {
        let tmp = tempdir().unwrap();
        let root = tmp.path();
        let kept = root.join("kept");
        fs::create_dir(&kept).unwrap();
        fs::write(kept.join("file"), "data").unwrap();
        let link = root.join("linked");
        symlink(&kept, &link).unwrap();
        remove(&link).unwrap();
        assert!(!link.is_symlink());
        symlink(root.join("absent"), &link).unwrap();
        remove(&link).unwrap();
        assert!(!link.is_symlink());
        let staged = root.join("staged");
        fs::create_dir(&staged).unwrap();
        symlink(&kept, staged.join("sub")).unwrap();
        remove(&staged).unwrap();
        remove(&staged).unwrap();
        assert_eq!(fs::read(kept.join("file")).unwrap(), b"data");
        remove(&kept.join("file")).unwrap();
        assert!(kept.is_dir());
        assert!(!kept.join("file").exists());
    }
}
