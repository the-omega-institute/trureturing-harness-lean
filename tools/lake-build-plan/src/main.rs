#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod policy;

#[cfg(not(verus_keep_ghost))]
mod planner {
    use super::policy::{self, Workspace};
    use std::ffi::{OsStr, OsString};
    use std::io::{self, Write};
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;

    // Package targets in Lake accept @name, @name/path and @name:facet.
    fn package(target: &[u8], name: &[u8]) -> bool {
        target.strip_prefix(name).is_some_and(|suffix| {
            suffix.is_empty() || suffix.starts_with(b"/") || suffix.starts_with(b":")
        })
    }

    pub fn workspace(target: &OsStr) -> Workspace {
        let name = target.as_bytes();
        let downstream = name.starts_with(b"LeanInformationAuditRegTests")
            || name.starts_with(b"LeanInformationAuditRegAnalysis")
            || name.starts_with(b"+LeanInformationAuditReg")
            || name.starts_with(b"regInspector/")
            || package(name, b"@regInspector");
        let reg = name == b"Reg"
            || name.starts_with(b"Reg.")
            || name.starts_with(b"Reg:")
            || name == b"+Reg"
            || name.starts_with(b"+Reg.")
            || name.starts_with(b"reg/")
            || package(name, b"@reg");
        let inspector = name.starts_with(b"LeanInformationAudit")
            || name.starts_with(b"+LeanInformationAudit")
            || name.starts_with(b"leanInspector/")
            || name.starts_with(b"leanInspectorInterface/")
            || package(name, b"@leanInspector")
            || package(name, b"@leanInspectorInterface");
        policy::workspace(downstream, reg, inspector)
    }

    /// Each Lake argument is NUL-terminated. An empty argument ends the invocation.
    /// Build targets and workspace paths are nonempty, so a shell can read them verbatim.
    pub fn write(root: &Path, targets: &[OsString], output: &mut dyn Write) -> io::Result<()> {
        let mut groups = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        for target in targets {
            groups[workspace(target) as usize].push(target.as_os_str());
        }
        let [root_args, mut inspector, reg, mut downstream] = groups;
        if policy::share_inspector_graph(!inspector.is_empty(), !downstream.is_empty()) {
            downstream.append(&mut inspector);
        }
        let full = targets.is_empty();
        for (directory, args, available) in [
            (None, root_args, true),
            (Some("tools/lean-inspector"), inspector, true),
            (Some("Reg"), reg, root.join("Reg/lakefile.toml").is_file()),
            (Some("tools/lean-inspector-reg"), downstream, true),
        ] {
            if !policy::select_workspace(!args.is_empty(), full, available) {
                continue;
            }
            if let Some(relative) = directory {
                output.write_all(b"-d\0")?;
                output.write_all(root.join(relative).as_os_str().as_bytes())?;
                output.write_all(&[0])?;
            }
            output.write_all(b"build\0")?;
            for target in args {
                output.write_all(target.as_bytes())?;
                output.write_all(&[0])?;
            }
            output.write_all(&[0])?;
        }
        output.flush()
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    use std::ffi::OsStr;
    use std::io;
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;
    use std::process::ExitCode;
    let mut args = std::env::args_os().skip(1);
    let root = args.next();
    let Some(root) = root
        .as_deref()
        .map(Path::new)
        .filter(|path| path.is_absolute())
    else {
        eprintln!("usage: trureturing-lake-build-plan ROOT -- [TARGET ...]");
        return ExitCode::from(2);
    };
    if args.next().as_deref() != Some(OsStr::new("--")) {
        eprintln!("usage: trureturing-lake-build-plan ROOT -- [TARGET ...]");
        return ExitCode::from(2);
    }
    let targets: Vec<_> = args.collect();
    if targets.iter().any(|target| {
        target
            .as_bytes()
            .iter()
            .all(|b| b.is_ascii_whitespace() || *b == 0x0b)
    }) {
        eprintln!("lean-cache-run: empty module target is forbidden");
        return ExitCode::from(2);
    }
    if targets.is_empty() && std::env::var_os("FULL_BUILD").as_deref() != Some(OsStr::new("1")) {
        eprintln!("full build requires explicit FULL_BUILD=1; pass nonempty module targets for a scoped build");
        return ExitCode::from(2);
    }
    match planner::write(root, &targets, &mut io::stdout().lock()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("lake-build-plan: {error}");
            ExitCode::from(2)
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod admission_tests {
    use super::{planner, policy::Workspace::*};
    use std::ffi::OsString;
    use std::path::Path;

    #[test]
    fn routes_program_and_package_targets() {
        for (name, expected) in [
            ("LeanInformationAuditRegTests", Downstream),
            ("+LeanInformationAuditReg.A", Downstream),
            ("@regInspector:exe", Downstream),
            ("regInspector/T", Downstream),
            ("LeanInformationAuditRegOther", Inspector),
            ("@leanInspectorInterface/x", Inspector),
            ("Reg.A", Reg),
            ("+Reg", Reg),
            ("@reg:foo", Reg),
            ("Reg:facet", Reg),
            ("+Reg:foo", Root),
            ("regression", Root),
            ("@regInspectorOther", Root),
        ] {
            assert_eq!(planner::workspace(name.as_ref()), expected, "{name}");
        }
        let targets = [
            "Reg.A",
            "+LeanInformationAudit.X",
            "Root.B",
            "regInspector/Y",
            "Root.B",
        ]
        .map(OsString::from);
        let mut result = Vec::new();
        planner::write(Path::new("/host"), &targets, &mut result).unwrap();
        assert_eq!(result, b"build\0Root.B\0Root.B\0\0-d\0/host/Reg\0build\0Reg.A\0\0-d\0/host/tools/lean-inspector-reg\0build\0regInspector/Y\0+LeanInformationAudit.X\0\0");
    }
}
