//! Validate the private Actions build before continuation or whole-tree publication.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(read => ensures
    read == (!sidecar && (named || in_bin)),
))]
fn selected(sidecar: bool, named: bool, in_bin: bool) -> bool {
    !sidecar && (named || in_bin)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (nd && !(python312 && added_in_16)),
))]
fn version_digit(nd: bool, added_in_16: bool, python312: bool) -> bool {
    nd && (!python312 || !added_in_16)
}

enum Format {
    Opaque,
    Elf,
    Mach,
    Universal,
}

// A recognized but unsupported CPU is foreign. An unrecognized header is allowed.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    (kind is Opaque) ==> ok,
    (kind is Elf) ==> (ok == (!darwin && ((arm && cpu == 183) || (x64 && cpu == 62)))),
    (kind is Mach) ==> (ok == (darwin && ((arm && cpu == 0x0100000c) || (x64 && cpu == 0x01000007)))),
    (kind is Universal) ==> (ok == darwin),
))]
fn compatible(kind: Format, cpu: u32, darwin: bool, arm: bool, x64: bool) -> bool {
    match kind {
        Format::Opaque => true,
        Format::Elf => !darwin && ((arm && cpu == 183) || (x64 && cpu == 62)),
        Format::Mach => darwin && ((arm && cpu == 0x0100000c) || (x64 && cpu == 0x01000007)),
        Format::Universal => darwin,
    }
}

#[cfg(test)]
pub(crate) use runtime::check_native_products;

#[cfg(test)]
mod runtime {
    use super::{Format, compatible, selected, version_digit};
    use crate::actions_identity::runtime::{file_error, stream_error};
    use crate::actions_stage::guard::Resolve;
    use crate::actions_stage::runtime::display_name;
    use std::env::consts::{ARCH, OS};
    use std::ffi::OsStr;
    use std::fs::{self, File};
    use std::io::{self, Read};
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;
    use unicode_general_category::{GeneralCategory::DecimalNumber, get_general_category};

    // Python 3.12 uses Unicode 15.0. Python 3.14 and the locked category
    // table include these additional decimal digits from Unicode 16.0.
    fn decimal(c: char, semantics: Resolve) -> bool {
        let added = matches!(
            c as u32,
            0x10d40..=0x10d49
                | 0x116d0..=0x116e3
                | 0x11bf0..=0x11bf9
                | 0x16130..=0x16139
                | 0x16d70..=0x16d79
                | 0x1ccf0..=0x1ccf9
                | 0x1e5f1..=0x1e5fa
        );
        version_digit(
            get_general_category(c) == DecimalNumber,
            added,
            matches!(semantics, Resolve::Python312),
        )
    }

    fn needs_check(name: &str, in_bin: bool, semantics: Resolve) -> bool {
        let sidecar = [".hash", ".trace", ".rsp"]
            .iter()
            .any(|s| name.ends_with(s));
        // The regex end anchor also matches before one final newline.
        let name = name.strip_suffix('\n').unwrap_or(name);
        let mut base = name;
        while let Some((stem, version)) = base.rsplit_once('.') {
            if version.is_empty() || !version.chars().all(|c| decimal(c, semantics)) {
                break;
            }
            base = stem;
        }
        let named = base.ends_with(".so")
            || [
                ".o",
                ".o.export",
                ".o.noexport",
                ".obj",
                ".bc",
                ".a",
                ".lib",
                ".dylib",
                ".dll",
                ".exe",
            ]
            .iter()
            .any(|s| name.ends_with(s));
        selected(sidecar, named, in_bin)
    }

    fn matches_host(header: &[u8], system: &str, machine: &str) -> bool {
        let (kind, cpu) = match header.get(..4) {
            Some(b"\x7fELF") if header.len() >= 20 && matches!(header[5], 1 | 2) => {
                let pair = [header[18], header[19]];
                let cpu = if header[5] == 1 {
                    u16::from_le_bytes(pair)
                } else {
                    u16::from_be_bytes(pair)
                };
                (Format::Elf, u32::from(cpu))
            }
            Some(
                b"\xce\xfa\xed\xfe" | b"\xcf\xfa\xed\xfe" | b"\xfe\xed\xfa\xce"
                | b"\xfe\xed\xfa\xcf",
            ) => {
                // Even a short CPU field is a recognized Mach-O header.
                let field = &header[4..header.len().min(8)];
                let mut bytes = [0; 4];
                let cpu = if header[0] == 0xfe {
                    bytes[4 - field.len()..].copy_from_slice(field);
                    u32::from_be_bytes(bytes)
                } else {
                    bytes[..field.len()].copy_from_slice(field);
                    u32::from_le_bytes(bytes)
                };
                (Format::Mach, cpu)
            }
            Some(
                b"\xca\xfe\xba\xbe" | b"\xbe\xba\xfe\xca" | b"\xca\xfe\xba\xbf"
                | b"\xbf\xba\xfe\xca",
            ) => (Format::Universal, 0),
            _ => (Format::Opaque, 0),
        };
        compatible(
            kind,
            cpu,
            system == "darwin",
            machine == "arm64",
            machine == "x64",
        )
    }

    pub(crate) fn check_native_products(build: &Path, semantics: Resolve) -> Result<(), String> {
        walk(
            build,
            semantics,
            |p| fs::read_dir(p),
            |p, follow| {
                if follow {
                    fs::metadata(p)
                } else {
                    fs::symlink_metadata(p)
                }
            },
            |p| File::open(p),
        )
    }

    fn walk(
        build: &Path,
        semantics: Resolve,
        mut entries: impl FnMut(&Path) -> io::Result<fs::ReadDir>,
        mut metadata: impl FnMut(&Path, bool) -> io::Result<fs::Metadata>,
        mut open: impl FnMut(&Path) -> io::Result<File>,
    ) -> Result<(), String> {
        let system = match OS {
            "macos" => "darwin",
            "linux" => "linux",
            _ => return Ok(()),
        };
        let machine = match ARCH {
            "aarch64" => "arm64",
            "x86_64" | "amd64" => "x64",
            other => other,
        };
        let mut pending = vec![build.to_owned()];
        while let Some(dir) = pending.pop() {
            // Path.walk groups files before children, retaining scandir
            // order in both groups. Directory symlinks belong to files.
            let error = |e| file_error(dir.as_os_str(), e);
            let mut files = Vec::new();
            let start = pending.len();
            for entry in entries(&dir).map_err(error)? {
                let entry = entry.map_err(error)?;
                if entry.file_type().is_ok_and(|t| t.is_dir()) {
                    pending.push(entry.path());
                } else {
                    files.push(entry.file_name());
                }
            }
            pending[start..].reverse();
            let in_bin = dir.file_name() == Some(OsStr::new("bin"));
            for name in files {
                if !needs_check(&name.to_string_lossy(), in_bin, semantics) {
                    continue;
                }
                let path = dir.join(name);
                let relative =
                    || display_name(path.strip_prefix(build).unwrap().as_os_str().as_bytes());
                // Path.is_symlink precedes Path.is_file. Python 3.14
                // suppresses all OSError values only in these predicates.
                let mut probe = |follow| semantics.predicate(&path, metadata(&path, follow));
                if probe(false)?.is_some_and(|m| m.is_symlink())
                    || !probe(true)?.is_some_and(|m| m.is_file())
                {
                    return Err(format!(
                        "ValueError: invalid native Lake product: {}",
                        relative()
                    ));
                }
                let mut header = Vec::new();
                open(&path)
                    .map_err(|e| file_error(path.as_os_str(), e))?
                    .take(32)
                    .read_to_end(&mut header)
                    .map_err(stream_error)?;
                if !matches_host(&header, system, machine) {
                    return Err(format!(
                        "ValueError: foreign native Lake product for {system}-{machine}: {}",
                        relative()
                    ));
                }
            }
        }
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::actions_stage::guard::Resolve::{Python312, Python314};
        use crate::actions_stage::native::check_native_products;
        use std::io::Seek;
        use std::os::unix::fs::symlink;
        use std::path::PathBuf;

        struct Tree(PathBuf);

        impl Tree {
            fn new() -> Self {
                let root = std::env::temp_dir().join(format!("native-{}", uuid::Uuid::new_v4()));
                fs::create_dir(&root).unwrap();
                Self(root)
            }
        }

        impl Drop for Tree {
            fn drop(&mut self) {
                fs::remove_dir_all(&self.0).unwrap();
            }
        }

        // A Mach-O magic without a CPU field is foreign on all three runners.
        const FOREIGN: &[u8] = b"\xcf\xfa\xed\xfe";

        fn foreign(path: &str) -> String {
            let host = match (OS, ARCH) {
                ("macos", "aarch64") => "darwin-arm64",
                ("macos", "x86_64") => "darwin-x64",
                ("linux", "aarch64") => "linux-arm64",
                ("linux", "x86_64") => "linux-x64",
                _ => panic!("unexpected compiler host"),
            };
            format!("ValueError: foreign native Lake product for {host}: {path}")
        }

        #[test]
        fn names_match_the_issued_regex_and_literal_sidecars() {
            for version in [Python312, Python314] {
                for name in [
                    ".o",
                    "t.o.export",
                    "t.o.noexport",
                    "t.obj",
                    "t.bc",
                    "t.a",
                    "t.lib",
                    ".so",
                    ".so.0",
                    "t.so.001.2.030",
                    "t.so.١.۲",
                    "t.so.３",
                    "t.so.4٢.0",
                    "t.so.𝟎",
                    "t.so.4.5\n",
                    "t.dylib",
                    "t.dll",
                    "t.exe\n",
                    "t.hash.so",
                ] {
                    assert!(needs_check(name, false, version), "{name:?}");
                }
                for name in [
                    "t.so.²", "t.so.½", "t.so.Ⅳ", "t.so..2", "t.so.2.", "t.so.-1", "t.SO.1",
                    "t.o.1", "t.so\n\n", "t.so\r\n", "t.hash\n", ".hidden", "t.HASH",
                ] {
                    assert!(!needs_check(name, false, version), "{name:?}");
                    assert!(needs_check(name, true, version), "{name:?}");
                }
                for name in ["t.so.hash", "test.trace", ".rsp"] {
                    assert!(!needs_check(name, true, version));
                }
            }
        }

        #[test]
        fn unicode_versions_select_different_files_in_the_same_build() {
            let f = Tree::new();
            fs::create_dir(f.0.join("lib")).unwrap();
            for name in ["lib/t.so.\u{10d40}", "lib/t.so.\u{1ccf0}"] {
                let path = f.0.join(name);
                fs::write(&path, FOREIGN).unwrap();
                check_native_products(&f.0, Python312).unwrap();
                assert_eq!(check_native_products(&f.0, Python314), Err(foreign(name)));
                assert_eq!(fs::read(&path).unwrap(), FOREIGN);
                fs::write(&path, b"opaque").unwrap();
                check_native_products(&f.0, Python314).unwrap();
            }
        }

        #[test]
        fn recognized_headers_bind_os_endian_and_cpu() {
            for (mach, machine) in [
                (b"\xce\xfa\xed\xfe\x0c\0\0\x01", "arm64"),
                (b"\xcf\xfa\xed\xfe\x07\0\0\x01", "x64"),
                (b"\xfe\xed\xfa\xce\x01\0\0\x07", "x64"),
                (b"\xfe\xed\xfa\xcf\x01\0\0\x0c", "arm64"),
            ] {
                for cpu in ["arm64", "x64"] {
                    assert_eq!(matches_host(mach, "darwin", cpu), cpu == machine);
                    assert!(!matches_host(mach, "linux", cpu));
                    assert!(matches_host(&mach[..3], "linux", cpu));
                    for n in 4..8 {
                        assert!(!matches_host(&mach[..n], "darwin", cpu));
                    }
                }
            }
            for magic in [
                b"\xca\xfe\xba\xbe",
                b"\xbe\xba\xfe\xca",
                b"\xca\xfe\xba\xbf",
                b"\xbf\xba\xfe\xca",
            ] {
                assert!(matches_host(magic, "darwin", "arm64"));
                assert!(!matches_host(magic, "linux", "arm64"));
            }
            let mut elf = [0; 20];
            elf[..4].copy_from_slice(b"\x7fELF");
            for order in [0, 1, 2, 3] {
                elf[5] = order;
                for (cpu, arch) in [(183u16, "arm64"), (62, "x64"), (0xffff, "other")] {
                    let pair = if order == 1 {
                        cpu.to_le_bytes()
                    } else {
                        cpu.to_be_bytes()
                    };
                    elf[18..].copy_from_slice(&pair);
                    let opaque = order == 0 || order == 3;
                    assert!(matches_host(&elf[..19], "darwin", "arm64"));
                    assert_eq!(matches_host(&elf, "darwin", "arm64"), opaque);
                    for machine in ["arm64", "x64"] {
                        assert_eq!(
                            matches_host(&elf, "linux", machine),
                            opaque || arch == machine
                        );
                    }
                }
            }
        }

        #[test]
        fn files_precede_children_in_each_directory_in_enumeration_order() {
            let f = Tree::new();
            for dir in ["zz", "aa"] {
                let sub = f.0.join(dir);
                fs::create_dir_all(sub.join("nested")).unwrap();
                for name in ["nested/deep.o", "z.o", "a.o"] {
                    fs::write(sub.join(name), FOREIGN).unwrap();
                }
            }
            fs::write(f.0.join("root.so"), FOREIGN).unwrap();
            let mut order = vec![f.0.join("root.so")];
            for entry in fs::read_dir(&f.0).unwrap() {
                let dir = entry.unwrap().path();
                if dir.is_dir() {
                    order.extend(
                        fs::read_dir(&dir)
                            .unwrap()
                            .map(|e| e.unwrap().path())
                            .filter(|p| p.is_file()),
                    );
                    order.push(dir.join("nested/deep.o"));
                }
            }
            for path in order {
                let name = path.strip_prefix(&f.0).unwrap().to_str().unwrap();
                assert_eq!(check_native_products(&f.0, Python312), Err(foreign(name)));
                fs::write(path, b"").unwrap();
            }
            check_native_products(&f.0, Python312).unwrap();
        }

        #[test]
        fn invalid_entries_do_not_follow_links_or_open_a_fifo() {
            let f = Tree::new();
            let bin = f.0.join("lib/bin");
            fs::create_dir_all(bin.join("sub")).unwrap();
            fs::write(bin.join("sub/tool"), FOREIGN).unwrap();
            fs::write(bin.join("ok"), b"text").unwrap();
            for name in ["ok.hash", "ok.trace", "ok.rsp"] {
                symlink("missing", bin.join(name)).unwrap();
            }
            let target = bin.join("tool");
            let invalid = "ValueError: invalid native Lake product: lib/bin/tool";
            for link in ["ok", "missing", "sub"] {
                symlink(link, &target).unwrap();
                assert_eq!(check_native_products(&f.0, Python312).unwrap_err(), invalid);
                fs::remove_file(&target).unwrap();
            }
            let fifo = std::ffi::CString::new(target.as_os_str().as_bytes()).unwrap();
            // SAFETY: the NUL-terminated path remains live throughout mkfifo.
            assert_eq!(unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) }, 0);
            let result = walk(
                &f.0,
                Python314,
                |p| fs::read_dir(p),
                |p, follow| {
                    if follow {
                        fs::metadata(p)
                    } else {
                        fs::symlink_metadata(p)
                    }
                },
                |p| {
                    assert_ne!(p, target, "must reject the FIFO before open");
                    File::open(p)
                },
            );
            assert_eq!(result.unwrap_err(), invalid);
            fs::remove_file(&target).unwrap();
            check_native_products(&f.0, Python314).unwrap();
            assert!(bin.join("ok.hash").is_symlink());
        }

        #[test]
        fn predicate_and_open_failures_have_distinct_diagnostics_and_recover() {
            let f = Tree::new();
            let dir = f.0.join("lib");
            let path = dir.join("inspect.o");
            let denied = || io::Error::from_raw_os_error(libc::EPERM);
            let missing = check_native_products(&dir, Python314).unwrap_err();
            assert_eq!(
                missing,
                file_error(dir.as_os_str(), io::Error::from_raw_os_error(libc::ENOENT))
            );
            fs::create_dir(&dir).unwrap();
            fs::write(&path, [b'X'; 64]).unwrap();
            let permission = file_error(path.as_os_str(), denied());
            for version in [Python312, Python314] {
                let mut calls = Vec::new();
                let scan = |p: &Path| fs::read_dir(p);
                let err = walk(
                    &f.0,
                    version,
                    scan,
                    |p, follow| {
                        assert_eq!(p, path);
                        calls.push(follow);
                        Err(denied())
                    },
                    |_| unreachable!(),
                )
                .unwrap_err();
                match version {
                    Python312 => {
                        assert_eq!(err, permission);
                        assert_eq!(calls, [false]);
                    }
                    Python314 => {
                        assert_eq!(
                            err,
                            "ValueError: invalid native Lake product: lib/inspect.o"
                        );
                        assert_eq!(calls, [false, true]);
                    }
                }
                let stat = |p: &Path, _| fs::metadata(p);
                let blocked = |p: &Path| if p == dir { Err(denied()) } else { scan(p) };
                assert_eq!(
                    walk(&f.0, version, blocked, stat, |_| unreachable!()).unwrap_err(),
                    file_error(dir.as_os_str(), denied())
                );
                assert_eq!(
                    walk(&f.0, version, scan, stat, |_| Err(denied())).unwrap_err(),
                    permission
                );
                let mut reader = File::open(&path).unwrap();
                walk(&f.0, version, scan, stat, |_| reader.try_clone()).unwrap();
                assert_eq!(reader.stream_position().unwrap(), 32);
                check_native_products(&f.0, version).unwrap();
            }
        }
    }
}
