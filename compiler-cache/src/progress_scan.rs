//! Observe Lake trace versions and collect complete compiler progress groups.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (changed && members > 0 && newest <= trace)))]
pub fn complete(changed: bool, members: usize, newest: i64, trace: i64) -> bool {
    changed && members > 0 && newest <= trace
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (known && ilean && c && count == if module { 3usize } else { 1usize })
))]
fn library(known: bool, ilean: bool, c: bool, count: usize, module: bool) -> bool {
    known && ilean && c && count == if module { 3 } else { 1 }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{complete, library};
    use crate::publication_policy::lowercase_hex;
    use rustix::fs::{self, AtFlags, Dir, FileType, Mode, OFlags};
    use rustix::io::Errno;
    use serde::Deserialize;
    use serde_json::{Map, Value, json};
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs::File;
    use std::io::Read;
    use std::path::Path;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Version = (u64, u64, i64);
    const PACKAGES: [&str; 5] = [
        "",
        "reg/",
        "lean-inspector/interface/",
        "lean-inspector/producer/",
        "lean-inspector/reg/",
    ];
    const LIB: &str = "lib/lean";

    // A concurrent build can remove a component or replace it with a link.
    fn optional<T>(result: std::result::Result<T, Errno>) -> Result<Option<T>> {
        match result {
            Ok(value) => Ok(Some(value)),
            Err(Errno::NOENT | Errno::NOTDIR | Errno::LOOP) => Ok(None),
            Err(error) => Err(error.into()),
        }
    }

    fn directory(root: &File, path: &Path) -> Result<Option<File>> {
        let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        let mut dir = root.try_clone()?;
        for part in path {
            let Some(fd) = optional(fs::openat(&dir, part, flags, Mode::empty()))? else {
                return Ok(None);
            };
            dir = File::from(fd);
        }
        Ok(Some(dir))
    }

    fn stat(dir: &File, name: &str) -> Result<Option<fs::Stat>> {
        optional(fs::statat(dir, name, AtFlags::SYMLINK_NOFOLLOW))
    }

    fn version(info: &fs::Stat) -> Result<Version> {
        let ns = i128::from(info.st_mtime) * 1_000_000_000 + i128::from(info.st_mtime_nsec);
        Ok((info.st_ino, info.st_size.try_into()?, ns.try_into()?))
    }

    fn contents(dir: &File, name: &str) -> Result<Option<Vec<u8>>> {
        let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
        let Some(fd) = optional(fs::openat(dir, name, flags, Mode::empty()))? else {
            return Ok(None);
        };
        let mut file = File::from(fd);
        if !file.metadata()?.is_file() {
            return Ok(None);
        }
        let mut data = Vec::new();
        file.read_to_end(&mut data)?;
        Ok(Some(data))
    }

    // Optional publication inputs can be absent during a concurrent Lake build.
    // Walk from a pinned directory, never follow a link, and check the actual
    // open descriptor too, in case a regular file was replaced after stat.
    pub(crate) fn optional_file(root: &Path, parent: &Path, name: &str) -> Option<Vec<u8>> {
        let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        let root = File::from(fs::open(root, flags, Mode::empty()).ok()?);
        let dir = directory(&root, parent).ok()??;
        regular(&dir, name).ok()??;
        contents(&dir, name).ok()?
    }

    struct Trace<'a> {
        package: &'a File,
        base: &'a str,
        tree: &'a str,
        subdir: &'a str,
        parent: &'a File,
        name: &'a str,
        current: Version,
    }

    impl Trace<'_> {
        fn path(&self, tree: &str, name: &str) -> String {
            format!("{}{tree}/{}{name}", self.base, self.subdir)
        }
    }

    fn walk(
        dir: &File,
        subdir: &str,
        visit: &mut impl FnMut(&File, &str, &str, Version) -> Result<bool>,
    ) -> Result<bool> {
        for entry in Dir::read_from(dir)? {
            let entry = entry?;
            let name = entry.file_name().to_str()?;
            if matches!(name, "." | "..") {
                continue;
            }
            if !name.ends_with(".trace")
                && !matches!(entry.file_type(), FileType::Directory | FileType::Unknown)
            {
                continue;
            }
            let Some(info) = stat(dir, name)? else {
                continue;
            };
            match FileType::from_raw_mode(info.st_mode) {
                FileType::Directory => {
                    let Some(child) = directory(dir, Path::new(name))? else {
                        continue;
                    };
                    if walk(&child, &format!("{subdir}{name}/"), visit)? {
                        return Ok(true);
                    }
                }
                FileType::RegularFile if name.ends_with(".trace") => {
                    if visit(dir, subdir, name, version(&info)?)? {
                        return Ok(true);
                    }
                }
                _ => {}
            }
        }
        Ok(false)
    }

    fn traces(build: &Path, mut visit: impl FnMut(Trace<'_>) -> Result<bool>) -> Result<()> {
        let Some(root) = directory(&File::open(".")?, build)? else {
            return Ok(());
        };
        for base in PACKAGES {
            let Some(package) = directory(&root, Path::new(base))? else {
                continue;
            };
            for tree in ["bin", LIB, "ir"] {
                let Some(dir) = directory(&package, Path::new(tree))? else {
                    continue;
                };
                if walk(&dir, "", &mut |parent, subdir, name, current| {
                    visit(Trace {
                        package: &package,
                        base,
                        tree,
                        subdir,
                        parent,
                        name,
                        current,
                    })
                })? {
                    return Ok(());
                }
            }
        }
        Ok(())
    }

    pub(crate) fn mark(build: &Path) -> Result<Value> {
        let mut before = Map::new();
        traces(build, |trace| {
            before.insert(trace.path(trace.tree, trace.name), json!(trace.current));
            Ok(false)
        })?;
        Ok(Value::Object(before))
    }

    const FIELDS: &[(&str, &[&str])] = &[
        ("o", &["olean", "olean.server", "olean.private"]),
        ("i", &["ilean"]),
        ("c", &["c"]),
        ("b", &["bc"]),
        ("r", &["ir"]),
        ("rs", &["ir.sig"]),
    ];

    struct Output<'a> {
        name: String,
        digest: &'a str,
        in_ir: bool,
    }

    fn outputs<'a>(trace: &Trace<'_>, value: &'a Value) -> Option<Vec<Output<'a>>> {
        let stem = Path::new(trace.name).file_stem()?.to_str()?;
        if trace.tree != LIB {
            let digest = value.as_str()?.split('.').next()?;
            return Some(vec![Output {
                name: stem.to_owned(),
                digest,
                in_ir: false,
            }]);
        }

        let fields = value.as_object()?;
        let oleans = fields.get("o")?.as_array()?;
        let known = fields
            .keys()
            .all(|key| key == "m" || FIELDS.iter().any(|&(field, _)| field == key));
        if !library(
            known,
            value["i"].is_string(),
            value["c"].is_string(),
            oleans.len(),
            value["m"].as_bool() == Some(true),
        ) {
            return None;
        }
        let mut products = Vec::new();
        for &(key, allowed) in FIELDS {
            let Some(field) = fields.get(key) else {
                continue;
            };
            let descriptors = if key == "o" {
                oleans.as_slice()
            } else {
                std::slice::from_ref(field)
            };
            for descriptor in descriptors {
                let (digest, extension) = descriptor.as_str()?.split_once('.')?;
                if !allowed.contains(&extension) {
                    return None;
                }
                products.push(Output {
                    name: format!("{stem}.{extension}"),
                    digest,
                    in_ir: matches!(key, "c" | "b"),
                });
            }
        }
        Some(products)
    }

    fn regular(dir: &File, name: &str) -> Result<Option<fs::Stat>> {
        Ok(
            stat(dir, name)?
                .filter(|s| FileType::from_raw_mode(s.st_mode) == FileType::RegularFile),
        )
    }

    fn group(trace: &Trace<'_>) -> Result<Option<BTreeMap<String, i64>>> {
        let Some(bytes) = contents(trace.parent, trace.name)? else {
            return Ok(None);
        };
        let Ok(metadata) = serde_json::from_slice::<Value>(&bytes) else {
            return Ok(None);
        };
        let Some(products) = outputs(trace, &metadata["outputs"]) else {
            return Ok(None);
        };
        let ir = if trace.tree == LIB {
            directory(trace.package, &Path::new("ir").join(trace.subdir))?
        } else {
            None
        };
        let mut members = vec![(trace.parent, trace.tree, trace.name.to_owned())];
        for product in products {
            let (dir, tree) = if product.in_ir {
                let Some(dir) = ir.as_ref() else {
                    return Ok(None);
                };
                (dir, "ir")
            } else {
                (trace.parent, trace.tree)
            };
            let hash = format!("{}.hash", product.name);
            if !lowercase_hex(product.digest.as_bytes(), 16)
                || regular(dir, &product.name)?.is_none()
                || regular(dir, &hash)?.is_none()
            {
                return Ok(None);
            }
            let Some(data) = contents(dir, &hash)? else {
                return Ok(None);
            };
            if std::str::from_utf8(&data).map(str::trim).ok() != Some(product.digest) {
                return Ok(None);
            }
            members.push((dir, tree, product.name));
            members.push((dir, tree, hash));
        }

        // Sample every member again after validating the sidecars. The original
        // trace version remains the upper bound, even for the trace itself.
        let mut times = BTreeMap::new();
        for (dir, tree, name) in members {
            let Some(info) = regular(dir, &name)? else {
                return Ok(None);
            };
            times.insert(trace.path(tree, &name), version(&info)?.2);
        }
        Ok(Some(times))
    }

    pub(crate) fn select(build: &Path, before: &Value, probe: bool) -> Result<(u64, Vec<String>)> {
        let before = before
            .as_object()
            .ok_or("invalid compiler progress baseline")?;
        let mut paths = BTreeSet::new();
        let mut groups = 0;
        traces(build, |trace| {
            let path = trace.path(trace.tree, trace.name);
            let previous =
                Option::<Version>::deserialize(before.get(&path).unwrap_or(&Value::Null));
            if matches!(&previous, Ok(Some(old)) if *old == trace.current) {
                return Ok(false);
            }
            let Some(times) = group(&trace)? else {
                return Ok(false);
            };
            // Only a valid observation consumes the previous version.
            let newest = times.values().copied().max().unwrap_or(i64::MIN);
            if !complete(
                previous? != Some(trace.current),
                times.len(),
                newest,
                trace.current.2,
            ) {
                return Ok(false);
            }
            groups += 1;
            paths.extend(times.into_keys());
            Ok(probe)
        })?;
        Ok((groups, paths.into_iter().collect()))
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::runtime::{mark, select};
    use serde_json::{Value, json};
    use std::fs::{self, File, FileTimes};
    use std::os::unix::fs::{MetadataExt, symlink};
    use std::path::PathBuf;
    use std::time::{Duration, UNIX_EPOCH};

    const HASH: &str = "0123456789abcdef";

    struct Build(PathBuf);

    impl Build {
        fn new() -> Self {
            let dir = std::env::temp_dir()
                .canonicalize()
                .unwrap()
                .join(uuid::Uuid::new_v4().to_string());
            fs::create_dir(&dir).unwrap();
            Self(dir)
        }

        fn write(&self, path: &str, data: &str, second: u64) {
            let file = self.0.join(path);
            fs::create_dir_all(file.parent().unwrap()).unwrap();
            fs::write(&file, data).unwrap();
            let time = UNIX_EPOCH + Duration::from_secs(second);
            File::open(file)
                .unwrap()
                .set_times(FileTimes::new().set_modified(time))
                .unwrap();
        }

        fn product(&self, path: &str) {
            self.write(path, "output", 10);
            self.write(&format!("{path}.hash"), &format!("{HASH}\n"), 10);
        }

        fn trace(&self, path: &str, outputs: Value) {
            self.write(path, &json!({"outputs":outputs}).to_string(), 10);
        }
    }

    impl Drop for Build {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    #[test]
    fn mark_is_metadata_only_and_probe_stops_at_first_complete_group() {
        let build = Build::new();
        assert_eq!(mark(&build.0.join("missing")).unwrap(), json!({}));
        let trace = "bin/lean-tool.trace";
        build.write(trace, "unfinished", 9);
        let mut before = mark(&build.0).unwrap();
        assert_eq!(
            before[trace][0],
            build.0.join(trace).metadata().unwrap().ino()
        );
        assert_eq!(before[trace][1], 10);
        assert_eq!(before[trace][2], 9_000_000_000i64);
        assert_eq!(
            select(&build.0, &before, false).unwrap(),
            (0, Vec::<String>::new())
        );
        build.product("bin/lean-tool");
        build.trace(trace, json!(format!("{HASH}.exe")));
        build.product("reg/ir/Main.c.o");
        build.trace("reg/ir/Main.c.o.trace", json!(HASH));
        before["reg/ir/Main.c.o.trace"] = json!("invalid version");
        let (groups, paths) = select(&build.0, &before, true).unwrap();
        assert_eq!(groups, 1);
        assert_eq!(paths, ["bin/lean-tool", "bin/lean-tool.hash", trace]);
        assert!(select(&build.0, &before, false).is_err());
        assert_eq!(
            select(&build.0, &mark(&build.0).unwrap(), true).unwrap().0,
            0
        );
    }

    #[test]
    fn module_and_ir_groups_share_paths_but_count_separately() {
        let build = Build::new();
        let base = "lean-inspector/producer";
        let stem = format!("{base}/lib/lean/D5/Foo.Bar");
        let ir = format!("{base}/ir/D5/Foo.Bar");
        let outputs = json!({
            "m":true, "o":[format!("{HASH}.olean"),format!("{HASH}.olean.server"),format!("{HASH}.olean.private")],
            "i":format!("{HASH}.ilean"), "c":format!("{HASH}.c"), "b":format!("{HASH}.bc"),
            "r":format!("{HASH}.ir"), "rs":format!("{HASH}.ir.sig")
        });
        let mut expected = vec![format!("{stem}.trace"), format!("{ir}.c.trace")];
        for ext in [
            "olean",
            "olean.server",
            "olean.private",
            "ilean",
            "ir",
            "ir.sig",
            "c",
            "bc",
        ] {
            let prefix = if matches!(ext, "c" | "bc") {
                &ir
            } else {
                &stem
            };
            let path = format!("{prefix}.{ext}");
            build.product(&path);
            expected.push(format!("{path}.hash"));
            expected.push(path);
        }
        build.trace(&format!("{stem}.trace"), outputs);
        build.trace(&format!("{ir}.c.trace"), json!(HASH));
        expected.sort();
        assert_eq!(select(&build.0, &json!({}), false).unwrap(), (2, expected));
        build.write(&format!("{ir}.bc.hash"), HASH, 11);
        assert_eq!(select(&build.0, &json!({}), false).unwrap().0, 1);
    }

    #[test]
    fn library_checks_descriptor_shape_and_the_package_ir_directory() {
        let build = Build::new();
        let base = "lean-inspector/interface";
        let stem = format!("{base}/lib/lean/D5/A");
        let trace = format!("{stem}.trace");
        build.product(&format!("{stem}.olean"));
        build.product(&format!("{stem}.ilean"));
        build.product(&format!("{base}/ir/D5/A.c"));
        build.product(&format!("{base}/ir/D5/A.bc"));
        let ordinary = json!({
            "m": 1, "o": [format!("{HASH}.olean")],
            "i": format!("{HASH}.ilean"), "c": format!("{HASH}.c")
        });
        build.trace(&trace, ordinary.clone());
        let mut before = json!({});
        before[&trace] = Value::Null;
        assert_eq!(select(&build.0, &before, false).unwrap().0, 1);
        for (key, value) in [
            ("m", json!(true)),
            ("o", json!(format!("{HASH}.olean"))),
            ("i", Value::Null),
            ("c", json!(format!("{HASH}.bc"))),
            ("extra", json!(false)),
        ] {
            let mut invalid = ordinary.clone();
            invalid[key] = value;
            build.trace(&trace, invalid);
            assert_eq!(select(&build.0, &before, false).unwrap().0, 0, "{key}");
        }
        let mut missing = ordinary.clone();
        missing.as_object_mut().unwrap().remove("c");
        build.trace(&trace, missing);
        assert_eq!(select(&build.0, &before, false).unwrap().0, 0);
        build.trace(&trace, ordinary);
        let ir = build.0.join(base).join("ir/D5");
        fs::rename(&ir, build.0.join(base).join("saved")).unwrap();
        symlink("../saved", ir).unwrap();
        assert_eq!(select(&build.0, &before, true).unwrap().0, 0);
    }

    #[test]
    fn broken_outputs_and_links_never_enter_a_group() {
        let build = Build::new();
        build.write("bin/bad.trace", "{", 10);
        build.trace("bin/missing.trace", json!(HASH));
        build.product("bin/wrong");
        build.trace("bin/wrong.trace", json!("aaaaaaaaaaaaaaaa"));
        build.product("bin/link");
        build.trace("bin/link.trace", json!(HASH));
        fs::rename(build.0.join("bin/link.hash"), build.0.join("hash")).unwrap();
        symlink("../hash", build.0.join("bin/link.hash")).unwrap();
        build.product("other/A");
        build.trace("other/A.trace", json!(HASH));
        symlink("../other", build.0.join("bin/nested")).unwrap();
        symlink("other", build.0.join("ir")).unwrap();
        symlink("../other/A.trace", build.0.join("bin/symlink.trace")).unwrap();
        let before = mark(&build.0).unwrap();
        assert_eq!(before.as_object().unwrap().len(), 4);
        let bad = json!({"bin/missing.trace":"not an observed group"});
        assert_eq!(
            select(&build.0, &bad, false).unwrap(),
            (0, Vec::<String>::new())
        );
    }

    #[test]
    fn bin_requires_a_regular_product_and_matching_lowercase_sidecar() {
        let build = Build::new();
        let trace = "lean-inspector/reg/bin/tool.trace";
        let product = "lean-inspector/reg/bin/tool";
        let hash = format!("{product}.hash");
        let groups = || select(&build.0, &json!({}), false).unwrap().0;
        build.trace(trace, json!(HASH));
        build.write(product, "output", 10);
        assert_eq!(groups(), 0);
        build.write(&hash, &format!("  {HASH}\n"), 10);
        assert_eq!(groups(), 1);
        build.write(product, "updated", 11);
        assert_eq!(groups(), 0);
        build.write(product, "output", 10);
        build.trace(trace, json!(HASH.to_uppercase()));
        build.write(&hash, &HASH.to_uppercase(), 10);
        assert_eq!(groups(), 0);
        build.trace(trace, json!(HASH));
        build.write(&hash, HASH, 10);
        let path = build.0.join(product);
        fs::rename(&path, path.with_file_name("saved")).unwrap();
        symlink("saved", path).unwrap();
        assert_eq!(groups(), 0);
    }
}
