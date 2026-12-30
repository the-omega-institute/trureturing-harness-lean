//! Lake Inspector batch scheduling. The extraction cap does not change
//! constant-comparison scope or the order in which partitions are published.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures n == 100))]
fn window_size() -> usize {
    100
}

// Zero denotes an invalid override. Only 100 is a valid three-digit value.
#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures
    n <= 100,
    (n != 0) == (
        (digits.len() == 1 && 49 <= digits@[0] <= 57)
        || (digits.len() == 2 && 49 <= digits@[0] <= 57 && 48 <= digits@[1] <= 57)
        || (digits.len() == 3 && digits@[0] == 49 && digits@[1] == 48 && digits@[2] == 48)),
    n != 0 && digits.len() == 1 ==> n == digits@[0] - 48,
    n != 0 && digits.len() == 2 ==> n == (digits@[0] - 48) * 10 + (digits@[1] - 48),
    n != 0 && digits.len() == 3 ==> n == 100,
))]
fn capacity(digits: &[u8]) -> usize {
    if digits.len() == 3 && digits[0] == 49 && digits[1] == 48 && digits[2] == 48 {
        return window_size();
    }
    if digits.is_empty() || digits[0] < 49 || digits[0] > 57 {
        return 0;
    }
    let tens = digits[0] as usize - 48;
    if digits.len() == 1 {
        return tens;
    }
    if digits.len() == 2 && digits[1] >= 48 && digits[1] <= 57 {
        return tens * 10 + (digits[1] as usize - 48);
    }
    0
}

#[cfg_attr(verus_keep_ghost, verus_spec(check => ensures check == (members > limit)))]
fn needs_constant_check(members: usize, limit: usize) -> bool {
    members > limit
}

#[cfg(verus_keep_ghost)]
verus! {
    // Indices selected in input order, one per matching projection.
    spec fn selected(flags: Seq<bool>, end: usize, judged: bool) -> Seq<usize>
        decreases end,
    {
        if end == 0 { Seq::empty() }
        else {
            let i = (end - 1) as usize;
            let prev = selected(flags, i, judged);
            if flags[i as int] == judged { prev.push(i) } else { prev }
        }
    }

    // Each successful rename returns the remaining work. A failed extraction
    // does not consume it. On rename error, stop at the first failed item.
    spec fn committed<S,E,F: Fn(usize,S) -> (S,Result<(),E>)>(
        start:S, rename:F, end:usize, remaining:S,
    ) -> bool
        decreases end,
    {
        if end == 0 { start == remaining } else {
            let i=(end-1) as usize;
            exists|prev:S,ok:Result<(),E>| ok is Ok && committed(start,rename,i,prev)
                && #[trigger] rename.ensures((i,prev),(remaining,ok))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(groups => ensures
    groups.0@ == selected(flags@,flags.len(),false),
    groups.1@ == selected(flags@,flags.len(),true),
    groups.0.len()+groups.1.len() == flags.len(),
))]
fn partition(flags: &[bool]) -> (Vec<usize>, Vec<usize>) {
    let mut raw = Vec::new();
    let mut judged = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=flags.len(),raw.len()+judged.len()==i,
            raw@ == selected(flags@,i,false),judged@ == selected(flags@,i,true),
        decreases flags.len()-i,
    ))]
    while i < flags.len() {
        #[cfg(verus_keep_ghost)]
        proof! {assert((((i+1) as usize)-1) as usize == i);}
        if flags[i] {
            judged.push(i);
        } else {
            raw.push(i);
        }
        i += 1;
    }
    (raw, judged)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|i:usize,s:S| i<count ==> #[trigger] rename.requires((i,s)),
    ensures result.0<=count,
        match ready {
            Err(e) => result == (0usize,work,Err::<(),E>(e)),
            Ok(()) => match result.2 {
                Ok(()) => result.0==count && committed(work,rename,count,result.1),
                Err(e) => result.0<count && exists|prev:S|
                    committed(work,rename,result.0,prev)
                    && #[trigger] rename.ensures((result.0,prev),(result.1,Err::<(),E>(e))),
            }
        },
))]
fn publish<S, E, F: Fn(usize, S) -> (S, Result<(), E>)>(
    ready: Result<(), E>,
    count: usize,
    work: S,
    rename: F,
) -> (usize, S, Result<(), E>) {
    if let Err(e) = ready {
        return (0, work, Err(e));
    }
    let mut i = 0;
    let mut remaining = work;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant ready is Ok,i<=count,committed(work,rename,i,remaining),
            forall|j:usize,s:S| j<count ==> #[trigger] rename.requires((j,s)),
        decreases count-i,
    ))]
    while i < count {
        let (next, attempt) = rename(i, remaining);
        match attempt {
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(attempt == Err::<(),E>(e));
                    assert(exists|prev:S| committed(work,rename,i,prev)
                        && #[trigger] rename.ensures((i,prev),(next,Err::<(),E>(e))));
                }
                return (i, next, Err(e));
            }
            Ok(()) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((((i+1) as usize)-1) as usize == i);
                    assert(attempt is Ok);
                    assert(exists|prev:S,ok:Result<(),E>| ok is Ok && committed(work,rename,i,prev)
                        && #[trigger] rename.ensures((i,prev),(next,ok)));
                }
            }
        }
        remaining = next;
        i += 1;
    }
    (i, remaining, Ok(()))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{capacity, needs_constant_check, window_size};
    use crate::inspector_child::{optional, phase_with};
    use crate::inspector_chunk::runtime::{inspect, unpack};
    use crate::inspector_module::runtime::{projection, read};
    use crate::report_shard_verify::runtime::io_message;
    use serde_json::Value;
    use std::{
        ffi::OsString,
        fs,
        io::{self, Write},
        os::unix::fs::DirBuilderExt,
        path::{Component, Path},
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Row = Vec<String>;
    type Inspect<'a> = dyn FnMut(&[Row], bool, Option<&Path>) -> Result<()> + 'a;

    fn batch_modules() -> Result<usize> {
        let Some(value) = std::env::var_os("STRATALINT_NATIVE_BATCH_MODULES") else {
            return Ok(window_size());
        };
        match capacity(value.as_encoded_bytes()) {
            0 => Err("STRATALINT_NATIVE_BATCH_MODULES requires an integer from 1 to 100".into()),
            n => Ok(n),
        }
    }

    fn finish(result: Result<()>) -> ExitCode {
        match result {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                let _ = writeln!(io::stderr(), "lean-inspector-native: {error}");
                ExitCode::FAILURE
            }
        }
    }

    fn produce_split_batch(
        rows: &[Row],
        limit: usize,
        scratch: Option<&Path>,
        inspect: &mut Inspect<'_>,
    ) -> Result<()> {
        let base = scratch
            .map(Path::to_owned)
            .unwrap_or_else(|| Path::new(&rows[0][0]).join(".lake/build/lean-inspector"));
        let dir = std::path::absolute(base.join(format!(".partition.{}", uuid::Uuid::new_v4())))?;
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&dir)
            .map_err(|e| io_message(&e, &dir))?;
        let result = (|| -> Result<()> {
            let index = dir.join("generated.json");
            fs::write(&index, b"[]").map_err(|e| io_message(&e, &index))?;
            let mut staged = rows.to_vec();
            for (i, row) in staged.iter_mut().enumerate() {
                unpack(row)?;
                row[5] = dir
                    .join(format!("{i}.zip"))
                    .into_os_string()
                    .into_string()
                    .map_err(|_| "invalid UTF-8 batch output path")?;
            }
            let ready = staged
                .chunks(limit)
                .try_for_each(|chunk| inspect(chunk, false, Some(&index)));
            let (_, _, result) =
                super::publish(ready, rows.len(), staged.into_iter(), |i, mut pending| {
                    let attempt = (|| -> Result<()> {
                        let row = pending.next().ok_or("missing staged row")?;
                        let output = Path::new(&rows[i][5]);
                        let parent = output.parent().unwrap_or(Path::new("."));
                        fs::create_dir_all(parent).map_err(|e| io_message(&e, parent))?;
                        let source = Path::new(&row[5]);
                        fs::rename(source, output).map_err(|e| {
                            format!("{} -> '{}'", io_message(&e, source), output.display()).into()
                        })
                    })();
                    (pending, attempt)
                });
            result
        })();
        fs::remove_dir_all(&dir).map_err(|e| io_message(&e, &dir))?;
        result
    }

    // pathlib.Path drops leading ./ but preserves .. and a double slash root.
    fn same_root(left: &str, right: &str) -> bool {
        let double = |s: &str| s.starts_with("//") && !s.starts_with("///");
        double(left) == double(right)
            && Path::new(left)
                .components()
                .filter(|c| *c != Component::CurDir)
                .eq(Path::new(right)
                    .components()
                    .filter(|c| *c != Component::CurDir))
    }

    pub(crate) fn produce_batch(
        mut rows: Vec<Row>,
        limit: usize,
        scratch: Option<&Path>,
        mut project: impl FnMut(&Path, &str) -> Result<Value>,
        inspect: &mut Inspect<'_>,
    ) -> Result<()> {
        rows.sort_by(|a, b| a[1].cmp(&b[1]));
        let Some(first) = rows.first() else {
            return Ok(());
        };
        if rows
            .iter()
            .any(|row| !same_root(&row[0], &first[0]) || row[4] != first[4])
        {
            return Err("mixed native batch owners".into());
        }
        if rows.windows(2).any(|pair| pair[0][1] == pair[1][1]) {
            return Err("duplicate native batch module".into());
        }
        let root = Path::new(&first[0]);
        for window in rows.chunks(window_size()) {
            let mut flags = Vec::with_capacity(window.len());
            for row in window {
                let projection = project(root, &row[1])?;
                flags.push(
                    projection["inputs"]
                        .as_array()
                        .is_some_and(|v| !v.is_empty()),
                );
            }
            let (raw, judged) = super::partition(&flags);
            for indices in [raw, judged] {
                let group: Vec<_> = indices.into_iter().map(|i| window[i].clone()).collect();
                if needs_constant_check(group.len(), limit) {
                    inspect(&group, true, None)?;
                    produce_split_batch(&group, limit, scratch, inspect)?;
                } else if !group.is_empty() {
                    inspect(&group, false, None)?;
                }
            }
        }
        Ok(())
    }

    fn operations(value: Value) -> Result<Vec<Value>> {
        let requests = match value {
            Value::Array(items) => items,
            Value::Object(items) if items.is_empty() => return Ok(Vec::new()),
            Value::String(text) if text.is_empty() => return Ok(Vec::new()),
            Value::Null => return Err("'NoneType' object is not iterable".into()),
            Value::Bool(_) => return Err("'bool' object is not iterable".into()),
            Value::Number(n) if n.is_f64() => return Err("'float' object is not iterable".into()),
            Value::Number(_) => return Err("'int' object is not iterable".into()),
            _ => return Err("unknown native batch operation".into()),
        };
        let mut produce = Vec::with_capacity(requests.len());
        for item in requests {
            let Value::Array(mut pair) = item else {
                return Err("unknown native batch operation".into());
            };
            match pair.len() {
                2 if pair[0] == "produce" => produce.push(pair.swap_remove(1)),
                2 => return Err("unknown native batch operation".into()),
                n @ 0..=1 => {
                    return Err(format!("not enough values to unpack (expected 2, got {n})").into());
                }
                _ => return Err("too many values to unpack (expected 2)".into()),
            }
        }
        Ok(produce)
    }

    // Only the sort key and the two owner fields are needed to schedule a
    // row. native.py unpacks all six fields later, inside inspect_batch_chunk.
    fn row_args(args: Value) -> Result<Row> {
        fn kind(value: &Value) -> &'static str {
            match value {
                Value::Null => "NoneType",
                Value::Bool(_) => "bool",
                Value::Number(n) if n.is_f64() => "float",
                Value::Number(_) => "int",
                Value::Object(_) => "dict",
                Value::String(_) => "str",
                Value::Array(_) => "list",
            }
        }
        let fields = match args {
            Value::Array(items) => items,
            Value::Object(_) => return Err("1".into()),
            Value::String(_) => return Err("string index out of range".into()),
            value => return Err(format!("'{}' object is not subscriptable", kind(&value)).into()),
        };
        if fields.len() < 5 {
            return Err("list index out of range".into());
        }
        if !fields[0].is_string() {
            return Err(format!("argument should be a str or an os.PathLike object where __fspath__ returns a str, not '{}'", kind(&fields[0])).into());
        }
        if !fields[1].is_string() {
            return Err(format!(
                "unsupported operand type(s) for +: '{}' and 'str'",
                kind(&fields[1])
            )
            .into());
        }
        Ok(serde_json::from_value(Value::Array(fields))?)
    }

    fn batch(args: &[OsString], log: Option<&Path>) -> Result<()> {
        let request = crate::report_command::runtime::operand(args, "batch", "request_file")?;
        crate::observer_io::catch_file_limit()?;
        let produce = operations(read(Path::new(request))?)?;
        if produce.is_empty() {
            return Ok(());
        }
        phase_with(log, "native-produce", "", || {
            let limit = batch_modules()?;
            let rows = produce.into_iter().map(row_args).collect::<Result<_>>()?;
            let scratch = optional("STRATALINT_NATIVE_WINDOW_SCRATCH");
            // Cache one dependency inventory per invocation.
            // All groups have the same root after the owner check.
            let mut inventory = None;
            produce_batch(
                rows,
                limit,
                scratch.as_deref(),
                projection,
                &mut |group, check, index| inspect(group, check, index, &mut inventory),
            )
        })
    }

    pub(crate) fn run(args: &[OsString]) -> ExitCode {
        let log = optional("STRATALINT_INSPECTOR_PHASES");
        let log = log.as_deref();
        // Both main's dispatch and the decorated batch function emit this phase.
        finish(phase_with(log, "native-batch", "", || {
            phase_with(log, "native-batch", "", || batch(args, log))
        }))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;
        use std::path::PathBuf;

        struct Scratch(PathBuf);

        impl Scratch {
            fn new() -> io::Result<Self> {
                let path = std::env::temp_dir().join(format!("batch-{}", uuid::Uuid::new_v4()));
                fs::create_dir(&path)?;
                Ok(Self(path))
            }
        }

        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }

        fn row(root: &Path, name: &str) -> Row {
            vec![
                root.display().to_string(),
                name.into(),
                "src".into(),
                "utility".into(),
                "reader".into(),
                root.join("out").join(name).display().to_string(),
            ]
        }

        fn raw(_: &Path, _: &str) -> Result<Value> {
            Ok(json!({"inputs":[]}))
        }

        #[test]
        fn publishing_consumes_only_the_attempted_prefix() {
            for fail in 0..=4 {
                let run = |ready| {
                    super::super::publish(ready, 4, Vec::new(), |i, mut attempted| {
                        attempted.push(i);
                        (attempted, if i == fail { Err("rename") } else { Ok(()) })
                    })
                };
                assert_eq!(run(Err("inspect")), (0, vec![], Err("inspect")));
                let (count, attempts, result) = run(Ok(()));
                assert_eq!(count, fail);
                assert_eq!(attempts, (0..(fail + 1).min(4)).collect::<Vec<_>>());
                assert_eq!(result.is_ok(), fail == 4);
            }
        }

        #[test]
        fn capacity_is_strict_and_independent_of_fixed_windows() {
            for n in 1..=100 {
                assert_eq!(capacity(n.to_string().as_bytes()), n);
            }
            for invalid in [
                "", "0", "00", "01", "+1", " 1", "1 ", "1\n", "101", "999", "1000", "1.0",
            ] {
                assert_eq!(capacity(invalid.as_bytes()), 0);
            }
            assert!(!needs_constant_check(100, 100));
            assert!(needs_constant_check(100, 99));
        }

        #[test]
        fn operations_checked_before_production() {
            assert!(operations(json!([])).unwrap().is_empty());
            assert_eq!(
                operations(json!([["produce", []], ["other", []]]))
                    .unwrap_err()
                    .to_string(),
                "unknown native batch operation"
            );
            assert!(operations(json!([["produce"]])).is_err());
            assert!(operations(json!([["produce", [], 0]])).is_err());
        }

        #[test]
        fn owner_duplicate_and_projection_errors_precede_unpacking() -> Result<()> {
            let valid = row(Path::new("root"), "A");
            for width in [5, 7] {
                let mut other = valid.clone();
                other.resize(width, "extra".into());
                for (root, name, expected) in [
                    ("other", "A", "mixed native batch owners"),
                    ("root", "A", "duplicate native batch module"),
                    ("root", "B", "projection failed"),
                ] {
                    other[0] = root.into();
                    other[1] = name.into();
                    let parsed = row_args(json!(other))?;
                    let result = produce_batch(
                        vec![parsed, valid.clone()],
                        1,
                        None,
                        |_, _| Err("projection failed".into()),
                        &mut |_, _, _| panic!("unexpected inspection"),
                    );
                    assert_eq!(result.unwrap_err().to_string(), expected);
                }
            }
            Ok(())
        }

        #[test]
        fn a_malformed_judged_row_keeps_the_raw_publication() -> Result<()> {
            let dir = Scratch::new()?;
            let raw = row(&dir.0, "Z");
            let mut judged = row(&dir.0, "A");
            judged.pop();
            let mut published = Vec::new();
            let result = produce_batch(
                vec![row_args(json!(judged))?, raw],
                100,
                None,
                |_, name| {
                    Ok(if name == "A" {
                        json!({"inputs":[{}]})
                    } else {
                        json!({"inputs":[]})
                    })
                },
                &mut |group, _, _| {
                    for request in group {
                        published.push(unpack(request)?[1].clone());
                    }
                    Ok(())
                },
            );
            assert_eq!(
                result.unwrap_err().to_string(),
                "not enough values to unpack (expected 6, got 5)"
            );
            assert_eq!(published, ["Z"]);
            Ok(())
        }

        #[test]
        fn bad_sort_keys_and_row_types_keep_the_original_diagnostic() {
            for (args, message) in [
                (json!(null), "'NoneType' object is not subscriptable"),
                (json!({}), "1"),
                (json!(1), "'int' object is not subscriptable"),
                (json!([]), "list index out of range"),
                (
                    json!(["root", 5, "source", "utility", "reader", "out"]),
                    "unsupported operand type(s) for +: 'int' and 'str'",
                ),
                (
                    json!([null, "A", "source", "utility", "reader", "out"]),
                    "argument should be a str or an os.PathLike object where __fspath__ returns a str, not 'NoneType'",
                ),
            ] {
                assert_eq!(row_args(args).unwrap_err().to_string(), message);
            }
        }

        #[test]
        fn owners_and_duplicates_checked_before_any_projection() {
            let a = row(Path::new("./root"), "A");
            let mut b = row(Path::new("root/"), "A");
            for (index, value, error) in [
                (0, "other", "mixed native batch owners"),
                (4, "./reader", "mixed native batch owners"),
                (0, "root", "duplicate native batch module"),
            ] {
                b[index] = value.into();
                let result = produce_batch(
                    vec![a.clone(), b.clone()],
                    1,
                    None,
                    |_, _| panic!("unexpected projection"),
                    &mut |_, _, _| panic!("unexpected inspection"),
                );
                assert_eq!(result.unwrap_err().to_string(), error);
                b = row(Path::new("root/"), "A");
            }
            assert!(!same_root("//root", "/root"));
            assert!(!same_root("x/../root", "root"));
        }

        #[test]
        fn fixed_sorted_windows_partition_raw_first_without_splitting_at_equality() -> Result<()> {
            let rows = (0..102)
                .rev()
                .map(|i| row(Path::new("root"), &format!("M{i:03}")))
                .collect();
            let mut groups = Vec::new();
            produce_batch(
                rows,
                50,
                None,
                |_, name| {
                    Ok(if name.as_bytes()[3] % 2 == 0 {
                        json!({"inputs":[{}]})
                    } else {
                        json!({"inputs":[]})
                    })
                },
                &mut |items, check, index| {
                    assert!(!check && index.is_none());
                    groups.push((
                        items[0][1].clone(),
                        items.last().unwrap()[1].clone(),
                        items.len(),
                    ));
                    Ok(())
                },
            )?;
            assert_eq!(
                groups,
                [
                    ("M001".into(), "M099".into(), 50),
                    ("M000".into(), "M098".into(), 50),
                    ("M101".into(), "M101".into(), 1),
                    ("M100".into(), "M100".into(), 1)
                ]
            );
            Ok(())
        }

        #[test]
        fn split_checks_the_group_then_shares_a_private_index_and_publishes_in_order() -> Result<()>
        {
            let dir = Scratch::new()?;
            let rows = ["C", "A", "B"].map(|s| row(&dir.0, s)).to_vec();
            let mut calls = Vec::new();
            let mut first_index = None;
            produce_batch(rows, 2, Some(&dir.0), raw, &mut |group, check, index| {
                assert!(!dir.0.join("out").exists());
                calls.push(group.iter().map(|r| r[1].as_str()).collect::<String>());
                if check {
                    assert_eq!(calls, ["ABC"]);
                    assert!(index.is_none());
                    assert_eq!(group[0][5], row(&dir.0, "A")[5]);
                } else {
                    let index = index.unwrap();
                    assert_eq!(index.file_name().unwrap(), "generated.json");
                    if let Some(path) = &first_index {
                        assert_eq!(index, path);
                        assert_eq!(fs::read(index)?, b"prior names");
                    } else {
                        assert_eq!(fs::read(index)?, b"[]");
                        fs::write(index, b"prior names")?;
                        first_index = Some(index.to_owned());
                    }
                    for r in group {
                        let n = r[1].as_bytes()[0] - b'A';
                        assert_eq!(Path::new(&r[5]), index.with_file_name(format!("{n}.zip")));
                        fs::write(&r[5], &r[1])?;
                    }
                }
                Ok(())
            })?;
            assert_eq!(calls, ["ABC", "AB", "C"]);
            assert!(!first_index.unwrap().parent().unwrap().exists());
            for name in ["A", "B", "C"] {
                assert_eq!(fs::read_to_string(dir.0.join("out").join(name))?, name);
            }
            Ok(())
        }

        #[test]
        fn projections_finish_before_inspection_and_constants_precede_staging() -> Result<()> {
            let dir = Scratch::new()?;
            let rows = ["B", "A"].map(|s| row(&dir.0, s));
            let mut seen = Vec::new();
            let err = produce_batch(
                rows.to_vec(),
                1,
                None,
                |root, name| {
                    seen.push(name.to_owned());
                    if name == "B" {
                        return Err("projection failed".into());
                    }
                    raw(root, name)
                },
                &mut |_, _, _| panic!("incomplete window"),
            )
            .unwrap_err();
            assert_eq!(seen, ["A", "B"]);
            assert_eq!(err.to_string(), "projection failed");
            let err = produce_batch(rows.to_vec(), 1, None, raw, &mut |items, check, index| {
                assert!(check && index.is_none());
                assert_eq!(items.len(), 2);
                Err("constant check failed".into())
            })
            .unwrap_err();
            assert_eq!(err.to_string(), "constant check failed");
            assert_eq!(fs::read_dir(&dir.0)?.count(), 0);
            let state = dir.0.join(".lake/build/lean-inspector");
            fs::create_dir_all(&state)?;
            produce_batch(rows.to_vec(), 1, None, raw, &mut |items, check, index| {
                if !check {
                    assert!(index.unwrap().starts_with(&state));
                    fs::write(&items[0][5], "ok")?;
                }
                Ok(())
            })?;
            assert_eq!(fs::read_dir(state)?.count(), 0);
            Ok(())
        }

        #[test]
        fn failed_extraction_preserves_old_files_but_failed_rename_keeps_published_prefix()
        -> Result<()> {
            for extraction_fails in [true, false] {
                let dir = Scratch::new()?;
                let rows = ["A", "B"].map(|s| row(&dir.0, s));
                fs::create_dir(dir.0.join("out"))?;
                fs::write(&rows[0][5], b"old")?;
                if extraction_fails {
                    fs::write(&rows[1][5], b"prior")?;
                } else {
                    fs::create_dir(&rows[1][5])?;
                }
                let result = produce_batch(
                    rows.to_vec(),
                    1,
                    Some(&dir.0),
                    raw,
                    &mut |group, check, _| {
                        if !check {
                            if extraction_fails && group[0][1] == "B" {
                                return Err("extraction failed".into());
                            }
                            fs::write(&group[0][5], b"new")?;
                        }
                        Ok(())
                    },
                );
                assert!(result.is_err());
                if extraction_fails {
                    assert_eq!(fs::read(&rows[0][5])?, b"old");
                    assert_eq!(fs::read(&rows[1][5])?, b"prior");
                } else {
                    assert_eq!(fs::read(&rows[0][5])?, b"new");
                    assert!(Path::new(&rows[1][5]).is_dir());
                }
                assert_eq!(fs::read_dir(&dir.0)?.count(), 1);
            }
            Ok(())
        }
    }
}
