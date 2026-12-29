//! Select only program roots and Report inputs invalidated by a sparse plan.
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
    ensures result@ == rebuild@ + removed@.to_set(),
))]
fn changes<K: Ord>(rebuild: BTreeSet<K>, removed: Vec<K>) -> BTreeSet<K> {
    let mut result = rebuild;
    let mut it = removed.into_iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), it@.1 == removed@, 0 <= it@.0 <= removed.len(),
            result@ == rebuild@ + removed@.take(it@.0).to_set(),
        decreases removed.len() - it@.0,
    ))]
    loop {
        let Some(key) = it.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {assert(removed@.take(it@.0) =~= removed@);}
            return result;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let i = it@.0 - 1;
            removed@.lemma_take_succ_push(i);
            removed@.take(i).lemma_push_to_set_commute(key);
        }
        result.insert(key);
        #[cfg(verus_keep_ghost)]
        proof! { assert(result@ =~= rebuild@ + removed@.take(it@.0).to_set()); }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(hit =>
    requires obeys_cmp::<K>(),
    ensures hit <==> exists|j:int| 0 <= j < roots.len() && changed@.contains(#[trigger] roots@[j]),
))]
fn intersects<K: Ord>(changed: &BTreeSet<K>, roots: &[K]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), i <= roots.len(),
            forall|j:int| 0 <= j < i ==> !changed@.contains(#[trigger] roots@[j]),
        decreases roots.len() - i,
    ))]
    while i < roots.len() {
        if changed.contains(&roots[i]) {
            #[cfg(verus_keep_ghost)]
            proof! {assert(changed@.contains(roots@[i as int]));}
            return true;
        }
        i += 1;
    }
    false
}

// Both the program list and the module table have observable order.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result@ == rows@.filter(|x:(K,bool)| x.1).map_values(|x:(K,bool)| x.0),
))]
fn selected<K>(rows: Vec<(K, bool)>) -> Vec<K> {
    let mut result = Vec::new();
    let mut it = rows.into_iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant it@.1 == rows@, 0 <= it@.0 <= rows.len(),
            result@ == rows@.take(it@.0).filter(|x:(K,bool)| x.1).map_values(|x:(K,bool)| x.0),
        decreases rows.len() - it@.0,
    ))]
    loop {
        let Some((name, keep)) = it.next() else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(rows@.take(it@.0) =~= rows@); }
            return result;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let i = it@.0 - 1;
            rows@.lemma_take_succ_push(i);
            let pred = |x:(K,bool)| x.1;
            let prefix = rows@.take(i);
            assert(rows@.take(i+1).drop_last() =~= prefix);
            assert(rows@.take(i+1).last() == (name,keep));
            reveal(Seq::filter);
            assert(rows@.take(i+1).filter(pred) == if keep {prefix.filter(pred).push((name,keep))} else {prefix.filter(pred)});
        }
        if keep {
            result.push(name);
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(result@ =~= rows@.take(it@.0).filter(|x:(K,bool)| x.1).map_values(|x:(K,bool)| x.0));}
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(build => ensures
    build.is_none() == (!executable && !alias),
    (build == Some(true)) == (executable && changed),
))]
fn program(executable: bool, alias: bool, changed: bool) -> Option<bool> {
    if executable {
        Some(changed)
    } else if alias {
        Some(false)
    } else {
        None
    }
}

// External adapters supply the two files (or absence), and decode claims
// from exactly the matching record. The scan owns order and short circuits.
type Prior = Option<(Vec<u8>, Vec<u8>)>;

#[cfg(verus_keep_ghost)]
verus! {
    spec fn matched<K,E,G: Fn(Vec<u8>) -> Result<Vec<K>,E>>(
        changed: Set<K>, decode: G, bytes: Vec<u8>, answer: Result<bool,E>,
    ) -> bool {
        match answer {
            Err(e) => decode.ensures((bytes,), Err::<Vec<K>,E>(e)),
            Ok(hit) => exists|v:Vec<K>| #[trigger] decode.ensures((bytes,), Ok::<Vec<K>,E>(v))
                && (hit <==> exists|j:int| 0 <= j < v.len() && changed.contains(#[trigger] v@[j])),
        }
    }

    spec fn decision<K,E,F: Fn(usize) -> Result<Prior,E>,G: Fn(Vec<u8>) -> Result<Vec<K>,E>>(
        name: K, changed: Set<K>, read:F, decode:G, i:usize, answer:Result<bool,E>,
    ) -> bool {
        if changed.contains(name) { answer == Ok::<bool,E>(true) } else {
            (answer is Err && read.ensures((i,), Err::<Prior,E>(answer->Err_0)))
            || (answer == Ok::<bool,E>(true) && read.ensures((i,), Ok::<Prior,E>(None)))
            || exists|old:Vec<u8>, current:Vec<u8>|
                #[trigger] read.ensures((i,), Ok::<Prior,E>(Some((old,current))))
                && (if old@ != current@ { answer == Ok::<bool,E>(true) }
                    else { matched(changed,decode,current,answer) })
        }
    }

    spec fn prefix<K,E,F: Fn(usize) -> Result<Prior,E>,G: Fn(Vec<u8>) -> Result<Vec<K>,E>>(
        names: Seq<K>, changed:Set<K>, read:F, decode:G, end:usize, kept:Seq<usize>,
    ) -> bool
        decreases end,
    {
        if end == 0 { kept.len() == 0 } else {
            let i = (end-1) as usize;
            (decision(names[i as int],changed,read,decode,i,Ok(false))
                && prefix(names,changed,read,decode,i,kept))
            || (decision(names[i as int],changed,read,decode,i,Ok(true))
                && kept.len()>0 && kept.last()==i
                && prefix(names,changed,read,decode,i,kept.drop_last()))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(answer =>
    requires obeys_cmp::<K>(), read.requires((i,)),
        forall|bytes:Vec<u8>| #[trigger] decode.requires((bytes,)),
    ensures decision(*name,changed@,*read,*decode,i,answer),
))]
fn needs_report<
    K: Ord,
    E,
    F: Fn(usize) -> Result<Prior, E>,
    G: Fn(Vec<u8>) -> Result<Vec<K>, E>,
>(
    name: &K,
    changed: &BTreeSet<K>,
    read: &F,
    decode: &G,
    i: usize,
) -> Result<bool, E> {
    if changed.contains(name) {
        return Ok(true);
    }
    let Some((old, current)) = read(i)? else {
        return Ok(true);
    };
    if !crate::byte_match::same_bytes(&old, &current) {
        return Ok(true);
    }
    let claims = decode(current)?;
    Ok(intersects(changed, &claims))
}

#[cfg_attr(verus_keep_ghost, verus_spec(answer =>
    requires obeys_cmp::<K>(),
        forall|i:usize| i < names.len() ==> #[trigger] read.requires((i,)),
        forall|bytes:Vec<u8>| #[trigger] decode.requires((bytes,)),
    ensures match answer {
        Ok(kept) => prefix(names@,changed@,read,decode,names.len() as usize,kept@),
        Err(e) => exists|i:usize, kept:Seq<usize>| i < names.len()
            && #[trigger] prefix(names@,changed@,read,decode,i,kept)
            && decision(names@[i as int],changed@,read,decode,i,Err(e)),
    },
))]
fn scan<K: Ord, E, F: Fn(usize) -> Result<Prior, E>, G: Fn(Vec<u8>) -> Result<Vec<K>, E>>(
    names: &[K],
    changed: &BTreeSet<K>,
    read: F,
    decode: G,
) -> Result<Vec<usize>, E> {
    let mut kept = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=names.len(), obeys_cmp::<K>(),
            forall|j:usize| j < names.len() ==> #[trigger] read.requires((j,)),
            forall|bytes:Vec<u8>| #[trigger] decode.requires((bytes,)),
            prefix(names@,changed@,read,decode,i,kept@),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        let save = needs_report(&names[i], changed, &read, &decode, i)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((((i+1) as usize)-1) as usize == i);
            assert(kept@.push(i).drop_last() =~= kept@);
        }
        if save {
            kept.push(i);
        }
        i += 1;
    }
    Ok(kept)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r == Some(false)) <==> empty && bytes <= 65536,
    (r == Some(true)) <==> !empty && bytes <= 65536,
    r.is_none() <==> bytes > 65536,
))]
pub(crate) fn scope(empty: bool, bytes: usize) -> Option<bool> {
    if bytes > 65536 {
        None
    } else {
        Some(!empty)
    }
}

// Each step can only expose its own outcome. In particular a failed tool
// cannot request a fallback and a refused plan cannot start the next step.
enum Programs<P> {
    Failed(u8),
    Unknown(String),
    Ready(P),
}

#[cfg_attr(test, derive(Debug, PartialEq))]
enum Next {
    Regenerate,
    Shared,
    Unknown(String),
    Excess,
    Finished(u8),
    Reports(Vec<String>),
}

type Batch = (u8, Vec<String>, usize);

#[cfg(verus_keep_ghost)]
verus! {
    spec fn built<E>(run:Result<Batch,E>, answer:Result<Next,E>) -> bool {
        match run {
            Err(e) => answer == Err::<Next,E>(e),
            Ok((code,names,bytes)) => answer == Ok::<Next,E>(
                if code != 0 { Next::Finished(code) }
                else if bytes > 65536 { Next::Excess }
                else if names.len()==0 { Next::Finished(0) }
                else { Next::Reports(names) }),
        }
    }

    spec fn resolved<P,E,G:FnOnce(P)->Result<Batch,E>>(
        result:Result<Programs<P>,E>, build:G, answer:Result<Next,E>,
    ) -> bool {
        match result {
            Err(e) => answer == Err::<Next,E>(e),
            Ok(Programs::Failed(code)) => answer == Ok::<Next,E>(Next::Finished(code)),
            Ok(Programs::Unknown(name)) => answer == Ok::<Next,E>(Next::Unknown(name)),
            Ok(Programs::Ready(p)) => exists|out:Result<Batch,E>|
                #[trigger] build.ensures((p,),out) && built(out,answer),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(answer =>
    requires obeys_cmp::<K>(), decode.requires(()),
        forall|c:BTreeSet<K>| #[trigger] resolve.requires((c,)),
        forall|p:P| #[trigger] build.requires((p,)),
    ensures if regenerate {answer == Ok::<Next,E>(Next::Regenerate)}
        else { (answer is Err && decode.ensures((),Err::<BTreeSet<K>,E>(answer->Err_0)))
          || exists|c:BTreeSet<K>| #[trigger] decode.ensures((),Ok::<BTreeSet<K>,E>(c))
            && (if exists|j:int| 0<=j<shared.len() && c@.contains(#[trigger] shared@[j]) {
                answer == Ok::<Next,E>(Next::Shared)
            } else {
                exists|s:Result<Programs<P>,E>| #[trigger] resolve.ensures((c,),s) && resolved(s,build,answer)
            }) },
))]
fn decide<K: Ord, P, E, D, F, G>(
    regenerate: bool,
    shared: &[K],
    decode: D,
    resolve: F,
    build: G,
) -> Result<Next, E>
where
    D: FnOnce() -> Result<BTreeSet<K>, E>,
    F: FnOnce(BTreeSet<K>) -> Result<Programs<P>, E>,
    G: FnOnce(P) -> Result<Batch, E>,
{
    if regenerate {
        return Ok(Next::Regenerate);
    }
    let changed = decode()?;
    if intersects(&changed, shared) {
        return Ok(Next::Shared);
    }
    let prepared = match resolve(changed)? {
        Programs::Failed(code) => return Ok(Next::Finished(code)),
        Programs::Unknown(name) => return Ok(Next::Unknown(name)),
        Programs::Ready(p) => p,
    };
    let (code, names, bytes) = build(prepared)?;
    if code != 0 {
        return Ok(Next::Finished(code));
    }
    Ok(match scope(names.is_empty(), bytes) {
        None => Next::Excess,
        Some(false) => Next::Finished(0),
        Some(true) => Next::Reports(names),
    })
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    installed_lake, matches_plan, prepare, which, FieldError, Outcome, PROGRAMS,
};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::dispatch::{logged, Reader, Task};
    use crate::ordinary::{reader, requested};
    use crate::workspace::native::Result;
    use crate::{build_work::quoted, unique_json};
    use rustix::fs::{access, Access};
    use serde_json::Value;
    use std::{
        collections::BTreeMap,
        env,
        ffi::OsStr,
        fs::{self, File},
        io,
        os::unix::fs::MetadataExt,
        path::{Path, PathBuf},
        process::Command,
    };

    // Program roots of both pinned #839 program_inputs.py files (740d23ca).
    pub(crate) const PROGRAMS: [(&str, &str); 3] = [
        ("leanInspector/reportWorkspace", "ReportWorkspace"),
        ("leanInspector/reportInspector", "Inspector"),
        (
            "leanInspector/inputDiscovery",
            "LeanInformationAudit.Contract.InputDiscovery",
        ),
    ];

    pub(crate) enum Outcome {
        Finished(u8),
        Reports(Vec<String>),
    }

    // Copy identity fields verbatim in meaning, even for a malformed
    // predecessor. Validation of the identity belongs to the caller.
    fn identity(value: &Value) -> String {
        match value {
            Value::String(text) => quoted(text.as_ref()),
            Value::Array(items) => format!(
                "[{}]",
                items.iter().map(identity).collect::<Vec<_>>().join(", ")
            ),
            Value::Object(fields) => format!(
                "{{{}}}",
                fields
                    .iter()
                    .map(|(k, v)| format!("{}: {}", quoted(k.as_ref()), identity(v)))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            _ => value.to_string(),
        }
    }

    fn refuse(plan: &Value, root: &Path, reason: &str) -> Result<Outcome> {
        let Some(path) = env::var_os("LEAN_CACHE_SPARSE_FALLBACK_FILE") else {
            eprintln!("missing LEAN_CACHE_SPARSE_FALLBACK_FILE");
            return Ok(Outcome::Finished(1));
        };
        let (Some(commit), Some(base)) =
            (plan.get("target_commit"), plan.get("base_manifest_sha256"))
        else {
            eprintln!("missing sparse plan identity");
            return Ok(Outcome::Finished(1));
        };
        let content = format!(
            "{{\"target_commit\": {}, \"base_manifest_sha256\": {}, \"reason\": {}}}",
            identity(commit),
            identity(base),
            quoted(reason.as_ref())
        );
        fs::write(root.join(path), content)?;
        Err(reason.to_string().into())
    }

    // Separate invalid TOML (exit 2) from valid TOML missing a package
    // field (exit 1). Visit fields in the order used by both profiles.
    fn package(
        text: &str,
        exe: &mut BTreeMap<String, String>,
        aliases: &mut BTreeSet<String>,
    ) -> Result<()> {
        let config: toml::Table = toml::from_str(text)?;
        let package = config
            .get("name")
            .and_then(toml::Value::as_str)
            .ok_or(FieldError("name"))?;
        let section = |key: &'static str| -> Result<&[toml::Value]> {
            match config.get(key) {
                None => Ok(&[]),
                Some(toml::Value::Array(items)) => Ok(items),
                _ => Err(FieldError(key).into()),
            }
        };
        for item in section("lean_exe")? {
            let name = item
                .get("name")
                .and_then(toml::Value::as_str)
                .ok_or(FieldError("name"))?;
            let root = match item.get("root") {
                Some(v) => v.as_str().ok_or(FieldError("root"))?,
                None => name,
            };
            exe.insert(format!("{package}/{name}"), root.into());
        }
        let defaults: BTreeSet<_> = match config.get("defaultTargets") {
            Some(toml::Value::Array(items))
                if !items.iter().any(|item| item.is_array() || item.is_table()) =>
            {
                items
                    .iter()
                    .filter_map(toml::Value::as_str)
                    .map(String::from)
                    .collect()
            }
            Some(toml::Value::Table(keys)) => keys.keys().cloned().collect(),
            Some(toml::Value::String(s)) => s.chars().map(|c| c.to_string()).collect(),
            _ => return Err(FieldError("defaultTargets").into()),
        };
        for item in section("lean_lib")? {
            let name = item
                .get("name")
                .and_then(toml::Value::as_str)
                .ok_or(FieldError("name"))?;
            if defaults.contains(name) {
                aliases.insert(format!("{package}/{name}"));
            }
        }
        Ok(())
    }

    fn programs(
        root: &Path,
        changed: &BTreeSet<Member>,
    ) -> Result<std::result::Result<Vec<String>, String>> {
        let mut exe = BTreeMap::from(PROGRAMS.map(|(k, v)| (k.to_string(), v.to_string())));
        let mut aliases = BTreeSet::from(["leanInspector/LeanInformationAudit".to_string()]);
        for d in [
            "tools/lean-inspector-reg",
            "tools/lean-inspector-interface",
            "Reg",
        ] {
            package(
                &fs::read_to_string(root.join(d).join("lakefile.toml"))?,
                &mut exe,
                &mut aliases,
            )?;
        }
        for (name, module) in &exe {
            if let Some((package, _)) = name.split_once('/') {
                aliases.insert(format!("{package}/{module}"));
            }
        }
        let mut rows = Vec::new();
        for name in requested()? {
            let module = exe.get(&name);
            let Some(build) = program(
                module.is_some(),
                aliases.contains(&name),
                module.is_some_and(|v| changed.contains(&Member::Module(v.clone()))),
            ) else {
                return Ok(Err(format!(
                    "unrecognized sparse program obligation {name}"
                )));
            };
            rows.push((name, build));
        }
        Ok(Ok(selected(rows)))
    }

    fn metadata(path: &Path) -> io::Result<Option<fs::Metadata>> {
        match fs::metadata(path) {
            Ok(info) => Ok(Some(info)),
            Err(e)
                if matches!(
                    e.raw_os_error(),
                    Some(libc::ENOENT | libc::ENOTDIR | libc::ELOOP | libc::EBADF)
                ) =>
            {
                Ok(None)
            }
            Err(e) => Err(e),
        }
    }

    #[derive(Debug)]
    pub(crate) struct FieldError(&'static str);

    impl std::fmt::Display for FieldError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(f, "missing or invalid sparse field '{}'", self.0)
        }
    }
    impl std::error::Error for FieldError {}

    // Preserve the issued set operations. Object keys and string characters
    // are iterable. Scalar list members can match a claim, never a module name.
    #[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
    enum Member {
        Module(String),
        Number(String),
        Null,
    }

    fn members(input: &Value, key: &'static str) -> Result<Vec<Member>> {
        use Member::*;
        match input.get(key) {
            Some(Value::Object(map)) => Ok(map.keys().cloned().map(Module).collect()),
            Some(Value::String(s)) => Ok(s.chars().map(|c| Module(c.to_string())).collect()),
            Some(Value::Array(values)) => values
                .iter()
                .map(|v| {
                    Ok(match v {
                        Value::String(s) => Module(s.clone()),
                        Value::Null => Null,
                        Value::Bool(b) => Number(u8::from(*b).to_string()),
                        Value::Number(n) => Number(if n.is_f64() {
                            let x = n.as_f64().ok_or(FieldError(key))?;
                            if x == 0.0 {
                                "0".into()
                            } else {
                                x.to_string()
                            }
                        } else {
                            n.to_string()
                        }),
                        _ => return Err(FieldError(key).into()),
                    })
                })
                .collect(),
            _ => Err(FieldError(key).into()),
        }
    }

    fn changed_modules(plan: &Value) -> Result<BTreeSet<Member>> {
        let rebuild = members(plan, "rebuild_modules")?.into_iter().collect();
        Ok(changes(rebuild, members(plan, "removed_modules")?))
    }

    fn prior(state: &Path, name: &str, row: &Value) -> Result<Prior> {
        let archive = state.join("modules").join(format!("{name}.zip"));
        if !metadata(&archive)?.is_some_and(|m| m.is_file()) {
            return Ok(None);
        }
        let before = state.join("inputs").join(format!("{name}.json"));
        if !metadata(&before)?.is_some_and(|m| m.is_file()) {
            return Ok(None);
        }
        let bytes = fs::read(before)?;
        let encoded = row.as_str().ok_or(FieldError("record"))?;
        if !encoded.is_ascii() {
            return Err("invalid ASCII module record".into());
        }
        Ok(Some((bytes, encoded.as_bytes().to_owned())))
    }

    fn modules(root: &Path, changed: &BTreeSet<Member>) -> Result<Vec<String>> {
        let state = root.join(".lake/build/lean-inspector");
        let data = unique_json::decode(&fs::read(state.join("module-inputs.json"))?)?;
        let records = data["records"].as_object().ok_or(FieldError("records"))?;
        // preserve_order retains the issued table's order. Decode no row
        // before the preceding rows have been admitted.
        let rows: Vec<_> = records.iter().collect();
        let names: Vec<_> = records.keys().cloned().map(Member::Module).collect();
        let kept = scan(
            &names,
            changed,
            |i| prior(&state, rows[i].0, rows[i].1),
            |bytes| members(&serde_json::from_slice(&bytes)?, "claims"),
        )?;
        Ok(kept.into_iter().map(|i| rows[i].0.clone()).collect())
    }

    pub(crate) fn which(root: &Path, name: &str) -> Option<PathBuf> {
        let path = env::var_os("PATH").unwrap_or_else(|| "/bin:/usr/bin".into());
        env::split_paths(&path)
            .map(|d| d.join(name))
            .find(|p| root.join(p).is_file() && access(root.join(p), Access::EXEC_OK).is_ok())
    }

    // An explicit selection must never fall through to another Lake on PATH.
    pub(crate) fn installed_lake(root: &Path) -> Result<PathBuf> {
        select_lake(env::var_os("LAKE_BIN").as_deref(), || {
            which(root, "lake").map(|p| root.join(p))
        })
    }

    fn select_lake(
        explicit: Option<&OsStr>,
        lookup: impl FnOnce() -> Option<PathBuf>,
    ) -> Result<PathBuf> {
        explicit
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .or_else(lookup)
            .filter(|p| p.is_absolute() && p.is_file() && access(p, Access::EXEC_OK).is_ok())
            .ok_or_else(|| "an installed Lake toolchain is required (LAKE_BIN)".into())
    }

    pub(crate) fn matches_plan(
        root: &Path,
        plan: &OsStr,
        argv: &[std::ffi::OsString],
    ) -> Result<bool> {
        let plan = unique_json::decode(&fs::read(root.join(plan))?)?;
        let changed = changed_modules(&plan)?;
        if intersects(&changed, &shared_inputs()) {
            return Ok(false);
        }
        let Ok(names) = programs(root, &changed)? else {
            return Ok(false);
        };
        match argv {
            [bin, ..] if bin == "lake" => Ok(crate::dispatch::selected(root, argv, &names)),
            [_, _, _, action, _, roots] if action == "compile-scope-with-writer" => {
                Ok(*roots == modules(root, &changed)?.join(" ").as_str())
            }
            [action] => Ok(action == "inputs"),
            _ => Ok(false),
        }
    }

    // The workspace may be reached via a hard link or a symlink. Compare
    // the selected file, not its spelling, before asking MSBuild anything.
    fn workspace_reader(root: &Path, producer: &Path) -> io::Result<bool> {
        let workspace = root.join("tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll");
        let Some(local) = metadata(&workspace)? else {
            return Ok(false);
        };
        let chosen = fs::metadata(producer)?;
        Ok(crate::same_file(
            local.dev(),
            local.ino(),
            chosen.dev(),
            chosen.ino(),
        ))
    }

    fn query(root: &Path, cmd: &mut Command) {
        cmd.env("FULL_BUILD", "0")
            .arg("msbuild")
            .arg(root.join("tools/StrataLint.Lean/StrataLint.Lean.csproj"))
            .args([
                "-question",
                "-p:Configuration=Release",
                "-nologo",
                "-v:quiet",
            ]);
    }

    fn check_workspace(root: &Path, logs: &Path, guard: &File, mut cmd: Command) -> Result<u8> {
        use crate::dispatch::{foreground, supervise};
        use crate::regenerate::{direct, io_message, phase_to, result_code};
        use std::io::Write;

        const NAME: &str = "native-check-workspace-producer";
        let path = env::var_os("STRATALINT_INSPECTOR_PHASES")
            .filter(|p| !p.is_empty())
            .map(|p| root.join(p).into_os_string());
        query(root, &mut cmd);
        logged(logs, "producer-check", true, |out, mut err| {
            cmd.stdout(out.try_clone()?).stderr(err.try_clone()?);
            direct(&mut cmd, Some(guard))?;
            phase_to(NAME, path.as_deref(), None, err);
            let result = foreground(|| {
                if let Some(code) = crate::interrupt::signal_exit() {
                    return Ok(code);
                }
                let current = match cmd.spawn() {
                    Ok(child) => {
                        let status = supervise(child, None)?;
                        if !status.success() {
                            writeln!(err, "lean-inspector-native: prebuilt utility reader needs a build; run make lean-report-prepare with the same LEAN_TARGETS or FULL_BUILD=1")?;
                        }
                        status.success()
                    }
                    Err(error) => {
                        writeln!(
                            err,
                            "lean-inspector-native: {}",
                            io_message(&error, cmd.get_program())
                        )?;
                        false
                    }
                };
                Ok(result_code(current))
            });
            phase_to(NAME, path.as_deref(), Some(matches!(result, Ok(0))), err);
            result
        })
    }

    fn shared_inputs() -> [Member; 3] {
        [
            "Inspector",
            "LeanInformationAudit.Contract.InputDiscovery",
            "LeanInformationAudit.TemplateEnrollment",
        ]
        .map(|name| Member::Module(name.into()))
    }

    pub(crate) fn prepare(
        root: &Path,
        logs: &Path,
        driver: &Command,
        guard: &File,
        producer: &Path,
        configured: &OsStr,
        regenerate: bool,
    ) -> Result<Outcome> {
        let plan = unique_json::decode(&fs::read(root.join(configured))?)?;
        let shared = shared_inputs();
        let resolve = |changed| -> Result<_> {
            if !reader(
                producer.is_absolute(),
                producer.is_absolute() && producer.is_file(),
            ) {
                return Err(
                    format!("missing prebuilt Lean producer DLL: {}", producer.display()).into(),
                );
            }
            if workspace_reader(root, producer)? {
                let code = check_workspace(
                    root,
                    logs,
                    guard,
                    crate::ordinary::configured(driver, root, "dotnet"),
                )?;
                if code != 0 {
                    return Ok(Programs::Failed(code));
                }
            }
            let lake = installed_lake(root)?;

            match programs(root, &changed)? {
                Ok(names) => Ok(Programs::Ready((changed, lake, names))),
                Err(reason) => Ok(Programs::Unknown(reason)),
            }
        };
        let reader = Reader {
            root,
            driver,
            install: guard,
            producer,
        };
        let next = decide(
            regenerate,
            &shared,
            || changed_modules(&plan),
            resolve,
            |(changed, lake, programs)| {
                let (code, ()) = crate::ordinary::build_pair(
                    || -> Result<_> {
                        let code = if programs.is_empty() {
                            0
                        } else {
                            logged(logs, "programs", true, |out, err| {
                                reader.run(Task::Programs(&programs, Some(&lake)), out, err)
                            })?
                        };
                        Ok((code, ()))
                    },
                    |_| {
                        let code = logged(logs, "inputs", true, |out, err| {
                            reader.run(Task::Inputs(&lake), out, err)
                        })?;
                        Ok((code, ()))
                    },
                )?;
                if code != 0 {
                    return Ok((code, vec![], 0));
                }
                let names = modules(root, &changed)?;
                let size = names.join(" ").len();
                Ok((0, names, size))
            },
        )?;
        let names = match next {
            Next::Regenerate => {
                return refuse(&plan, root, "explicit regeneration requires every module")
            }
            Next::Shared => return refuse(&plan, root, "shared inspector inputs changed"),
            Next::Unknown(reason) => return refuse(&plan, root, &reason),
            Next::Excess => {
                return refuse(
                    &plan,
                    root,
                    "changed modules exceed the preparation argument limit",
                )
            }
            Next::Finished(code) => return Ok(Outcome::Finished(code)),
            Next::Reports(names) => names,
        };
        let roots = names.join(" ");
        let code = logged(logs, "programs", false, |out, err| {
            reader.run(Task::Scope(&roots), out, err)
        })?;
        if code != 0 {
            return Ok(Outcome::Finished(code));
        }
        Ok(Outcome::Reports(
            names.into_iter().map(|n| format!("+{n}:report")).collect(),
        ))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        #[test]
        fn workspace_identity_follows_links_but_not_copies() -> Result<()> {
            use std::os::unix::fs::symlink;
            let temp = tempfile::tempdir()?;
            let root = temp.path();
            let dll = root.join("tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll");
            let other = root.join("selected.dll");
            fs::write(&other, b"same bytes")?;
            assert!(!workspace_reader(root, &other)?);
            fs::create_dir_all(dll.parent().unwrap())?;
            fs::copy(&other, &dll)?;
            assert!(workspace_reader(root, &dll)?);
            assert!(!workspace_reader(root, &other)?);
            fs::remove_file(&other)?;
            fs::hard_link(&dll, &other)?;
            assert!(workspace_reader(root, &other)?);
            fs::remove_file(&other)?;
            symlink(&dll, &other)?;
            assert!(workspace_reader(root, &other)?);
            assert!(!crate::same_file(1, 2, 3, 2));
            Ok(())
        }

        #[test]
        fn workspace_query_never_requests_a_build() {
            let mut cmd = Command::new("dotnet");
            query(Path::new("/work tree"), &mut cmd);
            assert!(cmd.get_args().eq([
                "msbuild",
                "/work tree/tools/StrataLint.Lean/StrataLint.Lean.csproj",
                "-question",
                "-p:Configuration=Release",
                "-nologo",
                "-v:quiet",
            ]));
            assert_eq!(
                cmd.get_envs().find(|(k, _)| *k == "FULL_BUILD").unwrap().1,
                Some(OsStr::new("0"))
            );
        }

        #[test]
        fn malformed_query_executable_cannot_succeed_via_the_shell() -> Result<()> {
            use std::os::unix::fs::PermissionsExt;
            let tmp = tempfile::tempdir()?;
            let root = tmp.path();
            let tool = root.join("dotnet");
            // A newline is not an executable image, but a shell accepts it.
            fs::write(&tool, b"\n")?;
            fs::set_permissions(&tool, fs::Permissions::from_mode(0o755))?;
            let mut cmd = Command::new(&tool);
            cmd.current_dir(root);
            assert_eq!(check_workspace(root, root, &tempfile::tempfile()?, cmd)?, 1);
            assert_eq!(fs::read(root.join("producer-check.exit.log"))?, b"1\n");
            Ok(())
        }

        #[test]
        fn explicit_lake_never_falls_through_to_path() -> Result<()> {
            use std::os::unix::fs::PermissionsExt;
            let temp = tempfile::tempdir()?;
            let file = temp.path().join("lake");
            let choose = |p: &Path| select_lake(Some(p.as_os_str()), || panic!("PATH lookup"));
            assert!(choose(Path::new("relative/lake")).is_err());
            assert!(choose(temp.path()).is_err());
            assert!(choose(&file).is_err());
            fs::write(&file, "")?;
            fs::set_permissions(&file, fs::Permissions::from_mode(0o600))?;
            assert!(choose(&file).is_err());
            fs::set_permissions(&file, fs::Permissions::from_mode(0o700))?;
            assert_eq!(choose(&file)?, file);
            assert_eq!(
                select_lake(Some(OsStr::new("")), || Some(file.clone()))?,
                file
            );
            Ok(())
        }

        #[test]
        fn package_fields_follow_syntax_and_preserve_first_failure() -> Result<()> {
            let mut exe = BTreeMap::new();
            let mut aliases = BTreeSet::new();
            let mut parse = |text| package(text, &mut exe, &mut aliases);
            assert!(parse("name='demo'\ndefaultTargets=[")
                .unwrap_err()
                .is::<toml::de::Error>());
            for (text, field) in [
                ("defaultTargets=[]", "name"),
                ("name='demo'", "defaultTargets"),
                ("name='demo'\ndefaultTargets=[[]]", "defaultTargets"),
                ("name='demo'\n[[lean_exe]]", "name"),
                ("name='demo'\n[[lean_lib]]", "defaultTargets"),
                ("name='demo'\ndefaultTargets=[]\n[[lean_lib]]", "name"),
            ] {
                let error = parse(text).unwrap_err();
                assert_eq!(error.downcast_ref::<FieldError>().unwrap().0, field);
            }
            parse("name='demo'\ndefaultTargets=['L']\n[[lean_lib]]\nname='L'\n[[lean_exe]]\nname='Tool'")?;
            assert!(aliases.contains("demo/L"));
            assert_eq!(exe["demo/Tool"], "Tool");
            Ok(())
        }

        #[test]
        fn plan_sets_accept_iterables_but_stop_at_the_first_bad_field() -> Result<()> {
            let changed =
                changed_modules(&json!({"rebuild_modules":"AB","removed_modules":{"Gone":0}}))?;
            assert_eq!(changed.len(), 3);
            assert!(intersects(
                &changed,
                &members(&json!({"claims":{"Gone":false}}), "claims")?
            ));
            assert!(intersects(
                &changed,
                &members(&json!({"claims":"BC"}), "claims")?
            ));
            assert!(!intersects(
                &changed,
                &members(&json!({"claims":[null,1,true]}), "claims")?
            ));
            for plan in [
                json!({}),
                json!({"rebuild_modules":null}),
                json!({"rebuild_modules":[[]]}),
            ] {
                let e = changed_modules(&plan).unwrap_err();
                assert_eq!(e.downcast_ref::<FieldError>().unwrap().0, "rebuild_modules");
            }
            Ok(())
        }

        #[test]
        fn sparse_records_keep_order_skip_unneeded_bytes_and_recover() -> Result<()> {
            let host = tempfile::tempdir()?;
            let root = host.path();
            let state = root.join(".lake/build/lean-inspector");
            let inputs = state.join("inputs");
            let archives = state.join("modules");
            fs::create_dir_all(&inputs)?;
            fs::create_dir_all(&archives)?;
            let changed =
                changed_modules(&json!({"rebuild_modules":["Z"],"removed_modules":["Gone"]}))?;
            let table = state.join("module-inputs.json");
            fs::write(&table, b"{}")?;
            assert!(modules(root, &changed).unwrap_err().is::<FieldError>());
            let same = r#"{"claims":[]}"#;
            let hit = r#"{"claims":{"Gone":1}}"#;
            for (name, value) in [
                ("Z", "!"),
                ("Q", "!"),
                ("Y", "?"),
                ("Same", same),
                ("Last", hit),
            ] {
                fs::write(archives.join(format!("{name}.zip")), b"")?;
                fs::write(inputs.join(format!("{name}.json")), value)?;
            }
            fs::remove_file(inputs.join("Q.json"))?;
            let records = |last: &str| {
                json!({"records":{"Z":"!","A":null,"Q":"!","Y":"!","Same":same,"Last":last}})
                    .to_string()
            };
            for (bad, field) in [("?", false), ("{}", true)] {
                fs::write(&table, records(bad))?;
                fs::write(inputs.join("Last.json"), bad)?;
                let error = modules(root, &changed).unwrap_err();
                assert_eq!(error.is::<FieldError>(), field);
            }
            fs::write(&table, records(hit))?;
            fs::write(inputs.join("Last.json"), hit)?;
            assert_eq!(modules(root, &changed)?, ["Z", "A", "Q", "Y", "Last"]);
            Ok(())
        }

        #[test]
        fn scan_never_reads_past_an_error_or_decodes_different_bytes() {
            let result = scan(
                &[3, 2, 1, 0],
                &BTreeSet::from([3]),
                |i| match i {
                    1 => Ok(Some((vec![0], vec![1]))),
                    2 => Err("read"),
                    _ => panic!("unexpected read at {i}"),
                },
                |_| panic!("unexpected claims"),
            );
            assert_eq!(result, Err("read"));
        }

        #[test]
        fn fallback_priority_and_byte_limit() {
            let run = |regen, shared, unknown, status, n, bytes| {
                decide(
                    regen,
                    &[1],
                    || {
                        assert!(!regen);
                        Ok::<_, ()>(if shared {
                            BTreeSet::from([1])
                        } else {
                            BTreeSet::new()
                        })
                    },
                    |_| {
                        assert!(!shared);
                        Ok(if unknown {
                            Programs::Unknown("bad".into())
                        } else {
                            Programs::Ready(())
                        })
                    },
                    |()| {
                        assert!(!unknown);
                        Ok((status, vec!["x".into(); n], bytes))
                    },
                )
                .unwrap()
            };
            assert_eq!(run(true, true, true, 1, 1, 65537), Next::Regenerate);
            assert_eq!(run(false, true, true, 1, 1, 65537), Next::Shared);
            assert_eq!(
                run(false, false, true, 1, 1, 65537),
                Next::Unknown("bad".into())
            );
            assert_eq!(run(false, false, false, 17, 1, 65537), Next::Finished(17));
            assert_eq!(run(false, false, false, 0, 1, 65537), Next::Excess);
            assert_eq!(
                run(false, false, false, 0, 1, 65536),
                Next::Reports(vec!["x".into()])
            );
            assert_eq!(run(false, false, false, 0, 0, 0), Next::Finished(0));
        }
    }
}
