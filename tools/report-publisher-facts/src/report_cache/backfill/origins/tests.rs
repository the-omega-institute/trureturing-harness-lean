#![cfg(test)]
use super::*;
use crate::{compiler_receipts::runtime::physical_row, inputs, observer_io::fingerprint};
use std::{os::unix::process::ExitStatusExt, process::ExitStatus};

const ROOT: &str = "/checkout";
const SCRIBE: &str = "/pinned/scribe";
const OLD: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
const MID: &str = "cccccccccccccccccccccccccccccccccccccccc";
const NEW: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const MATHLIB: &str = "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee";

fn output(code: i32, bytes: &[u8]) -> Output {
    Output {
        status: ExitStatus::from_raw(code << 8),
        stdout: bytes.to_vec(),
        stderr: Vec::new(),
    }
}

#[test]
fn scribe_gets_raw_nul_paths_and_the_same_primary_revision_as_git() -> Result<()> {
    let base = format!("lean-modules-{OLD}");
    let plan = json!({"source": NEW, "base_version": base});
    let paths = b"Blueprint/path with space.md\0D5/line\nbreak.lean\0Golden/Frozen/state/D5/Owner.lean.json\0Reg/\xff\0";
    for fetch in [false, true] {
        let mut calls = Vec::new();
        let roots = select_roots(
            Path::new(ROOT),
            &plan,
            Some(OsStr::new(SCRIBE)),
            |command| {
                assert_eq!(command.get_current_dir(), Some(Path::new(ROOT)));
                let args: Vec<_> = command
                    .get_args()
                    .map(|arg| arg.to_str().unwrap())
                    .collect();
                calls.push(args[0].to_owned());
                if args[0] != "lean-inputs" {
                    assert_eq!(command.get_program(), "git");
                }
                match args[0] {
                    "cat-file" => {
                        assert_eq!(args, ["cat-file", "-e", &format!("{OLD}^{{tree}}")]);
                        Ok(output(if fetch { 1 } else { 0 }, b""))
                    }
                    "fetch" => {
                        assert_eq!(
                            args,
                            [
                                "fetch",
                                "--no-tags",
                                "--depth=1",
                                "--filter=blob:none",
                                "origin",
                                OLD
                            ]
                        );
                        Ok(output(0, b""))
                    }
                    "diff" => {
                        assert_eq!(
                            args,
                            [
                                "diff",
                                "--no-renames",
                                "--name-only",
                                "-z",
                                OLD,
                                NEW,
                                "--",
                                "Blueprint",
                                "D5",
                                "Reg",
                                "Golden"
                            ]
                        );
                        Ok(output(0, paths))
                    }
                    "lean-inputs" => {
                        assert_eq!(command.get_program(), SCRIBE);
                        assert_eq!(&args[..3], ["lean-inputs", "--affected", "--paths-from"]);
                        assert_eq!(fs::read(args[3])?, paths);
                        assert_eq!(&args[4..], ["--base", OLD]);
                        Ok(output(0, br#"{"targets":["D5.A","D5.Z","D5.A"]}"#))
                    }
                    unexpected => panic!("unexpected command {unexpected}"),
                }
            },
        )?;
        assert_eq!(roots, Names::from(["D5.A".into(), "D5.Z".into()]));
        if fetch {
            assert_eq!(calls, ["cat-file", "fetch", "diff", "lean-inputs"]);
        } else {
            assert_eq!(calls, ["cat-file", "diff", "lean-inputs"]);
        }
    }
    Ok(())
}

#[test]
fn empty_scope_skips_scribe_and_failed_commands_do_not_retry() -> Result<()> {
    let base = format!("lean-modules-{OLD}");
    let root = Path::new(ROOT);
    for version in [
        String::new(),
        format!("{base}-part-2"),
        format!("{base}-report"),
        format!("lean-modules-{NEW}"),
    ] {
        let plan = json!({"source":NEW, "base_version":version});
        assert!(select_roots(root, &plan, None, |_| panic!("unexpected git"))?.is_empty());
    }
    let plan = json!({"source":NEW, "base_version":base});
    assert!(select_roots(root, &plan, None, |_| Ok(output(0, b"")))?.is_empty());
    for pin in [None, Some(OsStr::new("untrusted/scribe"))] {
        let err = select_roots(root, &plan, pin, |_| Ok(output(0, b"D5/A.lean\0"))).unwrap_err();
        assert!(err.to_string().contains("pinned Scribe"));
    }
    for failure in ["fetch", "diff", "lean-inputs"] {
        let mut failed = false;
        assert!(
            select_roots(root, &plan, Some(OsStr::new(SCRIBE)), |command| {
                assert!(!failed, "retried after {failure}");
                let verb = command.get_args().next().unwrap();
                failed = verb == failure;
                let missing = verb == "cat-file" && failure == "fetch";
                Ok(output(i32::from(failed || missing), b"D5/A.lean\0"))
            })
            .is_err()
        );
        assert!(failed);
    }
    Ok(())
}

#[derive(Clone, Default)]
struct Fake {
    plans: BTreeMap<String, Value>,
    assets: BTreeMap<String, (Value, Value)>,
    history: Vec<Value>,
    interrupted: bool,
    reads: Vec<String>,
}

impl Observations for Fake {
    fn plan(&mut self, version: &str, source: &str) -> Result<Option<Value>> {
        assert_eq!(version, format!("lean-modules-{source}"));
        self.reads.push(format!("plan {source}"));
        Ok(self.plans.get(source).cloned())
    }

    fn asset(&mut self, version: &str, name: &str) -> Result<Option<Value>> {
        self.reads.push(format!("asset {version}"));
        Ok(self.assets.get(name).map(|row| row.0.clone()))
    }

    fn header(&mut self, version: &str, asset: &Value, sha: &str) -> Result<Value> {
        self.reads.push(format!("header {version}"));
        assert_eq!(asset["digest"], format!("sha256:{sha}"));
        Ok(self.assets[field(asset, "name")?].1.clone())
    }

    fn catalogs(&mut self, mathlib: &str, sources: &[String], stream: &mut File) -> Result<()> {
        assert_eq!(mathlib, MATHLIB);
        assert!(sources.windows(2).all(|w| w[0] < w[1]));
        self.reads.push("catalogs".into());
        for row in &self.history {
            assert!(sources.iter().any(|s| row["source"] == *s));
            writeln!(stream, "{row}")?;
        }
        if self.interrupted {
            return Err("incomplete history".into());
        }
        Ok(())
    }
}

fn plan(source: &str) -> Value {
    json!({
        "source":source, "version":format!("lean-modules-{source}"), "kind":"compiler",
        "schema":"lean-module-shards-v1", "mathlib":MATHLIB, "mathlib_version":"pin",
        "compiler_dag":{"coherent":true,"units":{}, "seeds":{"rows":{}, "owners":{}}},
        "targets":{"D.A":{"key":"3".repeat(64)}, "D.B":{"key":"4".repeat(64)}, "Internal":{"key":"5".repeat(64)}}
    })
}

fn receipt() -> Value {
    json!(["6".repeat(64), "7".repeat(64), 99])
}

fn targets() -> Value {
    json!({"D.A":{"key":"8".repeat(64),"report_inputs":[]}, "D.B":{"key":"9".repeat(64),"report_inputs":["B"]}, "Internal":{}})
}

fn facts() -> Value {
    json!({"D.A":"a".repeat(64), "D.B":"b".repeat(64)})
}

// Build a valid physical header including inherited outputs. Only external
// observations are faked; validation reconstructs the actual publication.
fn seed(
    reader: &mut Fake,
    current: &mut Value,
    owner: &Value,
    group: &str,
    members: &[&str],
    origins: Value,
) -> Result<()> {
    let part = if group == "Split" { "-part-2" } else { "" };
    let version = format!("{}{part}", field(owner, "version")?);
    let row = physical_row(owner, group, &json!(members))?;
    let seeds = &owner["compiler_dag"]["seeds"];
    let mut outputs = Vec::new();
    for &name in members {
        let sha = if let Some(address) = seeds["owners"][name].as_str() {
            &seeds["rows"][address]["sha256"]
        } else {
            &receipt()[1]
        };
        outputs.push(json!([name, sha]));
    }
    let assembly = fingerprint(&json!([row["fingerprint"], outputs]))?;
    let id = fingerprint(&json!([row["key"], assembly]))?;
    let asset = format!("compiler-shard-{id}.tar.gz");
    let sha = "c".repeat(64);
    let metadata = json!({"id":30,"name":asset,"state":"uploaded","size":100,"digest":format!("sha256:{sha}")});
    let header = json!({"group":group,"members":members,"origins":origins});
    let seeds = &mut current["compiler_dag"]["seeds"];
    seeds["rows"][group] = json!({"version":version,"asset":asset,"assembly":assembly,"members":members,"bytes":100,"sha256":sha});
    for &name in members {
        seeds["owners"][name] = json!(group);
    }
    reader.assets.insert(asset, (metadata, header));
    Ok(())
}

fn split() -> Result<(Value, Fake)> {
    let mut reader = Fake::default();
    let mut current = plan(NEW);
    let mut owner = plan(OLD);
    let (a, b) = ("1".repeat(64), "2".repeat(64));
    owner["compiler_dag"]["units"] = json!({
        &a: {"members":["D.A","Internal"]}, &b: {"members":["D.B"]}
    });
    seed(
        &mut reader,
        &mut current,
        &owner,
        "Shared",
        &["D.A", "D.B"],
        json!({&a:receipt(),&b:receipt()}),
    )?;
    seed(
        &mut reader,
        &mut current,
        &owner,
        "Split",
        &["Internal"],
        json!({&a:receipt()}),
    )?;
    reader.plans.insert(OLD.into(), owner);
    let mut catalog = json!({"source":OLD, "units":{}, "keys":{}});
    for (key, name) in [(a, "D.A"), (b, "D.B")] {
        let input = targets()[name]["key"].clone();
        catalog["keys"][name] = input.clone();
        catalog["units"][key.clone()] =
            inputs::unit_row(json!([key, receipt(), MATHLIB, [[name, input]], null]))?;
    }
    reader.history.push(catalog);
    Ok((current, reader))
}

#[test]
fn split_and_shared_assets_are_checked_once_and_reused_for_explicit_demand() -> Result<()> {
    let (current, reader) = split()?;
    let mut history = History::with_reader(&current, reader)?;
    let (groups, raw) = history.upgrades(Path::new(ROOT), &targets(), &facts())?;
    let a = "1".repeat(64);
    let b = "2".repeat(64);
    assert_eq!(groups[OLD][&a]["facts"], json!({"D.A":facts()["D.A"]}));
    assert_eq!(groups[OLD][&b]["facts"], json!({"D.B":facts()["D.B"]}));
    assert_eq!(history.upgrade_order(), [a.clone(), b.clone()]);
    assert_eq!(raw.len(), 2);
    assert_eq!(raw[&history.raw_order()[0]]["members"], json!(["D.A"]));
    assert_eq!(history.counts(), (1, 2, 0));
    let reads = history.reader.reads.clone();
    assert_eq!(reads.len(), 6);
    assert_eq!(reads[5], format!("header lean-modules-{OLD}-part-2"));
    let roots = Names::from(["D.A".into(), "D.B".into()]);
    assert_eq!(
        history.demanded(&roots, &targets(), &facts(), &Names::new())?,
        groups
    );
    assert_eq!(history.demand_order(), [a, b]);
    assert_eq!(history.counts(), (1, 2, 3));
    assert!(history
        .demanded(&roots, &targets(), &facts(), &roots)?
        .is_empty());
    assert!(history.demand_order().is_empty());
    assert_eq!(history.reader.reads, reads);
    Ok(())
}

#[test]
fn failed_history_never_processes_its_valid_prefix_and_bad_prior_stops_before_assets() -> Result<()>
{
    let (current, mut reader) = split()?;
    reader.interrupted = true;
    let mut history = History::with_reader(&current, reader)?;
    assert!(history
        .upgrades(Path::new(ROOT), &targets(), &facts())
        .is_err());
    assert_eq!(history.reader.reads, ["catalogs"]);
    assert_eq!(history.counts(), (0, 0, 0));
    history.reader.interrupted = false;
    history.reader.history[0]["units"]["1".repeat(64)]["fingerprint"] = json!("d".repeat(64));
    assert!(history
        .upgrades(Path::new(ROOT), &targets(), &facts())
        .is_err());
    assert_eq!(history.counts(), (1, 0, 0));
    assert_eq!(history.reader.reads.len(), 3);
    assert!(history.raw_order().is_empty());
    Ok(())
}

#[test]
fn non_report_members_and_changed_inputs_cannot_shrink_an_inherited_unit() -> Result<()> {
    let (current, reader) = split()?;
    for change in [
        "missing",
        "compiler key",
        "native",
        "report key",
        "no facts",
        "report tag",
        "self",
    ] {
        let mut plan = current.clone();
        let mut targets = targets();
        let mut facts = facts();
        targets["D.B"]["key"] = json!("0".repeat(64));
        let dag = &mut plan["compiler_dag"];
        match change {
            "missing" => {
                dag["seeds"]["owners"]
                    .as_object_mut()
                    .unwrap()
                    .remove("Internal");
            }
            "compiler key" => plan["targets"]["Internal"]["key"] = json!("0".repeat(64)),
            "native" => dag["units"]["different"] = json!({"members":["Internal"]}),
            "report key" => targets["D.A"]["key"] = json!("0".repeat(64)),
            "no facts" => facts = json!({}),
            "report tag" => {
                dag["seeds"]["rows"]["Split"]["version"] =
                    json!(format!("lean-modules-{OLD}-report"))
            }
            "self" => {
                dag["seeds"]["rows"]["Split"]["version"] = json!(format!("lean-modules-{NEW}"))
            }
            _ => unreachable!(),
        }
        let mut history = History::with_reader(&plan, reader.clone())?;
        assert_eq!(
            history.upgrades(Path::new(ROOT), &targets, &facts)?,
            (Rows::new(), Rows::new()),
            "{change}"
        );
        assert_eq!(history.counts(), (1, 0, 0));
    }
    let empty = plan(NEW);
    let mut history = History::with_reader(&empty, reader)?;
    assert_eq!(
        history.upgrades(Path::new(ROOT), &targets(), &facts())?,
        (Rows::new(), Rows::new())
    );
    assert!(history.reader.reads.is_empty());
    Ok(())
}

#[test]
fn tag_owner_and_physical_claims_are_checked_before_reuse() -> Result<()> {
    let (current, reader) = split()?;
    for field in ["version", "source", "kind", "mathlib"] {
        let mut fake = reader.clone();
        fake.plans.get_mut(OLD).unwrap()[field] = json!("other");
        let mut history = History::with_reader(&current, fake)?;
        assert!(history.locate("D.A").is_err(), "{field}");
        assert_eq!(history.reader.reads.len(), 1);
    }
    for missing in [false, true] {
        let mut fake = reader.clone();
        if missing {
            fake.plans.clear();
        } else {
            fake.plans.get_mut(OLD).unwrap()["compiler_dag"]["coherent"] = json!(false);
        }
        let mut history = History::with_reader(&current, fake)?;
        assert_eq!(history.locate("D.A")?, None);
        assert_eq!(history.locate("D.B")?, None);
        assert_eq!(history.counts(), (1, 0, 2));
        assert_eq!(history.reader.reads.len(), 1);
    }
    let seed = &current["compiler_dag"]["seeds"]["rows"]["Shared"];
    let name = field(seed, "asset")?;
    for (key, value) in [
        ("digest", seed["sha256"].clone()),
        ("state", json!("starter")),
        ("size", json!(101)),
    ] {
        let mut fake = reader.clone();
        fake.assets.get_mut(name).unwrap().0[key] = value;
        let mut history = History::with_reader(&current, fake)?;
        assert!(history.locate("D.A").is_err());
        assert_eq!(history.reader.reads.len(), 2);
    }
    let mut fake = reader.clone();
    fake.assets.get_mut(name).unwrap().1["origins"]["1".repeat(64)][1] = json!("f".repeat(64));
    let mut history = History::with_reader(&current, fake)?;
    assert!(history.locate("D.A").is_err());
    let mut history = History::with_reader(&current, reader)?;
    let owner = history.plan(OLD)?.unwrap();
    history.origins(&owner, seed)?;
    for (field, value) in [
        ("assembly", json!("1".repeat(64))),
        ("members", json!(["D.A"])),
    ] {
        let mut stale = seed.clone();
        stale[field] = value;
        assert!(history.origins(&owner, &stale).is_err());
    }
    assert_eq!(history.reader.reads.len(), 3);
    Ok(())
}

#[test]
fn demand_crosses_reassembly_and_checks_every_original_member() -> Result<()> {
    let (mut middle, mut reader) = split()?;
    middle["source"] = json!(MID);
    middle["version"] = json!(format!("lean-modules-{MID}"));
    let key = "1".repeat(64);
    let members = ["D.A", "D.B", "Internal"];
    reader.plans.get_mut(OLD).unwrap()["compiler_dag"]["units"] =
        json!({ &key: {"members":members} });
    for (_, header) in reader.assets.values_mut() {
        header["origins"] = json!({ &key:receipt() });
    }
    let mut current = plan(NEW);
    seed(
        &mut reader,
        &mut current,
        &middle,
        "Outer",
        &members,
        json!({}),
    )?;
    reader.plans.insert(MID.into(), middle);
    let roots = Names::from(["D.A".into(), "D.B".into()]);
    let subset = json!({"D.B":facts()["D.B"]});
    let mut history = History::with_reader(&current, reader.clone())?;
    let groups = history.demanded(&roots, &targets(), &subset, &Names::new())?;
    assert_eq!(groups[OLD][&key]["facts"], subset);
    assert_eq!(groups[OLD][&key]["members"], json!(["D.A", "D.B"]));
    assert_eq!(history.counts(), (2, 3, 3));
    assert_eq!(history.demand_order(), [key]);
    for case in ["native", "different receipt", "cycle", "different key"] {
        let mut current = current.clone();
        let mut fake = reader.clone();
        let middle = fake.plans.get_mut(MID).unwrap();
        let split = &mut middle["compiler_dag"]["seeds"]["rows"]["Split"];
        match case {
            "native" => current["compiler_dag"]["units"]["local"] = json!({"members":["Internal"]}),
            "different receipt" => {
                fake.assets.get_mut(field(split, "asset")?).unwrap().1["origins"]["1".repeat(64)]
                    [0] = json!("e".repeat(64))
            }
            "cycle" => split["version"] = json!(format!("lean-modules-{NEW}")),
            "different key" => middle["targets"]["D.B"]["key"] = json!("0".repeat(64)),
            _ => unreachable!(),
        }
        let mut history = History::with_reader(&current, fake)?;
        assert!(
            history
                .demanded(&roots, &targets(), &subset, &Names::new())?
                .is_empty(),
            "{case}"
        );
    }
    Ok(())
}

#[test]
fn receipt_mismatch_does_not_mask_a_broken_second_manifest() -> Result<()> {
    let (current, mut reader) = split()?;
    let key = "1".repeat(64);
    let seeds = &current["compiler_dag"]["seeds"]["rows"];
    let first = field(&seeds["Shared"], "asset")?;
    reader.assets.get_mut(first).unwrap().1["origins"][&key][0] = json!("d".repeat(64));
    let mut history = History::with_reader(&current, reader.clone())?;
    let (groups, raw) = history.upgrades(Path::new(ROOT), &targets(), &facts())?;
    assert!(groups[OLD].get(&key).is_none());
    assert_eq!(raw.len(), 1);
    assert_eq!(history.counts(), (1, 2, 0));
    reader.assets.remove(field(&seeds["Split"], "asset")?);
    let mut history = History::with_reader(&current, reader)?;
    assert!(history
        .upgrades(Path::new(ROOT), &targets(), &facts())
        .is_err());
    assert!(history.raw_order().is_empty());
    Ok(())
}

#[test]
fn demand_uses_first_seen_origins_while_upgrade_restore_uses_sorted_sources() -> Result<()> {
    let mut current = plan(NEW);
    current["targets"]["D.C"] = json!({"key":"e".repeat(64)});
    let mut targets = targets();
    targets["D.C"] = json!({"key":"d".repeat(64),"report_inputs":[]});
    let mut facts = facts();
    facts["D.C"] = json!("c".repeat(64));
    let (a, b, c) = ("1".repeat(64), "3".repeat(64), "2".repeat(64));
    let mut reader = Fake::default();
    // Modern MID arrives before legacy OLD. Sorted roots hit MID, OLD, MID.
    for (source, group, names, keys) in [
        (MID, "Modern", vec!["D.A", "D.C"], vec![&a, &c]),
        (OLD, "Legacy", vec!["D.B"], vec![&b]),
    ] {
        let mut owner = plan(source);
        owner["targets"] = current["targets"].clone();
        let mut catalog = json!({"source":source,"units":{},"keys":{}});
        let mut origins = json!({});
        for (&name, key) in names.iter().zip(keys) {
            owner["compiler_dag"]["units"][key] = json!({"members":[name]});
            origins[key] = receipt();
            catalog["keys"][name] = targets[name]["key"].clone();
            catalog["units"][key] = inputs::unit_row(json!([
                key,
                receipt(),
                MATHLIB,
                [[name, targets[name]["key"]]],
                null
            ]))?;
        }
        seed(&mut reader, &mut current, &owner, group, &names, origins)?;
        reader.history.push(catalog);
        reader.plans.insert(source.into(), owner);
    }
    let mut history = History::with_reader(&current, reader)?;
    let (groups, raw) = history.upgrades(Path::new(ROOT), &targets, &facts)?;
    assert_eq!(
        history.upgrade_order(),
        [b.as_str(), a.as_str(), c.as_str()]
    );
    let original: Vec<_> = history
        .raw_order()
        .iter()
        .map(|id| &raw[id]["members"][0])
        .collect();
    assert_eq!(original, ["D.B", "D.A", "D.C"]);
    let roots = Names::from(["D.A".into(), "D.B".into(), "D.C".into()]);
    assert_eq!(
        history.demanded(&roots, &targets, &facts, &Names::new())?,
        groups
    );
    assert_eq!(history.demand_order(), [a, c, b]);
    Ok(())
}

#[test]
fn overlapping_original_claims_are_ambiguous() -> Result<()> {
    let (current, mut reader) = split()?;
    reader.plans.get_mut(OLD).unwrap()["compiler_dag"]["units"]["2".repeat(64)]["members"] =
        json!(["D.A", "D.B"]);
    let mut history = History::with_reader(&current, reader)?;
    let err = history.locate("D.A").unwrap_err();
    assert!(err.to_string().contains("ambiguous original compiler unit"));
    Ok(())
}

#[test]
fn only_a_nonempty_catalog_with_a_coherent_owner_requires_keys() -> Result<()> {
    let (current, mut reader) = split()?;
    reader.history[0].as_object_mut().unwrap().remove("keys");
    let mut invalid = History::with_reader(&current, reader.clone())?;
    let error = invalid
        .upgrades(Path::new(ROOT), &targets(), &facts())
        .unwrap_err();
    assert!(error.to_string().contains("missing historical Report keys"));
    let mut empty = reader.clone();
    empty.history[0]["units"] = json!({});
    reader.plans.get_mut(OLD).unwrap()["compiler_dag"]["coherent"] = json!(false);
    for (fake, count) in [(empty, 0), (reader, 1)] {
        let mut history = History::with_reader(&current, fake)?;
        assert_eq!(
            history.upgrades(Path::new(ROOT), &targets(), &facts())?,
            (Rows::new(), Rows::new())
        );
        assert_eq!(history.counts(), (count, 0, 0));
    }
    Ok(())
}
