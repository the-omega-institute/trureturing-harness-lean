#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    // A missing certificate can never turn a selected module into a
    // publishable negative result. A skipped module cannot carry a pair.
    fn certification_cases(selected: bool, skipped: bool, covered: bool,
                           stable: bool, interrupted: bool) {
        let outcome = super::measurement::eligible(selected, skipped, covered);
        let ready = super::publish(outcome.is_some(), stable, interrupted);
        assert(ready ==> stable && !interrupted);
        assert(ready && selected ==> (skipped != covered));
        assert(ready && selected && !skipped ==> outcome == Some(true));
        assert(ready && outcome == Some(false) ==> (!selected || skipped));
        assert(ready && !selected ==> !covered && !skipped);
    }
}

#[cfg(not(verus_keep_ghost))]
mod controls {
    use crate::frozen::graph::*;
    use serde_json::json;

    fn graph(input: &[(&str, &[&str])]) -> Graph {
        input
            .iter()
            .map(|(n, deps)| (n.to_string(), deps.iter().map(|s| s.to_string()).collect()))
            .collect()
    }

    fn names(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn import_only_seeds_carry_selection_but_not_staging_ownership() {
        for import in [
            "OmegaMath.X",
            "OmegaInit",
            "OmegaMathlib.Base",
            "OmegaBuild.Commands",
        ] {
            let g = graph(&[
                ("D5.A", &["D5.B", "D5.C"]),
                ("D5.B", &[import]),
                ("D5.C", &[import]),
                ("D5.Unrelated", &["Mathlib"]),
                ("OmegaBuild.Other", &[import]),
                ("OmegaChecks.Other", &[import]),
                ("OmegaChecks.Portable.A", &[import]),
                ("Reg.Probe", &["D5.A"]),
            ]);
            let order = names(&[
                "Reg.Probe",
                "D5.Unrelated",
                "D5.A",
                "OmegaChecks.Other",
                "OmegaBuild.Other",
                "OmegaChecks.Portable.A",
            ]);
            assert_eq!(
                select(&g, &order).unwrap(),
                names(&["D5.A", "OmegaChecks.Portable.A", "Reg.Probe"])
            );
            let sorted = closure(&g, ["D5.A"]).unwrap();
            assert_eq!(sorted, names(&["D5.B", "D5.C", "D5.A"]));
            let (host, mixed) = hosts(&g, &sorted);
            assert_eq!(host, sorted.into_iter().collect());
            assert!(mixed.is_empty());
        }
    }

    #[test]
    fn fifo_first_occurrence_and_hosted_foundation_are_independent() {
        let g = graph(&[
            ("D5.A", &["D5.Z"]),
            ("D5.B", &[]),
            ("D5.C", &["D5.A", "D5.B"]),
            ("D5.Z", &["Mathlib"]),
            ("OmegaInit.X", &[]),
            ("D5.M", &["D5.C", "OmegaInit.X"]),
        ]);
        let order = closure(&g, ["D5.M"]).unwrap();
        assert_eq!(
            order,
            names(&["D5.Z", "D5.B", "OmegaInit.X", "D5.A", "D5.C", "D5.M"])
        );
        let (host, mixed) = hosts(&g, &order);
        assert!(host.contains("D5.Z"));
        assert_eq!(mixed, names(&["D5.M"]).into_iter().collect());
    }

    #[test]
    fn no_selection_requires_a_valid_complete_graph() {
        let mut g = graph(&[(
            "D5.N",
            &["OmegaBuild.Commands.More", "OmegaChecks.Portable"],
        )]);
        assert!(select(&g, &names(&["D5.N", "Reg.Missing"]))
            .unwrap()
            .is_empty());
        assert!(select(&g, &names(&["D5.Missing"])).is_err());
        assert!(select(&g, &names(&["D5.N", "D5.N"])).is_err());
        g.insert("Other".into(), names(&["Other"]).into_iter().collect());
        assert!(select(&g, &names(&["D5.N"])).is_err());
    }

    #[test]
    fn header_count_and_errors_cannot_collapse_to_an_empty_graph() {
        let files = Sources::from([("D5.N".into(), "D5/N.lean".into())]);
        let mut g = Graph::new();
        for rows in [
            json!([]),
            json!([{"errors":["bad"]}]),
            json!([{"errors":[],"result":{}}]),
            json!([{}, {}]),
        ] {
            assert!(headers(
                &mut g,
                &files,
                &serde_json::to_vec(&json!({"imports":rows})).unwrap()
            )
            .is_err());
        }
        headers(&mut g,&files,br#"{"imports":[{"errors":[],"result":{"imports":[{"module":"OmegaMath.A"},{"module":"OmegaMath.A"}]}}]}"#).unwrap();
        assert_eq!(g, graph(&[("D5.N", &["OmegaMath.A"])]));
    }

    use crate::frozen::{
        measurement::{self, Certified, Group},
        native::*,
        stage,
    };
    use crate::workspace::native::Result;
    use serde_json::Value;
    use std::{
        cell::RefCell,
        fs,
        path::{Path, PathBuf},
        process::Command,
    };

    fn row(name: &str, included: bool) -> Value {
        let mut value = json!({"nameKey":name,"kind":"theorem","includeInStatement":included,
        "statementTypeAddress":format!("sha256:{}","a".repeat(64)),"axioms":["Quot.sound"]});
        if included {
            value["libraries"] = json!(["Mathlib", "Init"]);
        }
        value
    }

    fn module(name: &str) -> Value {
        json!({"module":name,"declarations":[row("shared",true),row("excluded",false),row("derived",true)]})
    }

    #[test]
    fn reject_invalid_wire_data_and_reordered_modules() {
        let requested = names(&["D5.A"]);
        let accepts = |data: Value| {
            measurement::decode(&serde_json::to_vec(&data).unwrap(), &requested).is_ok()
        };
        let original = json!([module("D5.A")]);
        assert!(accepts(original.clone()));
        assert!(!accepts(json!([module("D5.B")])));
        assert!(!accepts(json!([module("D5.A"), module("D5.A")])));
        for (idx, key, v) in [
            (0, "libraries", json!(null)),
            (1, "libraries", json!([])),
            (0, "axioms", json!(["a", "a"])),
            (0, "nameKey", json!("derived")),
            (1, "includeInStatement", json!(1)),
            (0, "statementTypeAddress", json!("sha256:0")),
        ] {
            let mut bad = original.clone();
            bad[0]["declarations"][idx][key] = v;
            assert!(!accepts(bad));
        }
        assert!(measurement::decode(
            br#"[{"module":"D5.B","mod\u0075le":"D5.A","declarations":[]}]"#,
            &requested
        )
        .is_err());
    }

    #[test]
    fn strict_extras_and_all_official_only_rows_are_bound_to_their_own_group() {
        let canonical = vec![module("D5.B"), module("D5.A")];
        let mut strict = vec![module("D5.A"), module("D5.B")];
        for m in &mut strict {
            m["declarations"] = json!([row("shared", true), row("extra", false)]);
        }
        let pair = || Group::pair(&canonical, strict.clone()).unwrap();
        let mut invalid = strict.clone();
        invalid[0]["declarations"][1]["axioms"] = json!(["sorryAx"]);
        assert!(Group::pair(&canonical, invalid).is_err());
        for (k, v) in [
            ("kind", json!("axiom")),
            ("includeInStatement", json!(false)),
        ] {
            let mut invalid = strict.clone();
            invalid[0]["declarations"][0][k] = v;
            assert!(Group::pair(&canonical, invalid).is_err());
        }
        let expected = vec![
            ["D5.B", "derived"],
            ["D5.B", "excluded"],
            ["D5.A", "derived"],
            ["D5.A", "excluded"],
        ];
        let mut accepted = Certified::default();
        for indices in [
            vec![],
            vec![0, 1, 2],
            vec![0, 1, 2, 2],
            vec![0, 1, 2, 3, 3],
            vec![1, 0, 2, 3],
            vec![2, 3, 0, 1],
        ] {
            let cert = indices.into_iter().map(|i| expected[i]).collect::<Vec<_>>();
            assert!(pair()
                .certify(&serde_json::to_vec(&cert).unwrap(), &mut accepted)
                .is_err());
        }
        pair()
            .certify(&serde_json::to_vec(&expected).unwrap(), &mut accepted)
            .unwrap();
        let result = accepted
            .finish(
                canonical,
                &names(&["D5.A", "D5.B"]).into_iter().collect(),
                &Default::default(),
            )
            .unwrap();
        assert_eq!(result[0]["module"], "D5.B");
        assert_eq!(result[0]["declarations"][2]["officialDerivedOnly"], true);
        assert!(result[0]["declarations"][1]
            .get("officialDerivedOnly")
            .is_none());
        assert_eq!(
            result[1]["declarations"][0]["strict_omega"]["libraries"],
            json!(["Init", "Mathlib"])
        );
    }

    #[test]
    fn reference_allows_different_dependencies_but_keeps_statement_identity() {
        let product = vec![module("D5.A")];
        let mut other = product.clone();
        other[0]["declarations"][0]["libraries"] = json!(["Init", "Mathlib"]);
        measurement::verify(&product, &other, false).unwrap();
        other[0]["declarations"][0]["libraries"] = json!([]);
        measurement::verify(&product, &other, true).unwrap();
        assert!(measurement::verify(&product, &other, false).is_err());
        other[0]["declarations"][0]["statementTypeAddress"] =
            json!(format!("sha256:{}", "b".repeat(64)));
        assert!(measurement::verify(&product, &other, true).is_err());
        for trace in [
            json!([]),
            json!(["a.olean", "b.olean"]),
            json!(["a.olean", "1.obj"]),
            json!(["abc.ir"]),
        ] {
            assert!(stage::parts(&json!({"outputs":{"o":trace}})).is_err());
        }
        for skip in [
            json!({"Other":["Other"]}),
            json!({"D5.A":[]}),
            json!({"D5.A":["Other"]}),
            json!({"OmegaInit":["OmegaInit"]}),
        ] {
            assert!(stage::restrictions(
                &json!({"mathlibOnly":skip}),
                &names(&["D5.A", "OmegaInit"])
            )
            .is_err());
        }
    }

    fn write(file: &Path, data: impl AsRef<[u8]>) {
        fs::create_dir_all(file.parent().unwrap()).unwrap();
        fs::write(file, data).unwrap();
    }

    const PKG: &str = ".lake/packages/omegamath";
    const OMEGA: &[&str] = &[
        "strict/OmegaInit/X.lean",
        "src/OmegaBuild/Commands.lean",
        "src/OmegaBuild/Plan.lean",
        "src/OmegaChecks/Interface/Equations.lean",
        "src/OmegaChecks/InitPort/HostedBitwise.lean",
        "src/OmegaChecks/Portable/ArtifactHashes.lean",
        "src/OmegaChecks/InitPort/Hosted.lean",
        "src/OmegaChecks/InitPort/HostedProjection.lean",
        "src/OmegaChecks/InitCompiler/CompilerMarkers.lean",
        "src/OmegaChecks/Interface.lean",
    ];
    const HOST: &[&str] = &[
        "D5/N.lean",
        "D5/Raw.lean",
        "D5/Only.lean",
        "D5/Mixed.lean",
        "D5/Official.lean",
    ];

    fn fixture() -> tempfile::TempDir {
        let tmp = crate::pins::tests::fixture().unwrap();
        let r = tmp.path();
        let mut root = load(&r.join("lake-manifest.json")).unwrap();
        let mathlib = root["packages"][0].clone();
        let mut omega = mathlib.clone();
        omega["name"] = json!("omegamath");
        omega["scope"] = json!("owner");
        for file in ["lake-manifest.json", "Reg/lake-manifest.json"] {
            root = load(&r.join(file)).unwrap();
            root["version"] = json!("1.3.0");
            root["packages"].as_array_mut().unwrap().push(omega.clone());
            write(&r.join(file), root.to_string());
        }
        let local = |name: &str, path: &str| json!({"type":"path","dir":path,"name":name,"configFile":"lakefile.toml","manifestFile":"lake-manifest.json","inherited":false});
        for dir in [
            "lean-inspector",
            "lean-inspector-interface",
            "lean-inspector-reg",
        ] {
            let dir = r.join("tools").join(dir);
            let manifest = dir.join("lake-manifest.json");
            if !manifest.exists() {
                let mut packages = vec![mathlib.clone(), local("trureturing", "../..")];
                if dir.ends_with("lean-inspector") {
                    packages.push(local(
                        "leanInspectorInterface",
                        "../lean-inspector-interface",
                    ));
                }
                write(
                    &manifest,
                    json!({"packagesDir":"../../.lake/packages","packages":packages}).to_string(),
                );
            }
            write(
                &dir.join(if dir.ends_with("lean-inspector") {
                    "lakefile.lean"
                } else {
                    "lakefile.toml"
                }),
                "",
            );
            write(
                &dir.join(".lake/package-overrides.json"),
                json!({"version":"1.3.0","packages":[omega]}).to_string(),
            );
        }
        fs::create_dir_all(r.join(".config/mise/conf.d")).unwrap();
        for name in ["git", "lake"] {
            use std::os::unix::fs::PermissionsExt;
            let path = r.join("bin").join(name);
            write(&path, "mock");
            fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
        }
        for file in [
            ".lake/packages/mathlib/.git",
            ".lake/build/lean-inspector/producer/bin/reportInspector",
            "trureturing-reg-workspace",
            "trureturing-interface-inventory",
            "lean",
            "include/lean/lean.h",
        ] {
            write(&r.join(file), "prepared");
        }
        let pkg = r.join(PKG);
        for file in OMEGA.iter().copied().chain([
            ".git",
            "src/OmegaInit/X.lean",
            "src/OmegaChecks/InitPort/byte_seed.c",
            "src/OmegaChecks/InitPort/strict_byte_array.h",
            "src/OmegaChecks/InitPort/strict_nat.h",
            "checks/mathlib/lake-manifest.json",
            "lean-toolchain",
            "lake-manifest.json",
        ]) {
            write(&pkg.join(file), "input");
        }
        for file in HOST {
            write(&r.join(file), "input");
        }
        write(&r.join("lakefile.toml"), "name='trureturing'");
        write(&pkg.join("lakefile.toml"), "name='omegamath'");
        write(&pkg.join("checks/mathlib/lakefile.toml"),"name='check'\nlean_lib=[{name='OmegaInit',srcDir='../../src'},{name='OmegaMathlib',srcDir='../../src'},{name='OmegaChecks',srcDir='../../src'}]\nlean_exe=[{name='omegaAudit',srcDir='../../src'}]\n");
        tmp
    }

    #[test]
    fn reg_overlays_preserve_package_order_and_split_interface_outputs() -> Result<()> {
        use crate::frozen::layout::{Backend, Layout};
        use crate::frozen::prepare::{Interface, Prepared};

        let temp = fixture();
        let root = temp.path().canonicalize()?;
        let work = tempfile::tempdir_in(&root)?;
        let run = Mock {
            root: &root,
            fault: "",
            events: Default::default(),
        };
        let reader = Reader {
            root: &root,
            work: work.path(),
            omega: root.join(PKG),
            inspector: root.join(".lake/build/lean-inspector/producer/bin/reportInspector"),
            run: &run,
        };
        let prepared = Prepared {
            original: vec![], lean: root.join("lean"),
            interface: Some(Interface {
                source_files: Default::default(), configuration_inputs: vec![],
                library: ".lake/build/lean-inspector/reg-interface/lib/lean".into(),
                lakefile: "name='leanInspectorInterface'\nbuildDir='../../.lake/build/lean-inspector/reg-interface'".into(),
            }),
        };
        let reg = root.join("Reg");
        write(
            &reg.join("lakefile.toml"),
            "name='reg'\nbuildDir='../.lake/build/reg'",
        );
        let lock = reg.join("lake-manifest.json");
        let mut manifest = load(&lock)?;
        let row = manifest["packages"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|p| p["name"] == "leanInspectorInterface")
            .unwrap();
        *row = json!({"type":"git","name":"leanInspectorInterface","configFile":"lakefile.lean",
            "subDir":"reg-interface","rev":"c".repeat(40),"inputRev":"c".repeat(40)});
        let bytes = serde_json::to_vec(&manifest)?;
        write(&lock, &bytes);
        let mut inputs = Inputs::default();
        let build = root.join(".lake/build");
        for dir in ["reg", "lean-inspector/reg-interface"] {
            fs::create_dir_all(build.join(dir).join("lib/lean"))?;
        }
        let official = Layout::new(&reader, &prepared, &mut inputs, true, Backend::Official)?;
        assert_eq!(official.libs["Reg"], build.join("reg/lib/lean"));
        assert_eq!(
            official.libs["LeanInformationAuditInterface"],
            build.join("lean-inspector/reg-interface/lib/lean")
        );
        let reference = Layout::new(&reader, &prepared, &mut inputs, true, Backend::Reference)?;
        assert_eq!(
            reference.libs["Reg"],
            build.join("omega-reference/reg/lib/lean")
        );
        assert_eq!(
            reference.libs["LeanInformationAuditInterface"],
            build.join("omega-reference/leanInspectorInterface/lib/lean")
        );
        let cmd = reference.lake(&reader);
        let args = cmd.get_args().collect::<Vec<_>>();
        let arg = |flag: &str| args[args.iter().position(|a| a == &flag).unwrap() + 1];
        assert_eq!(arg("-d"), reg.as_os_str());
        let selected = load(Path::new(arg("--packages")))?;
        let rows = selected["packages"].as_array().unwrap();
        let mut expected = manifest["packages"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|p| p["name"] != "mathlib")
            .cloned()
            .collect::<Vec<_>>();
        for row in &mut expected {
            let path = work
                .path()
                .join(format!("reference-{}.toml", row["name"].as_str().unwrap()));
            assert!(path.is_file());
            row["configFile"] = json!(path);
        }
        assert_eq!(rows, &expected);
        assert_eq!(fs::read(lock)?, bytes);
        inputs.stable()?;
        Ok(())
    }

    struct Mock<'a> {
        root: &'a Path,
        fault: &'a str,
        events: RefCell<Vec<String>>,
    }

    impl Mock<'_> {
        fn observe(&self, event: &str) {
            self.events.borrow_mut().push(event.into());
        }
        fn paths(&self, args: &[&str]) -> (PathBuf, PathBuf, &'static str) {
            let dir = args
                .iter()
                .position(|v| *v == "-f")
                .map(|i| args[i + 1])
                .unwrap_or("");
            let pkg = self.root.join(PKG);
            if dir.contains("witness-trureturing") {
                let file = Path::new(dir).parent().unwrap().join("hosted-lake");
                (
                    self.root.join(".lake/build/omega-strict/lib/lean"),
                    file,
                    "witnesses",
                )
            } else if dir.contains("strict-trureturing") {
                (
                    self.root.join(".lake/build/omega-strict/lib/lean"),
                    pkg.join(".lake/build/omega-strict/lib/lean"),
                    "strict",
                )
            } else if dir.contains("reference-trureturing") {
                (
                    self.root.join(".lake/build/omega-reference/lib/lean"),
                    pkg.join("checks/mathlib/.lake/build/lib/lean"),
                    "reference",
                )
            } else {
                (
                    self.root.join(".lake/build/lib/lean"),
                    pkg.join(".lake/build/lib/lean"),
                    "standard",
                )
            }
        }
    }

    impl Execute for Mock<'_> {
        fn search_path(&self) -> Result<std::ffi::OsString> {
            Ok(self.root.join("bin").into_os_string())
        }

        fn invoke(&self, cmd: &mut Command, stdin: &[u8]) -> Result<Vec<u8>> {
            let cwd = cmd.get_current_dir().unwrap();
            let program = Path::new(cmd.get_program())
                .file_name()
                .unwrap()
                .to_str()
                .unwrap();
            let args = cmd
                .get_args()
                .map(|s| s.to_str().unwrap())
                .collect::<Vec<_>>();
            let env = |name: &str| {
                cmd.get_envs()
                    .find(|(k, _)| *k == name)
                    .and_then(|(_, v)| v)
                    .map(PathBuf::from)
            };
            let line = |p: &Path| p.as_os_str().as_encoded_bytes().to_vec();
            let json_bytes = |v: Value| serde_json::to_vec(&v).unwrap();
            let r = self.root;
            let pkg = r.join(PKG);
            let fault = self.fault;
            if matches!(program, "git" | "lake" | "trureturing-interface-inventory") {
                for mode in [
                    "GIT_LITERAL_PATHSPECS",
                    "GIT_GLOB_PATHSPECS",
                    "GIT_NOGLOB_PATHSPECS",
                    "GIT_ICASE_PATHSPECS",
                ] {
                    assert!(
                        cmd.get_envs()
                            .any(|(key, value)| key == mode && value.is_none()),
                        "{program} inherited {mode}"
                    );
                }
            }
            if program == "lake" {
                if args.contains(&"--no-build") {
                    assert_eq!(env("LAKE_ARTIFACT_CACHE"), Some("false".into()));
                }
                let bin =
                    env("TRURETURING_FROZEN_GIT_BIN").expect("private Git for all Lake reads");
                assert_eq!(
                    std::env::split_paths(&env("PATH").unwrap()).next(),
                    Some(bin.clone())
                );
                assert_eq!(
                    fs::read_link(bin.join("git"))?,
                    std::env::current_exe()?.canonicalize()?
                );
                assert!(!bin.join("lake").try_exists()?);
                assert_eq!(env("STRATALINT_LEAN_READER_GIT"), Some(r.join("bin/git")));
                assert!(env("GIT_INDEX_FILE").is_none());
            }
            if let Some(i) = args.iter().position(|s| *s == "--frozen-dependencies-v1") {
                let input = Path::new(args[i + 1]);
                let requested: Vec<String> = serde_json::from_slice(&fs::read(input)?)?;
                let label = input
                    .file_name()
                    .unwrap()
                    .to_str()
                    .unwrap()
                    .strip_suffix("-request.json")
                    .unwrap();
                self.observe(label);
                if label == "canonical" {
                    assert_eq!(program, "lake");
                    assert!(args.contains(&"--no-build"));
                } else {
                    assert_eq!(program, "reportInspector");
                    assert!(env("LEAN_PATH").is_some());
                }
                let rows = requested
                    .iter()
                    .map(|n| {
                        let mut m = module(n);
                        if label.starts_with("strict-") {
                            m["declarations"] = json!([row("shared", true), row("only", false)]);
                            m["declarations"][0]["statementTypeAddress"] =
                                json!(format!("sha256:{}", "b".repeat(64)));
                        }
                        if label == "standard" && fault == "skip-drift" && n == "D5.Only" {
                            m["declarations"][0]["libraries"] = json!([]);
                        }
                        if label == "reference" && fault == "reference" {
                            m["declarations"][0]["kind"] = json!("axiom");
                        }
                        m
                    })
                    .collect::<Vec<_>>();
                write(Path::new(args[i + 2]), json_bytes(json!(rows)));
                return Ok(vec![]);
            }
            let bytes = match program {
                "git" if args[0] == "rev-parse" => if fault == "revision" {
                    "b".repeat(40)
                } else {
                    "a".repeat(40)
                }
                .into_bytes(),
                "git" if args.contains(&"status") => {
                    if fault == "dirty" {
                        b"M changed".to_vec()
                    } else {
                        vec![]
                    }
                }
                "git" => {
                    assert_eq!(
                        args[..5],
                        ["ls-files", "-co", "--exclude-standard", "-z", "--"]
                    );
                    let list = if cwd == r {
                        HOST
                    } else if args.contains(&"src/OmegaInit.lean") {
                        &["src/OmegaInit/X.lean"]
                    } else {
                        OMEGA
                    };
                    format!("{}\0", list.join("\0")).into_bytes()
                }
                "mise" => line(&r.join(args[3])),
                "trureturing-reg-manifest" => {
                    let doc = json(stdin)?;
                    assert_eq!(
                        doc["reg_manifest"],
                        fs::read_to_string(r.join("Reg/lake-manifest.json"))?
                    );
                    vec![]
                }
                "trureturing-reg-workspace" => {
                    assert_eq!(args, ["check", r.to_str().unwrap()]);
                    if fault == "rejected overrides" {
                        return Err("unexpected workspace overrides".into());
                    }
                    let mut selected = json!({"omegamath":"a".repeat(40)});
                    if r.join(".config/mise/conf.d/reg-interface.toml").is_file()
                        && fault != "omitted interface"
                    {
                        selected["leanInspectorInterface"] = json!("c".repeat(40));
                    }
                    json_bytes(selected)
                }
                "trureturing-interface-inventory" => {
                    assert_eq!(args, [r.to_str().unwrap()]);
                    let view = env("TRURETURING_FROZEN_REG_VIEW").unwrap();
                    assert_eq!(view.parent(), Some(r));
                    assert_ne!(view, r.join("Reg"));
                    assert_eq!(
                        env("TRURETURING_FROZEN_REG_LAKE").unwrap(),
                        r.join("bin/lake")
                    );
                    let bin = view.join(".lake/bin");
                    assert_eq!(
                        std::env::split_paths(&env("PATH").unwrap()).next(),
                        Some(bin.clone())
                    );
                    for name in ["git", "lake"] {
                        assert_eq!(
                            fs::read_link(bin.join(name))?,
                            std::env::current_exe()?.canonicalize()?
                        );
                    }
                    assert_eq!(
                        load(&view.join("lake-manifest.json"))?["packagesDir"],
                        ".lake/packages"
                    );
                    assert_eq!(view.join(PKG).canonicalize()?, pkg);
                    assert!(!view.join(".lake/config/installed").exists());
                    write(&view.join(".lake/config/installed"), "private");
                    write(
                        &view.join(".lake/package-overrides.json"),
                        "private override",
                    );
                    self.observe("interface");
                    json_bytes(
                        json!({"revision":if fault=="crossed interface" {"d"} else {"c"}.repeat(40)}),
                    )
                }
                "lean" if args[0] == "--deps-json" => {
                    assert_eq!(args, ["--deps-json", "--stdin"]);
                    let rows = std::str::from_utf8(stdin)?
                        .lines()
                        .map(|src| {
                            let deps: &[&str] =
                                match Path::new(src).file_stem().unwrap().to_str().unwrap() {
                                    "Raw" => &["OmegaInit.X"],
                                    "Mixed" => &["D5.Raw", "Mathlib"],
                                    "Only" | "Official" => &["OmegaBuild.Commands", "Mathlib"],
                                    _ => &[],
                                };
                            let headers =
                                deps.iter().map(|d| json!({"module":d})).collect::<Vec<_>>();
                            json!({"errors":[],"result":{"imports":headers}})
                        })
                        .collect::<Vec<_>>();
                    json_bytes(json!({"imports":rows}))
                }
                "lean" if args[0] == "--print-prefix" => line(r),
                "lean" if args[0] == "--print-libdir" => line(&r.join("sys")),
                "lean" if args[0] == "--run" => {
                    let dirs = std::str::from_utf8(stdin)?.lines().collect::<Vec<_>>();
                    if fault == "hash" {
                        b"bad\n".to_vec()
                    } else {
                        "ab\n".repeat(dirs.len()).into_bytes()
                    }
                }
                "leanc" => {
                    write(Path::new(args.last().unwrap()), "seed");
                    vec![]
                }
                "lake" if args.contains(&"--no-build") => {
                    assert!(args.contains(&"--no-cache"));
                    if args.contains(&"build") {
                        // Lean 4.35 rejects exportInfo as an internal build target.
                        let build = args.iter().position(|v| *v == "build").unwrap();
                        assert_eq!(args[build + 1], "@leanInspector/reportInspector");
                        let request: Vec<String> =
                            serde_json::from_slice(&fs::read(r.join("request"))?)?;
                        let expected = request
                            .iter()
                            .map(|n| format!("+{n}:importArts"))
                            .collect::<Vec<_>>();
                        assert_eq!(&args[build + 2..], expected);
                        if fault == "unprepared" {
                            return Err("missing Inspector".into());
                        }
                        vec![]
                    } else {
                        assert_eq!(args.last().unwrap(), &"LEAN");
                        line(&r.join("lean"))
                    }
                }
                "lake" if args.last() == Some(&"LEAN_PATH") => {
                    let (host, omega, _) = self.paths(&args);
                    let mut paths = vec![
                        host,
                        omega,
                        r.join(".lake/packages/mathlib/.lake/build/lib/lean"),
                        r.join("sys"),
                    ];
                    if fault == "path" {
                        paths.push(r.join("sys"));
                    }
                    std::env::join_paths(paths)?.as_encoded_bytes().to_vec()
                }
                "lake" if args.contains(&"query") => {
                    let (host, omega, label) = self.paths(&args);
                    self.observe(&format!("stage-{label}"));
                    let mut paths = Vec::new();
                    for pair in
                        args[args.iter().position(|s| *s == "query").unwrap() + 1..].chunks_exact(2)
                    {
                        let name = pair[0]
                            .strip_prefix('+')
                            .unwrap()
                            .strip_suffix(":lean")
                            .unwrap();
                        assert_eq!(pair[1], format!("+{name}:olean"));
                        let relative = PathBuf::from(name.replace('.', "/"));
                        let src = if name.starts_with("D5.") {
                            r.to_owned()
                        } else if label == "strict" && basis(name) {
                            pkg.join("strict")
                        } else {
                            pkg.join("src")
                        };
                        let lib = if name.starts_with("D5.") {
                            &host
                        } else {
                            &omega
                        };
                        let out = lib.join(relative.with_extension("olean"));
                        write(&out, b"compiler");
                        write(
                            &lib.join(relative.with_extension("trace")),
                            br#"{"outputs":{"o":["ab.olean"]}}"#,
                        );
                        paths.push(src.join(relative.with_extension("lean")));
                        paths.push(out);
                    }
                    if fault == "cross" {
                        paths.swap(0, 1);
                    }
                    paths
                        .iter()
                        .map(|p| p.to_str().unwrap())
                        .collect::<Vec<_>>()
                        .join("\n")
                        .into_bytes()
                }
                "lake" if args.contains(&"build") || args.contains(&"--run") => vec![],
                "omegaBackendPlan" => json_bytes(json!({"mathlibOnly":{"D5.Only":["D5.Only"]}})),
                "omegaAudit" => {
                    self.observe(args[0]);
                    assert!(args.contains(&"--basis"));
                    let input = env("OMEGA_FROZEN_INVENTORY").unwrap();
                    let inv = load(&input)?;
                    let mut cert = Vec::new();
                    for row in inv.as_array().unwrap() {
                        assert_eq!(row["strictOnly"], json!(["only"]));
                        for k in row["officialOnly"].as_array().unwrap() {
                            cert.push(json!([row["moduleName"], k]));
                        }
                    }
                    if fault == "late" {
                        write(&r.join("D5/Raw.lean"), "changed");
                    }
                    if fault == "replaced-inspector" {
                        let inspector =
                            r.join(".lake/build/lean-inspector/producer/bin/reportInspector");
                        let other = inspector.with_extension("replacement");
                        fs::copy(&inspector, &other)?;
                        fs::rename(other, inspector)?;
                    }
                    if fault == "snapshot" {
                        write(
                            &input.parent().unwrap().join("standard/extra"),
                            "unexpected",
                        );
                    }
                    if fault == "cert" {
                        cert.reverse();
                    }
                    if fault == "child" {
                        return Err("interrupted audit".into());
                    }
                    if fault != "missing" {
                        write(
                            &env("OMEGA_FROZEN_CERTIFICATE").unwrap(),
                            json_bytes(json!(cert)),
                        );
                    }
                    vec![]
                }
                _ => panic!("unexpected command: {cmd:?}"),
            };
            Ok(bytes)
        }
    }

    #[test]
    fn guarded_transaction_covers_three_lanes_and_preserves_prior_output() {
        let tmp = fixture();
        let root = tmp.path().canonicalize().unwrap();
        let req = root.join("request");
        let out = root.join("response");
        write(
            &req,
            json!(["D5.N", "D5.Only", "D5.Raw", "D5.Official", "D5.Mixed"]).to_string(),
        );
        let run = |fault: &str| {
            let mock = Mock {
                root: &root,
                fault,
                events: Default::default(),
            };
            let result = transaction(&root, &req, &out, &mock);
            (result, mock.events.into_inner())
        };
        write(&out, "prior");
        assert!(run("").0.is_err());
        assert_eq!(fs::read(&out).unwrap(), b"prior");
        fs::remove_file(&out).unwrap();
        for fault in [
            "dirty",
            "revision",
            "unprepared",
            "path",
            "hash",
            "cross",
            "skip-drift",
            "reference",
            "missing",
            "cert",
            "child",
            "late",
            "replaced-inspector",
            "snapshot",
        ] {
            let (result, events) = run(fault);
            assert!(result.is_err(), "{fault}: {events:?}");
            assert!(!out.exists());
            if fault == "replaced-inspector" {
                assert!(result
                    .unwrap_err()
                    .to_string()
                    .ends_with("/reportInspector"));
            }
            if matches!(fault, "unprepared" | "dirty" | "revision") {
                assert!(events.is_empty());
            }
            if fault == "path" {
                assert_eq!(
                    events,
                    ["canonical"],
                    "invalid search path must not build any modules"
                );
            }
            if fault == "late" {
                write(&root.join("D5/Raw.lean"), "input");
            }
        }
        let (res, events) = run("");
        res.unwrap();
        assert_eq!(
            events,
            [
                "canonical",
                "stage-standard",
                "stage-strict",
                "stage-witnesses",
                "stage-reference",
                "standard",
                "reference",
                "strict-0",
                "--consumer",
                "strict-1",
                "--consumer",
                "strict-2",
                "--hosted-consumer"
            ]
        );
        let rows = load(&out).unwrap();
        assert_eq!(rows[0]["module"], "D5.N");
        assert_eq!(rows[0]["strictEligible"], false);
        assert_eq!(rows[1]["mathlibOnly"], json!(["D5.Only"]));
        for i in 2..5 {
            assert_eq!(rows[i]["strictEligible"], true);
            assert_eq!(
                rows[i]["declarations"][0]["strict_omega"]["statement_type_address"],
                format!("sha256:{}", "b".repeat(64))
            );
        }
        fs::remove_file(&out).unwrap();
        write(&req, br#"["D5.N"]"#);
        let (res, events) = run("");
        res.unwrap();
        assert_eq!(events, ["canonical"]);
        assert_eq!(load(&out).unwrap()[0]["strictEligible"], false);
    }

    #[test]
    fn mixed_read_accepts_an_aliased_output_parent_but_rejects_linked_products() -> Result<()> {
        use std::os::unix::fs::symlink;
        let tmp = fixture();
        let root = tmp.path().canonicalize()?;
        let request = root.join("request");
        write(&request, br#"["D5.Mixed","D5.Only"]"#);
        let parent = root.join("physical");
        fs::create_dir(&parent)?;
        symlink(&parent, root.join("alias"))?;
        let output = root.join("alias/response");
        let mock = Mock {
            root: &root,
            fault: "",
            events: Default::default(),
        };
        transaction(&root, &request, &output, &mock)?;
        let response = parent.join("response");
        assert_eq!(load(&response)?[0]["strictEligible"], true);
        assert_eq!(fs::read_dir(&parent)?.count(), 1);
        fs::remove_file(response)?;

        let product = root
            .join(PKG)
            .join(".lake/build/omega-strict/lib/lean/OmegaInit/X.olean");
        let other = product.with_extension("other");
        fs::rename(&product, &other)?;
        symlink(&other, &product)?;
        let err = transaction(&root, &request, &output, &mock).unwrap_err();
        assert_eq!(
            err.to_string(),
            "wrong source, crossed or shadowed artifact: OmegaInit.X"
        );
        assert_eq!(fs::read_dir(&parent)?.count(), 0);
        Ok(())
    }

    #[test]
    fn guarded_reader_and_writer_exclude_each_other_across_homes() -> Result<()> {
        use crate::workspace::native::shared_guard;
        use std::env;
        use std::fs::File;
        use std::os::unix::net::UnixDatagram;
        const ROLE: &str = "FROZEN_TEST_ROLE";
        let exe = env::current_exe()?;
        let child = |role: &str, root: &Path| {
            let mut cmd = clean(root, &exe);
            cmd.args([
            "--exact",
            "frozen::tests::controls::guarded_reader_and_writer_exclude_each_other_across_homes",
            "--nocapture",
        ])
        .env(ROLE, role);
            cmd
        };
        match env::var(ROLE).as_deref() {
            Ok("descendant") => {
                let root = env::current_dir()?;
                assert!(crate::public_build::checked_checkout(&root).is_err());
                let (_, guard) = shared_guard(&root)?;
                assert!(matches!(
                    guard.try_lock(),
                    Err(fs::TryLockError::WouldBlock)
                ));
                // The mock's entire process group must have stopped when the launcher returns.
                UnixDatagram::unbound()?.send_to(b"ready", "interrupt")?;
                std::thread::sleep(std::time::Duration::from_secs(5));
                panic!("descendant outlived the cancelled read")
            }
            Ok("leader") => {
                let mut child = child("descendant", &env::current_dir()?).spawn()?;
                return Err(format!("unexpected descendant exit: {}", child.wait()?).into());
            }
            Ok("check") => {
                let root = env::current_dir()?;
                assert!(crate::public_build::checked_checkout(&root).is_err());
                assert!(Guards::acquire(&root).is_err());
                return Ok(());
            }
            Ok("launcher") => {
                let root = env::current_dir()?;
                let guards = Guards::acquire(&root)?;
                let signals = crate::interrupt::start(crate::interrupt::record)?;
                let mut mock = child("leader", &root);
                let ready = UnixDatagram::bind("interrupt")?;
                ready.set_read_timeout(Some(std::time::Duration::from_secs(10)))?;
                let sender = std::thread::spawn(move || {
                    let mut message = [0; 5];
                    ready.recv(&mut message).unwrap();
                    assert_eq!(&message, b"ready");
                    rustix::process::kill_process(
                        rustix::process::getpid(),
                        rustix::process::Signal::TERM,
                    )
                    .unwrap();
                });
                let result = guards.invoke(&mut mock, &[]);
                sender.join().unwrap();
                assert!(result.is_err());
                assert_eq!(signals.finish(), Some(143));
                return Ok(());
            }
            _ => {}
        }
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().canonicalize()?;
        let other = tempfile::tempdir()?;
        let _unrelated = Guards::acquire(other.path())?;
        let guards = Guards::acquire(&root)?;
        for home in [&root as &Path, other.path()] {
            guards.invoke(child("check", &root).env("HOME", home), &[])?;
        }
        drop(guards);
        let writer = crate::public_build::checked_checkout(&root)?;
        assert!(Guards::acquire(&root).is_err());
        drop(writer);
        let result = child("launcher", &root).output()?;
        assert!(result.status.success(), "{result:?}");
        let _retry = Guards::acquire(&root)?;
        assert!(File::open(root.join("build/tools-releases/install.lock"))?
            .try_lock()
            .is_err());
        Ok(())
    }

    #[test]
    fn private_reg_view_blocks_both_spellings_of_lean_configuration() -> Result<()> {
        use std::os::unix::fs::symlink;
        let fixture = fixture();
        let root = fixture.path().canonicalize()?;
        let inspector = root.join("tools/lean-inspector");
        let original = inspector.join("installed.lean");
        fs::rename(inspector.join("lakefile.lean"), &original)?;
        symlink("installed.lean", inspector.join("lakefile.lean"))?;
        let cache = root.join("tools/lean-inspector-reg/.lake/config/1");
        write(&cache.join("installed.olean"), "old object");
        write(&cache.join("installed.olean.trace"), "old trace");
        let view = crate::frozen::prepare::view(&root)?;
        let config = view.path().join(".lake/config");
        for index in ["0", "1"] {
            let dir = config.join(index);
            for name in ["lakefile", "installed"] {
                assert!(dir.join(format!("{name}.olean.lock")).is_dir());
                let trace = dir.join(format!("{name}.olean.trace"));
                if name == "installed" && index == "1" {
                    assert_eq!(fs::read(&trace)?, b"old trace");
                    assert_eq!(fs::read(dir.join("installed.olean"))?, b"old object");
                } else {
                    assert!(trace.is_dir());
                }
            }
        }
        drop(view);
        assert_eq!(fs::read_dir(&cache)?.count(), 2);
        assert_eq!(fs::read(cache.join("installed.olean.trace"))?, b"old trace");
        Ok(())
    }

    #[test]
    fn interface_inventory_only_accepts_the_path_query() {
        use crate::frozen::inventory::interface_script;
        let query: &[&[u8]] = &[
            b"script",
            b"run",
            b"leanInspectorInterface/interfacePaths",
            b"Example",
        ];
        assert!(interface_script(query));
        assert!(interface_script(&query[..3]));
        assert!(!interface_script(&query[..2]));
        assert!(!interface_script(&[b"build", b"run", query[2]]));
        assert!(!interface_script(&[b"script", b"run", b"other"]));
    }

    #[test]
    fn frozen_read_accepts_the_workspace_owners_git_interface() -> Result<()> {
        let fixture = fixture();
        let root = fixture.path().canonicalize()?;
        let request = root.join("request");
        let output = root.join("response");
        write(&request, br#"["D5.N"]"#);
        write(
            &root.join(".config/mise/conf.d/reg-interface.toml"),
            "registered",
        );
        write(&root.join("trureturing-reg-manifest"), "prepared");
        write(&root.join("Reg/.lake/config/installed"), "canonical");
        write(&root.join("Reg/.lake/package-overrides.json"), "{}");
        let lock = root.join("Reg/lake-manifest.json");
        let mut reg = load(&lock)?;
        let interface = reg["packages"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|row| row["name"] == "leanInspectorInterface")
            .unwrap();
        *interface = json!({"name":"leanInspectorInterface","type":"git",
            "url":"https://example.invalid/interface","subDir":"reg-interface",
            "rev":"c".repeat(40),"inputRev":"c".repeat(40),"manifestFile":"lake-manifest.json",
            "configFile":"lakefile.lean","scope":"","inherited":false});
        let mut inherited = interface.clone();
        inherited["inherited"] = json!(true);
        write(&lock, reg.to_string());
        for workspace in ["lean-inspector", "lean-inspector-reg"] {
            let path = root
                .join("tools")
                .join(workspace)
                .join(".lake/package-overrides.json");
            let mut data = load(&path)?;
            data["packages"]
                .as_array_mut()
                .unwrap()
                .push(inherited.clone());
            write(&path, data.to_string());
        }
        let run = |fault: &str| {
            let mock = Mock {
                root: &root,
                fault,
                events: Default::default(),
            };
            let result = transaction(&root, &request, &output, &mock);
            (result, mock.events.into_inner())
        };
        let (result, events) = run("");
        result?;
        assert_eq!(events, ["interface", "canonical"]);
        assert_eq!(
            fs::read(root.join("Reg/.lake/config/installed"))?,
            b"canonical"
        );
        assert_eq!(
            fs::read(root.join("Reg/.lake/package-overrides.json"))?,
            b"{}"
        );
        assert!(!fs::read_dir(&root)?.any(|entry| entry
            .unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".frozen-interface-")));
        fs::remove_file(&output)?;
        for fault in [
            "rejected overrides",
            "crossed interface",
            "omitted interface",
        ] {
            let (result, events) = run(fault);
            assert!(result.is_err(), "{fault}");
            assert!(
                !events.contains(&"canonical".to_owned()) && !output.exists(),
                "{fault}"
            );
        }
        Ok(())
    }

    #[test]
    fn reject_crossed_installed_omega_before_canonical_execution() -> Result<()> {
        let fixture = fixture();
        let root = fixture.path().canonicalize()?;
        let request = root.join("request");
        let output = root.join("response");
        write(&request, br#"["D5.N"]"#);
        let mock = Mock {
            root: &root,
            fault: "",
            events: Default::default(),
        };
        for workspace in [
            "lean-inspector",
            "lean-inspector-reg",
            "lean-inspector-interface",
        ] {
            let path = root
                .join("tools")
                .join(workspace)
                .join(".lake/package-overrides.json");
            let old = fs::read(&path)?;
            let mut wrong = json(&old)?;
            wrong["packages"][0]["rev"] = json!("b".repeat(40));
            let crossed = serde_json::to_vec(&wrong)?;
            write(&path, &crossed);
            let err = transaction(&root, &request, &output, &mock).unwrap_err();
            assert!(
                err.to_string()
                    .contains(&format!("Invalid tools/{workspace}/")),
                "{err}"
            );
            assert_eq!(fs::read(&path)?, crossed);
            assert!(!output.exists() && mock.events.borrow().is_empty());
            write(&path, old);
        }
        transaction(&root, &request, &output, &mock)?;
        assert_eq!(mock.events.into_inner(), ["canonical"]);
        Ok(())
    }
}
