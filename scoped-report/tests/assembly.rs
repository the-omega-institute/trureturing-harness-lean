use serde_json::json;
use std::{
    fs,
    io::Write,
    process::{Command, Stdio},
};

#[test]
fn only_the_requested_rows_can_replace_the_report() {
    let work = tempfile::tempdir().unwrap();
    let request = work.path().join("request.json");
    let output = work.path().join("report.json");
    let a = json!({"module":"A","source_path":"A.lean","source_sha256":"sha256:a","imports":[]});
    let b = json!({"module":"B","source_path":"B.lean","source_sha256":"sha256:b","imports":["A"]});
    fs::write(&request, json!([a, b]).to_string()).unwrap();
    let run = |rows: &[serde_json::Value]| {
        let mut process = Command::new(env!("CARGO_BIN_EXE_trureturing-scoped-report"))
            .args([&request, &output])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        let mut stdin = process.stdin.take().unwrap();
        for row in rows {
            writeln!(stdin, "{row}").unwrap();
        }
        drop(stdin);
        process.wait().unwrap().code().unwrap()
    };
    assert_eq!(run(&[a.clone(), b.clone()]), 0);
    let good = fs::read(&output).unwrap();
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&good).unwrap()["modules"],
        json!([a, b])
    );
    let mut wrong = b.clone();
    wrong["source_sha256"] = json!("sha256:stale");
    let mut imports = b.clone();
    imports["imports"] = json!([]);
    for rows in [
        vec![a.clone()],
        vec![a.clone(), a.clone()],
        vec![b.clone(), a.clone()],
        vec![a.clone(), wrong],
        vec![a.clone(), imports],
        vec![a.clone(), b.clone(), b],
    ] {
        assert_eq!(run(&rows), 2);
        assert_eq!(fs::read(&output).unwrap(), good);
    }
}

#[test]
fn emission_accepts_only_matching_rows_and_requires_the_complete_sequence() {
    let a = json!({"module":"A","source_path":"A.lean","source_sha256":"sha256:a","imports":[]});
    let b = json!({"module":"B","source_path":"B.lean","source_sha256":"sha256:b","imports":["A"]});
    let verify = |rows: &[serde_json::Value], accepted: usize, code: i32| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-scoped-report"))
            .arg("--verify-identities")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        writeln!(input, "{}", json!([a, b])).unwrap();
        for row in rows {
            writeln!(input, "{row}").unwrap();
        }
        drop(input);
        let output = child.wait_with_output().unwrap();
        assert_eq!(output.status.code(), Some(code));
        assert_eq!(output.stdout, "accepted\n".repeat(accepted).as_bytes());
    };
    verify(&[a.clone(), b.clone()], 2, 0);
    verify(&[], 0, 2);
    verify(std::slice::from_ref(&b), 1, 2);
    verify(&[a.clone(), a.clone()], 1, 2);
    verify(&[b.clone(), a.clone()], 1, 2);
    for (key, value) in [
        ("module", json!("C")),
        ("source_path", json!("C.lean")),
        ("source_sha256", json!("sha256:other")),
        ("imports", json!(["C"])),
    ] {
        let mut changed = b.clone();
        changed[key] = value;
        verify(&[a.clone(), changed], 1, 2);
    }
}

#[test]
fn protected_emission_checks_every_selected_digest_and_requires_root_material() {
    let inherited =
        json!({"module":"A","source_path":"A.lean","source_sha256":"sha256:a","imports":[]});
    let root =
        json!({"module":"B","source_path":"B.lean","source_sha256":"sha256:b","imports":["A"]});
    let fresh =
        json!({"module":"C","source_path":"C.lean","source_sha256":"sha256:c","imports":[]});
    let header = json!({
        "identities":[inherited, root, fresh], "roots":["B"],
        "trusted_rows":{"A":"inherited-digest","B":"root-digest","Outside":"another-selected-digest"}
    });
    let rows = [
        json!({"identity":inherited,"digest":"inherited-digest","missing_material":true}),
        json!({"identity":root,"digest":"root-digest","missing_material":false}),
        json!({"identity":fresh,"digest":"fresh-digest","missing_material":false}),
    ];
    let verify = |header: &serde_json::Value, rows: &[serde_json::Value]| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-scoped-report"))
            .arg("--verify-protected-identities")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        writeln!(input, "{header}").unwrap();
        for row in rows {
            writeln!(input, "{row}").unwrap();
        }
        drop(input);
        child.wait_with_output().unwrap()
    };
    let good = verify(&header, &rows);
    assert_eq!(good.status.code(), Some(0));
    assert_eq!(good.stdout, b"digest\ndigest\nfull\n");
    for (index, field, value) in [
        (0, "digest", json!("forged-inherited")),
        (1, "digest", json!("forged-root")),
        (1, "missing_material", json!(true)),
        (2, "missing_material", json!(true)),
        (2, "identity", inherited),
    ] {
        let mut bad = rows.clone();
        bad[index][field] = value;
        assert_eq!(verify(&header, &bad).status.code(), Some(2));
    }
    assert_eq!(verify(&header, &rows[..2]).status.code(), Some(2));
    let mut no_match = header.clone();
    no_match["trusted_rows"] = json!({"Outside":"another-selected-digest"});
    assert_eq!(verify(&no_match, &rows).status.code(), Some(2));
    let mut complete = rows.clone();
    complete[0]["missing_material"] = json!(false);
    let checked = verify(&no_match, &complete);
    assert_eq!(checked.status.code(), Some(0));
    assert_eq!(checked.stdout, b"full\nfull\nfull\n");
}

#[test]
fn preparation_selects_explicit_roots_external_utilities_and_runtime_modules() {
    let run = |scope: &serde_json::Value| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-scoped-report"))
            .arg("--preparation-targets")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        serde_json::to_writer(child.stdin.take().unwrap(), scope).unwrap();
        child.wait_with_output().unwrap()
    };
    let mut scope = json!({
        "roots":["D5.B", "D5.A"],
        "dependencies":[
            {"module":"D5.A","imports":["D5.B","D5.C"]},
            {"module":"D5.B","imports":[]},
            {"module":"D5.C","imports":[]},
            {"module":"D5.Utility","imports":["D5.B"]}
        ]
    });
    let check = |scope: &serde_json::Value, expected: &[&str]| {
        let output = run(scope);
        assert!(output.status.success());
        assert_eq!(
            serde_json::from_slice::<Vec<String>>(&output.stdout).unwrap(),
            expected
        );
    };
    check(&scope, &["+D5.A", "+D5.B", "+D5.Utility"]);
    for contract in ["Catalog", "Registration"] {
        let mut typed = scope.clone();
        let name = format!("LeanInformationAuditInterface.Contract.{contract}");
        typed["dependencies"]
            .as_array_mut()
            .unwrap()
            .push(json!({"module":name,"imports":[]}));
        typed["dependencies"][0]["imports"]
            .as_array_mut()
            .unwrap()
            .push(json!(name));
        check(
            &typed,
            &[
                "+D5.A",
                "+D5.B",
                "+D5.Utility",
                "+LeanInformationAudit.TemplateEnrollment",
            ],
        );
    }
    for invalid in [json!([]), json!(["Outside"])] {
        scope["roots"] = invalid;
        let output = run(&scope);
        assert_eq!(output.status.code(), Some(2));
        assert!(output.stdout.is_empty());
    }
}

#[test]
fn plans_report_batches_without_separating_documents_from_their_roots() {
    let plan = |limit: &str, scope: serde_json::Value| {
        let mut process = Command::new(env!("CARGO_BIN_EXE_trureturing-scoped-report"))
            .args(["--report-batches", limit])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        serde_json::to_writer(process.stdin.take().unwrap(), &scope).unwrap();
        let output = process.wait_with_output().unwrap();
        assert!(output.status.success());
        serde_json::from_slice::<serde_json::Value>(&output.stdout).unwrap()
    };
    assert_eq!(plan("0", json!({"targets":[]})), json!([]));
    let scope = json!({
        "targets":["Z","B","A","Z"],
        "paths":["second","first"],
        "definitions":{"second":["B","Z"],"first":["A","B","B"]}
    });
    assert_eq!(
        plan("8", scope.clone()),
        json!([[["Z", "B", "A", "Z"], ["second", "first"]]])
    );
    assert_eq!(
        plan("6", scope.clone()),
        json!([[["A", "B", "Z"], ["first", "second"]]])
    );
    assert_eq!(
        plan("1", scope),
        json!([[["A", "B"], ["first"]], [["B", "Z"], ["second"]]])
    );
    let standalone = json!({
        "targets":["Z","B","é"],"paths":["doc"],"definitions":{"doc":["é","B"]}
    });
    assert_eq!(
        plan("4", standalone),
        json!([[["B", "é"], ["doc"]], [["Z"], []]])
    );
}
