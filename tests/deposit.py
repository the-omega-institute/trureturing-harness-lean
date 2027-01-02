"""Exercise deposit orchestration with the native ledger and mocked command boundaries."""
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
import zipfile

PROGRAM = Path(sys.argv.pop(1)).resolve()
MODULE = "D5/S0/Example"
HEADER = (f"/- GID: {MODULE}\n   generality: G\n   mirror-B: B\n   mirror-E: E\n"
          "   anchors: []\n   digest: example -/\n")
GID = MODULE + ".result"
BASE = "0123456789abcdef0123456789abcdef01234567"
# Native record observations and the corresponding membership exit codes.
QUERY_CASES = "missing:1 valid:0 unterminated:2 malformed:2 symlink:2"


class DepositFixture(unittest.TestCase):
    def test_inventory_frozen_keeps_index_modes_and_untracked_overrides(self):
        with tempfile.TemporaryDirectory() as temp:
            repo = Path(temp)

            def git(*args, data=None):
                return subprocess.run(["git", *args], cwd=repo, input=data, check=True,
                                      text=True, capture_output=True).stdout.strip()

            git("init", "-q")
            (repo / "tracked").write_text("old")
            (repo / "absent").write_text("absent")
            (repo / "alias").symlink_to("tracked")
            git("add", "tracked", "absent", "alias")
            git("update-index", "--chmod=+x", "tracked")
            (repo / "absent").unlink()
            (repo / ".gitignore").write_text("ignored/\n")
            (repo / "ignored").mkdir()
            (repo / "ignored/body").write_text("x")
            (repo / "new body").write_bytes(b"\xff")
            installed = self.root / "snapshot-reader"
            shutil.copy2(PROGRAM, installed)
            checker = installed.with_name("trureturing-ci-check")
            checker.write_text('#!/bin/sh\n[ "$1" = filemap-snapshot-links ] || exit 3\ncat > "$0.json"\n')
            checker.chmod(0o700)
            call = [installed, "inventory-frozen"]
            result = subprocess.run(call, cwd=repo, capture_output=True, check=True)
            captured = json.loads(checker.with_name(checker.name + ".json").read_text())
            self.assertEqual(captured["links"], [["alias", "tracked"]])
            self.assertEqual(set(captured["regular"]), {".gitignore", "tracked", "new body"})
            checker.write_text("#!/bin/sh\ncat >/dev/null\nexit 2\n")
            rejected = subprocess.run(call, cwd=repo, capture_output=True)
            self.assertEqual((rejected.returncode, rejected.stdout), (2, b""))
            self.assertIn(b"FILEMAP link validation failed", rejected.stderr)
            files = {entry["path"]: entry for entry in json.loads(result.stdout)}
            self.assertEqual({key: entry["index"] for key, entry in files.items()},
                             {"tracked": "100755", "alias": "120000", "absent": "100644",
                              ".gitignore": None, "new body": None})
            self.assertIsNone(files["absent"]["mode"])
            self.assertIsNone(files["new body"]["body"])
            self.assertEqual(files["alias"]["mode"], "120000")
            self.assertEqual(base64.b64decode(files["alias"]["body"]), b"tracked")
            oid = git("rev-parse", ":tracked")
            git("update-index", "--index-info", data=f"100644 {oid} 2\tconflict\n")
            bad = subprocess.run(call, cwd=repo, capture_output=True)
            self.assertEqual((bad.returncode, bad.stdout), (2, b""))
            self.assertIn(b"unsupported index entry: conflict", bad.stderr)

    def test_frozen_snapshot_reads_only_declared_bodies_and_rejects_linked_ancestors(self):
        with tempfile.TemporaryDirectory() as temp:
            repo = Path(temp)
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            keep = ["tools/lean-inspector-interface/M.lean", "Meta/FILEMAP.toml",
                    "Meta/FILEMAP.part.a2.toml", "Golden/Frozen/state/A.json",
                    "lean-report-inputs.json", "D5/X_Assumptions/REGISTRY.md"]
            skip = ["Meta/FILEMAP.A.toml", "Meta/FILEMAP..toml", "D5/A.lean", "other.txt"]
            for name in keep + skip:
                path = repo / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"\xff" + name.encode())
            subprocess.run(["git", "add", "."], cwd=repo, check=True)
            for verb in ["inventory-frozen", "inventory-frozen-all"]:
                rows = json.loads(subprocess.check_output([PROGRAM, verb], cwd=repo))
                bodies = {row["path"]: base64.b64decode(row["body"]) for row in rows if row["body"] is not None}
                expect = keep + (["D5/A.lean"] if verb.endswith("-all") else [])
                self.assertEqual(bodies, {name: (repo / name).read_bytes() for name in expect})
            (repo / "D5").rename(repo / "old")
            (repo / "D5").symlink_to("old", target_is_directory=True)
            bad = subprocess.run([PROGRAM, "inventory-frozen"], cwd=repo, capture_output=True)
            self.assertEqual((bad.returncode, bad.stdout), (2, b""))
            self.assertIn(b"invalid ancestor", bad.stderr)

    def test_frozen_scope_follows_sources_and_omits_unreachable_bodies(self):
        (self.root / "D5").mkdir(exist_ok=True)
        (self.root / "Reg").mkdir(exist_ok=True)
        a, b, extra = "D5/A.lean", "Reg/B.lean", "D5/Other.lean"
        interface = "tools/lean-inspector-interface/C.lean"
        (self.root / a).write_text("module\n/- import D5.Other -/\npublic meta import all Reg.B\nimport Mathlib\n")
        (self.root / b).write_text("import C\n")
        (self.root / extra).write_bytes(b"\xff")
        declaration = dict(include=[dict(pattern="tools/lean-inspector-interface/**/*.lean", optional=False),
                                    dict(pattern=interface, optional=False),
                                    dict(pattern="tools/lean-inspector/**/*.lean", optional=True)],
                           exclude=["**/.lake/**"])
        inventory = dict(paths=[a, b, extra, interface, "tools/lean-inspector-interface/.lake/Bad.lean"],
                         targets=[a, a], manifest=json.dumps(dict(dependency_sources=declaration)),
                         unavailable=[], supplied={interface: "import D5.A\n"})

        def select(error=None, **changes):
            result = subprocess.run([PROGRAM, "scope-frozen"], cwd=self.root, input=json.dumps(inventory | changes),
                                    text=True, capture_output=True)
            if error is None:
                self.assertEqual(result.returncode, 0, result.stderr)
                return json.loads(result.stdout)
            self.assertEqual((result.returncode, result.stdout), (2, ""))
            self.assertIn(error, result.stderr)

        expected = dict(paths=[a, b], targets=[a], dependencies=[interface],
                        loaded={p: (self.root / p).read_text() for p in (a, b)})
        self.assertEqual(select(), expected)
        select("targets must be nonempty", targets=[])
        select("not a report module", targets=[interface])
        select("outside the selected", supplied={"D5/Unknown.lean": ""})
        select("missing module Reg.B", paths=[a, interface])
        select("source bytes are unavailable", targets=[extra])
        select("invalid Lean source path", paths=[a, interface, "D5/../escape.lean"])
        select("unknown field", report={"targets": [extra]})
        (self.root / b).unlink()
        (self.root / b).symlink_to(self.root / a)
        select("source bytes are unavailable")
        (self.root / "Reg").rename(self.root / "old-reg")
        (self.root / "Reg").symlink_to(self.root / "D5", target_is_directory=True)
        (self.root / "D5/B.lean").write_text("")
        select("source bytes are unavailable")

    def test_frozen_dependencies_are_selected_from_the_entire_snapshot(self):
        root, source = "D5/A.lean", "Pkg/B.lean"
        request = dict(paths=[root, source, "Pkg/readme.md"], targets=[root],
                       unavailable=[], supplied={root: "import Pkg.B\n", source: "import Reg.Missing\n"})

        def select(manifest, error=None, **changes):
            call = request | changes | dict(manifest=manifest)
            result = subprocess.run([PROGRAM, "scope-frozen"], cwd=self.root, input=json.dumps(call),
                                    text=True, capture_output=True)
            if error:
                self.assertEqual((result.returncode, result.stdout), (2, ""), result)
                self.assertIn(error, result.stderr)
            else:
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(json.loads(result.stdout)["dependencies"], [])

        def register(pattern, exclude=(), optional=False):
            return json.dumps(dict(dependency_sources=dict(include=[dict(pattern=pattern, optional=optional)],
                                                            exclude=exclude)))

        select(None)
        select('{"other": 42}')
        select(register("pkg/*.lean", optional=True))
        select(register("Pkg/*.lean"), "missing module Reg.Missing")
        select(register("Pkg/*", optional=True), "readable Lean source: Pkg/readme.md")
        select(register(source), "readable Lean source: Pkg/B.lean", unavailable=[source])
        select(register(source, ["**/B.lean"]), "registration has no files")
        select(register("Pkg/../*.lean", optional=True), "unsafe")
        select(register("Missing", ["?"], optional=True), "unsafe")
        for bad in ('null', '[]', '{"dependency_sources":null}', '{"dependency_sources":[[],[]]}',
                    '{"dependency_sources":{"include":[["Pkg/*",true]],"exclude":[]}}',
                    '{"dependency_sources":{"include":[],"exclude":[],"other":true}}',
                    '{"dependency_sources":{"include":[],"include":[],"exclude":[]}}',
                    '{"dependency_sources":{"include":[],"exclude":[]},"dependency_sources":{}}',
                    '{"dependency_sources":{"include":[{"pattern":"Pkg/*"}],"exclude":[]}}'):
            with self.subTest(bad=bad):
                select(bad, "invalid lean-report-inputs.json")

    def test_interface_inventory_uses_the_invoking_checkout_and_preserves_distinct_local_inputs(self):
        tool = self.root / "issued inventory"
        tool.write_text('#!/bin/bash\n[ "$1" = --ledger-sources ] && [ "$2" = "$PWD" ] || exit 7\ncat interface.json\n')
        tool.chmod(0o700)
        source = dict(path="tools/lean-inspector-interface/M.lean", bytes=[1, 2, 3])
        material = self.root / "interface.json"
        material.write_text(json.dumps([source]))

        def select(local, reader=tool, code=0):
            request = dict(aggregate=True, listed=False, installed=local)
            result = subprocess.run([PROGRAM, "select-frozen-interface", reader],
                                    cwd=self.root, input=json.dumps(request), text=True, capture_output=True)
            self.assertEqual(result.returncode, code, result.stderr)
            if code:
                self.assertEqual(result.stdout, "")
            else:
                return json.loads(result.stdout)

        self.assertEqual(select([]), [source])
        self.assertEqual(select([source]), [source])
        self.assertIsNone(select([dict(source, bytes=[1])]))
        select([], reader="untrusted", code=2)
        material.write_text("[]")
        select([], code=2)
        material.unlink()
        select([], code=2)

    def test_prepare_frozen_reuses_pins_and_remeasures_shared_libraries_on_repin(self):
        tool = self.root / "pinned measurement"
        tool.write_text('#!/bin/bash\n[ "$1" = measure-dependencies ] || exit 9\ncp response.json "$3"\n')
        tool.chmod(0o700)
        env = dict(os.environ, STRATALINT_FROZEN_REFRESH_MEASURER=str(tool))
        digest = "sha256:" + "a" * 64
        other = "sha256:" + "b" * 64
        key = "ns(n0,1:A)"
        decl = dict(name_key=key, kind="def", include_in_statement=True, axioms=[],
                    type_sha256=digest, statement_id=digest)
        row = dict(path="D5/A.lean", source="", imports=[], declarations=[decl])
        state = self.root / "Golden/Frozen/state/D5/A.lean.json"
        measured = dict(nameKey=key, kind="def", includeInStatement=True, axioms=[],
                        statementTypeAddress=digest, libraries=["Mathlib"])
        response = self.root / "response.json"
        response.write_text(json.dumps([dict(module="D5.A", strictEligible=False, declarations=[measured])]))

        def prepare(rows, add=False, error=None):
            result = subprocess.run([PROGRAM, "prepare-frozen", "--add" if add else "--repin"],
                                    cwd=self.root, env=env, input=json.dumps(rows), text=True, capture_output=True)
            if error is not None:
                self.assertEqual((result.returncode, result.stdout), (2, ""))
                self.assertIn(error, result.stderr)
                return
            self.assertEqual(result.returncode, 0, result.stderr)
            return json.loads(result.stdout)

        prepare([row], error="not a registered frozen-state member")
        first = prepare([row], add=True)
        self.assertIsNone(first["previous"])
        self.assertFalse(state.exists())
        initial = first["candidate"]
        self.assertEqual(json.loads(initial)["declarations"][0]["libraries"], ["Mathlib"])
        state.parent.mkdir(parents=True)
        state.write_text(initial)
        changed = dict(row, declarations=[dict(decl, statement_id=other)])
        del env["STRATALINT_FROZEN_REFRESH_MEASURER"]
        prepare([changed], error="STRATALINT_FROZEN_REFRESH_MEASURER")
        self.assertEqual(state.read_text(), initial)
        env["STRATALINT_FROZEN_REFRESH_MEASURER"] = str(tool)
        plan = prepare([changed])[0]
        self.assertEqual(plan["previous"], initial)
        self.assertNotEqual(plan["candidate"], initial)
        self.assertEqual(json.loads(plan["candidate"])["declarations"][0]["libraries"], ["Mathlib"])
        response.unlink()
        self.assertEqual(prepare([row])[0]["candidate"], initial)
        self.assertNotIn("libraries", json.loads(prepare([changed], add=True)["candidate"])["declarations"][0])
        prepare([row, row], error="duplicate")
        prepare([dict(row, source="-- TASK D1-T1000")], error="TruthState=Open")
        self.assertEqual(state.read_text(), initial)
        record = json.loads(initial)
        record["declarations"][0]["strict_omega"] = dict(declaration_name_key=key, kind="def",
            statement_type_address=other, official_statement_type_address=digest, libraries=[], axioms=[])
        strict = json.dumps(record, separators=(",", ":")) + "\n"
        state.write_text(strict)
        self.assertEqual(prepare([row])[0]["candidate"], strict)
        prepare([dict(row, declarations=[dict(decl, type_sha256=other)])], error="official statement address")
        self.assertEqual(state.read_text(), strict)

    def test_measure_frozen_bounds_request_and_returns_only_checked_rows(self):
        pinned = self.root / "pinned tool"
        pinned.write_text("#!/bin/bash\n[ \"$1\" = measure-dependencies ] || exit 4\n"
                          "echo instrumented\ncp \"$2\" request.json\ncp measured.json \"$3\"\n")
        pinned.chmod(0o700)
        reports = [dict(module=f"D5.M{i}", imports=[], declarations=[]) for i in range(16)]
        measured = [dict(module=r["module"], strictEligible=True, declarations=[]) for r in reports]
        response = self.root / "measured.json"
        response.write_text(json.dumps(measured))
        request = self.root / "request.json"

        def run(rows, option="--pinned", tool=pinned):
            return subprocess.run([PROGRAM, "measure-frozen", option, tool], cwd=self.root,
                                  input=json.dumps(rows), text=True, capture_output=True)

        for invalid in [[], reports + reports[:1], reports[:1] * 2]:
            result = run(invalid)
            self.assertEqual(result.returncode, 2)
            self.assertFalse(request.exists())
            self.assertEqual(result.stdout, "")
        legacy = self.root / "tools/scripts/agent/frozen-dependencies.sh"
        legacy.parent.mkdir(parents=True)
        legacy.write_text('touch request.json\n')
        for option, tool in [("--agent-root", self.root), ("--pinned", pinned.name)]:
            result = run(reports, option, tool)
            self.assertEqual((result.returncode, result.stdout), (2, ""))
            if option == "--pinned":
                self.assertIn("explicit measurement path", result.stderr)
            self.assertFalse(request.exists())
        result = run(reports)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(request.read_text()), [r["module"] for r in reports])
        self.assertEqual([r["module"] for r in json.loads(result.stdout)], json.loads(request.read_text()))
        self.assertIn("instrumented", result.stderr)
        response.write_text(json.dumps(measured[:-1]))
        result = run(reports)
        self.assertEqual((result.returncode, result.stdout), (2, ""))
        self.assertIn("missing modules", result.stderr)
        pinned.write_text("#!/bin/bash\nexit 7\n")
        result = run(reports)
        self.assertEqual((result.returncode, result.stdout), (2, ""))
        self.assertIn("measurement exited 7", result.stderr)

    def test_read_scoped_report_and_material_archive(self):
        def address(data):
            return "sha256:" + hashlib.sha256(b"trureturing:statement:v1\0" + data).hexdigest()

        def encode(value):
            return json.dumps(value, sort_keys=True, ensure_ascii=False).encode() + b"\n"

        text = "a" * 65535 + "\u03b1\n"
        data = text.encode()
        path = "D5/A.lean"
        entry = address(data).replace(":", "/")
        doc = dict(declaration_name_key="x", kind="theorem", module_path=path,
                   schema="declaration-statement-v1", statement_material=text)
        decl = dict(name="x", name_key="x", kind="theorem", type_sha256=address(data),
                    statement_id=address(encode(doc)), include_in_statement=True, axioms=[])
        row = dict(module="D5.A", source_path=path, source_sha256=address(b""), imports=[], declarations=[decl])
        report = self.root / "scoped report.json"
        archive = Path(str(report) + ".materials.zip")
        selection = self.root / "selection.json"
        env = dict(os.environ, STRATALINT_REPORT_FACT_SELECTION=str(selection))

        def check(entries, code=2, method=zipfile.ZIP_DEFLATED, targets=(path,)):
            with zipfile.ZipFile(archive, "w", compression=method) as z:
                for name, value in entries:
                    z.writestr(name, value)
            result = subprocess.run([PROGRAM, "read-scoped-report", report], input=encode(targets),
                                    capture_output=True, env=env)
            self.assertEqual(result.returncode, code, result.stderr)
            self.assertEqual(result.stdout, b"" if code else b"accepted 1\naccepted 1\n" + report.read_bytes())

        report.write_bytes(encode(dict(modules=[row], schema="stratalint-scoped-lean-report-v2")))
        good = [(entry, data)]
        check(good, 0)
        check(good, 0, zipfile.ZIP_STORED)
        check([])
        check([(entry, b"wrong")])
        check([(entry, b"\xff")])
        check(good + [(address(b"").replace(":", "/"), b"")])
        check(good + [("../x", b"")])
        with self.assertWarns(UserWarning):
            check(good + good)

        report.write_bytes(encode(dict(modules=[row], schema="stratalint-scoped-lean-report-facts-v1")))
        check(good)
        singleton = encode(dict(modules=[row], schema="stratalint-raw-lean-report-v4"))
        digest = hashlib.sha256(singleton).hexdigest()
        valid = encode(dict(schema="lean-report-fact-selection-v1", rows={"D5.A": digest}))
        selection.write_bytes(valid)
        check(good, 0)
        check([])
        check([], 0, targets=[])
        selection.write_bytes(valid.replace(digest.encode(), b"0" * 64))
        check(good)
        selection.write_bytes(valid.replace(b'"D5.A":', b'"D5.A": "", "D5.A":'))
        check(good)

    def test_raw_scoped_rows_require_exact_fields_and_ordinal_order(self):
        digest = "sha256:" + "a" * 64
        decl = dict(name="x", name_key="\U00010000", kind="theorem", type_sha256=digest,
                    statement_id=digest, include_in_statement=True, axioms=["a", "z"])
        later = dict(decl, name_key="\ue000")
        row = dict(module="D5.A", source_path="D5/A.lean", source_sha256=digest,
                   imports=["Init"], declarations=[decl, later])
        other = dict(row, module="D5.B", source_path="D5/B.lean", declarations=[],
                     information_registration_errors=["a"], information_templates={})

        def run(rows, schema="stratalint-scoped-lean-report-v2"):
            data = json.dumps(dict(schema=schema, modules=rows), sort_keys=True) + "\n"
            data = data.replace(r"\ud800\udc00", r"\uD800\uDC00").replace(r"\ue000", r"\uE000")
            return subprocess.run([PROGRAM, "check-scoped-report"], input=data, text=True, capture_output=True)

        for schema in ["stratalint-scoped-lean-report-v2", "stratalint-scoped-lean-report-facts-v1"]:
            good = run([row, other], schema)
            self.assertEqual(good.returncode, 0, good.stderr)
            self.assertEqual(good.stdout, "accepted 2\n")
        self.assertEqual(run([row], "stratalint-raw-lean-report-v4").returncode, 2)
        missing = dict(decl)
        del missing["include_in_statement"]
        positional = ["x", "theorem", True, "key", digest, digest, []]
        for rows in [[row, row], [other, row], [dict(row, imports=["z", "a"])],
                     [dict(other, information_registration_errors=["a", "a"])],
                     [dict(row, unknown=None)], [dict(row, declarations=[later, decl])],
                     [dict(row, declarations=[decl, decl])]] + [
                         [dict(row, declarations=[invalid])] for invalid in [
                             missing, positional, dict(decl, kind=1), dict(decl, unknown=None),
                             dict(decl, type_sha256=digest.upper()), dict(decl, statement_id=digest[:-1]),
                             dict(decl, axioms=["z", "a"]), dict(decl, axioms=["a", "a"])]]:
            result = run(rows)
            self.assertEqual(result.returncode, 2, rows)
            self.assertEqual(result.stdout, "")

    def test_scoped_report_canonical_bytes(self):
        row = dict(module="D5.A", source_path="D5/A.lean", source_sha256="sha256:" + "a" * 64,
                   declarations=[], imports=[], information_templates="MARKER")
        data = json.dumps(dict(modules=[row], schema="stratalint-scoped-lean-report-v2"),
                          sort_keys=True).encode() + b"\n"

        def check(raw, expected):
            result = subprocess.run([PROGRAM, "check-scoped-report"], input=raw, capture_output=True)
            self.assertEqual(result.returncode, expected, (raw, result.stderr))
            self.assertEqual(result.stdout, b"" if expected else b"accepted 1\n")
            if expected:
                self.assertIn(b"not canonical JSON", result.stderr)

        good = [b"0", b"-1", b"1.23", b"0.0001", b"1e-5", b"-1.2e-27", b"1e-28",
                b"79228162514264337593543950335", br'{"a": [true, false, null], "z": "<&+"}',
                br'{"\uD800\uDC00": "\uD83D\uDE00", "\uE000": "\u00A0"}',
                '"\u4e2d\u6587"'.encode()]
        bad = [b"-0", b"0.0", b"1.230", b"0.00001", b"1e-4", b"1e-05", b"1E-5",
               b"1e-29", b"1.2e-28", b"79228162514264337593543950336",
               br'{"a": 1, "a": 1}', br'{"z": 0, "a": 0}', br'{"x":1}',
               br'"\ud83d\ude00"', br'"\u0061"', br'"\u000A"', br'"\uD800"', b'"\xff"']
        for value in good + bad:
            check(data.replace(b'"MARKER"', value), 0 if value in good else 2)
        for value in [data[:-1], data + b"\n", b" " + data, data.replace(b", ", b",")]:
            check(value, 2)

    def test_selected_truth_precedence_and_statement_projection(self):
        declaration = dict(name_key="z", kind="theorem", statement_id="sha256:" + "a" * 64,
                           include_in_statement=True, axioms=["Classical.choice", "propext"])
        excluded = dict(declaration, name_key="x", include_in_statement=False)
        entries = [declaration, excluded, dict(declaration, name_key="a")]
        row = dict(path="D5/A.lean", source="-- TASK D1-T0000_", declarations=entries)
        cases = [row, dict(row, source="-- TASK D1-T0000"),
                 dict(row, path="D5/X_Frontier/A.lean"),
                 dict(row, path="D5/X_Assumptions/A.lean"),
                 dict(row, declarations=[dict(excluded, kind="axiom")]),
                 dict(row, declarations=[dict(excluded, axioms=["other"])]),
                 dict(row, path="D5/X_Assumptions/B.lean", declarations=[dict(excluded, axioms=["sorryAx"])])]
        data = "".join(json.dumps(item) + "\n" for item in cases)
        result = subprocess.run([PROGRAM, "project-frozen"], input=data, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        rows = json.loads(result.stdout)
        self.assertEqual([r["state"] for r in rows], ["Closed", "Open", "Open", "Tail", "Tail", "Tail", "Open"])
        self.assertEqual([e["declaration_name_key"] for e in rows[0]["declarations"]], ["a", "z"])
        module = dict(module_path=row["path"], schema="module-statement-v1",
                      declarations=[dict(kind="theorem", name_key=key, statement_id=declaration["statement_id"])
                                    for key in ["a", "z"]])
        canonical = json.dumps(module, sort_keys=True).encode() + b"\n"
        self.assertEqual(rows[0]["statement_id"], "sha256:" + hashlib.sha256(
            b"trureturing:statement:v1\0" + canonical).hexdigest())

    def test_closure_validates_all_scoped_rows_before_acknowledging(self):
        digest = "sha256:" + "a" * 64
        decl = dict(name="x", name_key="n0", kind="theorem", type_sha256=digest,
                    statement_id=digest, axioms=["sorryAx"])
        row = dict(path="D5/A.lean", present=True, read=True, imports=["Init"], declarations=[decl])

        def run(second):
            data = (json.dumps(row) + "\n" + json.dumps(second) + "\n").encode()
            return subprocess.run([PROGRAM, "check-scoped-closure"], input=data, capture_output=True)

        good = run(dict(row, path="Reg/D5/B.lean", declarations=[]))
        self.assertEqual(good.returncode, 0, good.stderr)
        self.assertEqual(good.stdout, b"accepted 2\n")
        for change in [dict(present=False), dict(read=False), dict(imports=["\u00a0"]),
                       dict(declarations=[dict(decl, name="")]), dict(declarations=[dict(decl, kind=" ")]),
                       dict(declarations=[dict(decl, name_key="\t")]),
                       dict(declarations=[dict(decl, axioms=["\u2003"])]),
                       dict(declarations=[dict(decl, type_sha256=digest.upper())]),
                       dict(declarations=[dict(decl, statement_id=digest[:-1])])]:
            result = run(dict(row, **change))
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertEqual(result.stdout, b"")

    def test_publication_report_reuses_only_selected_rows_and_preserves_encoding(self):
        previous = self.root / "previous.json"
        destination = self.root / "report.json"
        command = [PROGRAM, "assemble-publication-report", destination, previous]

        def encode(value):
            return json.dumps(value, ensure_ascii=False, sort_keys=True).encode() + b"\n"

        def report(rows):
            return encode(dict(modules=rows, schema="stratalint-raw-lean-report-v4"))

        def assemble(modules, reuse, rows):
            data = encode(dict(modules=modules, reuse=reuse)) + b"".join(map(encode, rows))
            return subprocess.run(command, input=data, capture_output=True)

        a = dict(module="A.\u89d2", nested=dict(module="other", text='"}\\' * 8192))
        b = dict(module="B.Inserted")
        c = dict(module="C.Changed", count=5)
        z = dict(module="Z.Reused")
        rows = [a, b, c, z]
        names = [row["module"] for row in rows]
        cold = assemble(names, [], rows)
        self.assertEqual(cold.returncode, 0, cold.stderr)
        self.assertEqual(destination.read_bytes(), report(rows))
        destination.unlink()
        previous.write_bytes(report([a, dict(module="B.Removed"), dict(c, count=2), z]))
        reused = [z["module"], a["module"]]
        incremental = assemble(names, reused, [b, c])
        self.assertEqual(incremental.returncode, 0, incremental.stderr)
        self.assertEqual(destination.read_bytes(), report(rows))
        self.assertEqual(assemble(names, [], [a, b, dict(c, count=99), z]).returncode, 2)
        self.assertEqual(destination.read_bytes(), report(rows))
        destination.unlink()

        for invalid in (report([a]), report([a, a, z]), report([a, z]) + b"x",
                        report([a, z]).replace(b"-v4", b"-v3"), b"{}"):
            previous.write_bytes(invalid)
            self.assertEqual(assemble(names, reused, [b, c]).returncode, 2)
            self.assertFalse(destination.exists())

        previous.write_bytes(report([a, z]))
        for modules, reuse, changed in [
            (names, reused + reused, [b, c]), (names, ["Missing"], rows),
            (names, reused, [c, b]), (names, reused, [b]),
            (names, reused, [b, c, c]), (names + names, [], rows + rows),
            ([], [], []),
        ]:
            self.assertEqual(assemble(modules, reuse, changed).returncode, 2)
            self.assertFalse(destination.exists())

    def test_publication_closure_preserves_missing_rows_and_optional_ids(self):
        digest = "sha256:" + "a" * 64
        decl = dict(name="x", name_key="n0", kind="theorem", type_sha256=digest, axioms=[])
        report = dict(imports=["Init"], declarations=[decl, dict(decl, statement_id=None)])
        row = dict(path="Reg/D5/B.lean", present=True, read=True, report=report)

        def run(second):
            data = (json.dumps(row) + "\n" + json.dumps(second) + "\n").encode()
            return subprocess.run([PROGRAM, "check-publication-closure"], input=data, capture_output=True)

        good = run(dict(row, report=dict(report, declarations=[dict(decl, statement_id=digest)])))
        self.assertEqual(good.returncode, 0, good.stderr)
        self.assertEqual(good.stdout, b"accepted 2\n")
        for change, message in [
            (dict(present=False, read=False, report=None), b"report source is missing"),
            (dict(read=False, report=None), b"report is missing"),
            (dict(read=False), b"source bytes are unavailable"),
            (dict(report=dict(report, declarations=[dict(decl, statement_id="")])), b"malformed"),
            (dict(report=dict(report, declarations=[dict(decl, type_sha256="")])), b"malformed"),
            (dict(report=dict(report, imports=["\u00a0"])), b"malformed"),
        ]:
            result = run(dict(row, **change))
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertEqual(result.stdout, b"")
            self.assertIn(message, result.stderr)

        scoped = dict(path=row["path"], present=True, read=True, **report)
        rejected = subprocess.run([PROGRAM, "check-scoped-closure"],
                                  input=json.dumps(scoped).encode(), capture_output=True)
        self.assertEqual(rejected.returncode, 2, rejected.stderr)

    def test_material_stream_requires_both_digests_and_complete_utf8(self):
        def address(data):
            return "sha256:" + hashlib.sha256(b"trureturing:statement:v1\0" + data).hexdigest()

        def frame(text):
            data = text.encode()
            doc = dict(declaration_name_key="x", kind="theorem", module_path="D5/A.lean",
                       schema="declaration-statement-v1", statement_material=text)
            body = json.dumps(doc, sort_keys=True, ensure_ascii=False).encode() + b"\n"
            row = dict(path=doc["module_path"], kind=doc["kind"], name_key="x",
                       length=len(data), address=address(data), statement_id=address(body))
            return json.dumps(row).encode() + b"\n" + data

        def run(data):
            return subprocess.run([PROGRAM, "check-materials"], input=data, capture_output=True)

        stream = frame("") + frame("a" * 65535 + "\u03b1\n\"\\") + frame("x")
        good = run(stream)
        self.assertEqual(good.returncode, 0, good.stderr)
        self.assertEqual(good.stdout, b"accepted 3\n")
        for broken in [stream[:-1], stream[:-1] + b"\xff", stream[:-1] + b"\xf0",
                       stream[:-1] + b"y", stream.replace(b"D5/A", b"D5/B"), stream + b"{"]:
            result = run(broken)
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertEqual(result.stdout, b"")

    def test_measurement_batch_rejects_duplicate_fields_before_output(self):
        (self.root / "official.json").write_text(
            '[{"module":"D5.A","imports":[],"declarations":[]}]')
        response = self.root / "response.json"
        response.write_text('[{"module":"D5.A","module":"D5.A","strictEligible":false,"declarations":[]}]')
        cmd = [PROGRAM, "check-measurements", self.root]
        result = subprocess.run(cmd, capture_output=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn(b"duplicate field", result.stderr)
        output = self.root / "checked.json"
        self.assertFalse(output.exists())
        response.write_text('[{"module":"D5.A","strictEligible":false,"declarations":[]}]')
        subprocess.run(cmd, check=True)
        self.assertEqual(json.loads(output.read_text()), [
            {"module": "D5.A", "mathlib_only": False, "declarations": []}])

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="deposit fixture ")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.bin = self.root / "bin"
        self.bin.mkdir()
        self.env = os.environ.copy()
        for name in ["ATOM_ID", "FAIL_STEP", "DROP_WRITE", "STRATALINT_LEAN_REPORT"]:
            self.env.pop(name, None)
        self.env["PATH"] = f"{self.bin}:{self.env['PATH']}"
        for name in ["git", "dotnet", "make", "python3"]:
            shim = self.bin / name
            shim.write_text(f"#!{sys.executable}\n" + r"""
from pathlib import Path
import json, os, sys
name = Path(sys.argv[0]).name
args = sys.argv[1:]
if name == "git":
    if "REAL_GIT" in os.environ and (args == ["rev-parse", "--show-prefix"] or
            args[0] in ("--no-optional-locks", "--literal-pathspecs") or args[:2] == ["cat-file", "blob"]):
        os.execv(os.environ["REAL_GIT"], [os.environ["REAL_GIT"], *args])
    log = Path("git-calls.jsonl")
    index = len(log.read_text().splitlines()) if log.exists() else 0
    with log.open("a") as file:
        file.write(json.dumps(args) + "\n")
    expected = json.loads(os.environ["DEPOSIT_TEST_GIT"])
    assert index < len(expected), f"unexpected git invocation: {args!r}"
    expected_args, status, stdout = expected[index]
    assert args == expected_args, (args, expected_args)
    sys.stdout.write(stdout)
    sys.exit(status)
step = args[0] if name == "make" else name
entry = [step, args, os.getenv("STRATALINT_LEAN_REPORT")]
if step == "emit":
    manifest = Path(args[1].removeprefix("PATHS="))
    entry.append(manifest.read_bytes().hex())
with open("calls.jsonl", "a") as file:
    file.write(json.dumps(entry) + "\n")
if os.environ.get("FAIL_STEP") == step:
    sys.exit(17)
if name != "make":
    sys.exit(71)
""")
            shim.chmod(0o755)
        self.program = PROGRAM

    def native_fixture(self, paths, report):
        subprocess.run(["git", "init", "--quiet"], cwd=self.root, check=True)
        self.env["REAL_GIT"] = shutil.which("git")
        self.env.pop("TRURETURING_FROZEN_INTERFACE_INVENTORY", None)
        verifier = self.program.parent / "trureturing-scoped-report"
        verifier.write_text(f"#!{sys.executable}\n" + r"""
import json, os, sys
assert sys.argv[1:] == ["--verify-identities"]
rows = json.loads(sys.stdin.readline())
assert [json.loads(line) for line in sys.stdin] == rows
if not os.getenv("DROP_WRITE"):
    print("accepted\n" * len(rows), end="")
""")
        verifier.chmod(0o755)
        tool = self.bin / "measure"
        tool.write_text(f"#!{sys.executable}\n" + r"""
import json, sys
assert sys.argv[1] == "measure-dependencies"
with open(sys.argv[3], "w") as out:
    json.dump([dict(module="D5.S0.Example", strictEligible=False, declarations=[])], out)
""")
        tool.chmod(0o755)
        self.env["STRATALINT_FROZEN_REFRESH_MEASURER"] = str(tool)
        self.report_fixture(paths, report)

    def report_fixture(self, paths, report):
        rows = []
        for path in paths:
            data = (self.root / path).read_bytes()
            rows.append(dict(module=path[:-5].replace("/", "."), source_path=path,
                             source_sha256="sha256:" + hashlib.sha256(data).hexdigest(),
                             imports=["Init"], declarations=[]))
        report = self.root / report
        report.parent.mkdir(parents=True, exist_ok=True)
        report.write_text(json.dumps(dict(modules=rows, schema="stratalint-scoped-lean-report-v2"),
                                     sort_keys=True) + "\n")
        with zipfile.ZipFile(str(report) + ".materials.zip", "w"):
            pass

    def read_calls(self, name):
        file = self.root / name
        calls = [json.loads(line) for line in file.read_text().splitlines()] if file.exists() else []
        file.unlink(missing_ok=True)
        return calls

    def run_command(self, *args, status=0, git_calls=()):
        env = self.env | {"DEPOSIT_TEST_GIT": json.dumps(git_calls)}
        result = subprocess.run([self.program, *args], cwd=self.root, env=env, text=True, capture_output=True)
        self.stdout = result.stdout
        self.assertEqual(self.read_calls("git-calls.jsonl"), [call[0] for call in git_calls], result)
        self.assertEqual(result.returncode, status, result)
        return result.stderr, self.read_calls("calls.jsonl")


class DepositCommand(DepositFixture):
    def test_sl031_first_freeze_batch(self):
        target = MODULE + ".lean"
        row = dict(target=target, inputs=dict(frozen=False, previous=None, tasks=[],
                   current=HEADER.replace("   digest:", "   utility: none\n   digest:"),
                   report=[dict(path=target, error=False, declarations=[], refutation=None)]))
        bad = dict(target="D5/S0/Carrier/Other.lean", inputs=dict(frozen=False, previous=None,
                   current=HEADER, report=None, tasks=[]))
        def run(second):
            return subprocess.run([PROGRAM, "first-freeze-utility"], text=True, capture_output=True,
                                  input=json.dumps(dict(modules=[row, second], graph=[])), cwd=self.root)
        accepted = run(bad)
        self.assertEqual(accepted.returncode, 0, accepted)
        self.assertEqual(json.loads(accepted.stdout), [dict(target=target, finding=None),
            dict(target=bad["target"], finding="UTILITY-MISSING module=" + bad["target"])])
        invalid = run(row | dict(inputs=row["inputs"] | dict(frozen=True)))
        self.assertEqual(invalid.returncode, 2, invalid)
        self.assertEqual(invalid.stdout, "")

    def setUp(self):
        super().setUp()
        path = self.root / (MODULE + ".lean")
        path.parent.mkdir(parents=True)
        path.write_text(HEADER)
        self.mirror = self.root / ("Blueprint/" + MODULE + ".md")
        self.mirror.parent.mkdir(parents=True)
        self.mirror.touch()

    def rev_parse(self, base):
        return ["rev-parse", "--verify", "--end-of-options", base + "^{commit}"]

    def run_deposit(self, command="deposit", base=BASE, *, status=0, tracked=False, packaged=False):
        git_calls = [(self.rev_parse(base), 0, self.revision + "\n"),
                     (["cat-file", "-e", self.revision + ":" + MODULE + ".lean"], 0 if tracked else 128, "")]
        flags = ["--packaged"] if packaged else []
        return self.run_command(*flags, command, base, GID, status=status, git_calls=git_calls)

    def test_incomplete_package_stops_before_git_and_make(self):
        package, checker = self.install_package()
        verifier = package / "trureturing-scoped-report"
        pin = self.root / "Meta/tools-release.json"
        state = self.root / "Golden/Frozen/state" / (MODULE + ".lean.json")
        # Record every Git call during refusal, including inventory and blob reads.
        git = self.env.pop("REAL_GIT")
        for missing in [(checker, verifier), (checker,), (verifier,)]:
            for tool in missing:
                tool.rename(self.bin / tool.name)
            for pinned in (False, True):
                if pinned:
                    pin.touch()
                for action in ("deposit", "deposit-uncovered"):
                    for flags in ([], ["--packaged"]):
                        with self.subTest(missing=missing, pinned=pinned, action=action, flags=flags):
                            error, calls = self.run_command(*flags, action, BASE, GID, status=2)
                            self.assertIn("missing packaged policy checker or report verifier", error)
                            self.assertEqual(calls, [])
                            self.assertFalse(state.exists())
                pin.unlink(missing_ok=True)
            for tool in missing:
                (self.bin / tool.name).rename(tool)
        self.env["REAL_GIT"] = git
        self.run_deposit()
        self.assertIn("added=1", self.stdout)
        self.assertTrue(state.is_file())

    def test_missing_verifier_stops_before_preparing_a_write(self):
        package, _ = self.install_package()
        verifier = package / "trureturing-scoped-report"
        verifier.unlink()
        self.env["TRURETURING_DEPOSIT_IDENTITIES"] = str(self.program)
        for wrong_type in (False, True):
            if wrong_type:
                verifier.mkdir()
            error, calls = self.run_command("ledger-align", "--add", MODULE + ".lean",
                                            "--candidate-lean-report", "report.json", status=2)
            self.assertIn("missing installed Golden report verifier", error)
            self.assertEqual(calls, [])
            self.assertFalse((self.root / "Golden").exists())

    def install_package(self):
        package = self.root / "issued package"
        package.mkdir()
        checker = package / "trureturing-ci-check"
        checker.write_text(f"#!{sys.executable}\n" + r"""
import json, sys
assert sys.argv[1:] == ["filemap-snapshot-policy"]
parts = dict(json.load(sys.stdin)["documents"])
assert parts.keys() == {"Meta/FILEMAP.toml", "Meta/FILEMAP.part.toml", "Meta/domains.yaml"}
if parts["Meta/domains.yaml"] != "domains\n":
    print("FILEMAP_SNAPSHOT_INVALID broken domains", file=sys.stderr)
    sys.exit(2)
""")
        checker.chmod(0o755)
        meta = self.root / "Meta"
        meta.mkdir()
        (meta / "FILEMAP.toml").write_text("root\n")
        (meta / "FILEMAP.part.toml").write_text("part\n")
        (meta / "domains.yaml").write_text("domains\n")
        self.program = package / "trureturing-lean-deposit"
        shutil.copy2(PROGRAM, self.program)
        self.native_fixture([MODULE + ".lean"], ".lake/build/stratalint/delivery-lean-report.json")
        def commit(message):
            subprocess.run(["git", "-c", "user.name=fixture", "-c", "user.email=test@example.org",
                            "commit", "-qm", message], cwd=self.root, check=True)
            return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.root, text=True).strip()
        subprocess.run(["git", "add", MODULE + ".lean"], cwd=self.root, check=True)
        self.unfrozen = commit("target")
        state = self.root / "Golden/Frozen/state" / (MODULE + ".lean.json")
        state.parent.mkdir(parents=True)
        state.write_text("{}\n")
        subprocess.run(["git", "add", str(state)], cwd=self.root, check=True)
        self.revision = commit("protected")
        state.unlink()
        for parent in state.parents:
            if parent == self.root:
                break
            parent.rmdir()
        return package, checker

    def test_packaged_header_precedes_emit_and_ledger(self):
        self.install_package()
        path = self.root / (MODULE + ".lean")
        wrong = HEADER.replace(MODULE, "D5/S0/Carrier/Other")
        peer = self.root / "D5/S0/Carrier/Other.lean"
        peer.parent.mkdir()
        protected = self.revision
        self.revision = self.unfrozen
        report = ".lake/build/stratalint/delivery-lean-report.json"
        utility = HEADER.replace("   digest:", "   utility: none\n   digest:")
        for text, message in [
            ("\ufeff" + HEADER, "canonical Lean header"),
            (HEADER.replace("[]", "[x,\n    y]"), "canonical Lean header"),
            (HEADER.replace("example", " "), "canonical Lean header"),
            (wrong, "GID 'D5/S0/Carrier/Other' does not match"),
            (HEADER, "DEPOSIT_HEADER_UTILITY_MISSING"),
            (utility, "reason=current-lean-report-load-failed"),
        ]:
            with self.subTest(text=text):
                path.write_text(text)
                _, calls = self.run_deposit("deposit-uncovered", packaged=True, status=1)
                self.assertIn(message, self.stdout)
                self.assertEqual(calls[-1][0], "lean-report-scoped")
                self.assertFalse((self.root / "Golden/Frozen/state" / (MODULE + ".lean.json")).exists())
        domains = self.root / "Meta/domains.yaml"
        for value, message in [("bad", "broken domains"), (None, "current snapshot lacks")]:
            if value is None:
                domains.unlink()
            else:
                domains.write_text(value)
            err, calls = self.run_deposit(packaged=True, status=2)
            self.assertIn(message, err)
            self.assertNotIn("emit", [row[0] for row in calls])
        domains.write_text("domains\n")
        self.report_fixture([MODULE + ".lean"], report)
        self.run_deposit(packaged=True)
        self.assertIn("DEPOSIT_HEADER_CHECKED SL-012", self.stdout)
        self.revision = protected
        (self.root / report).unlink()
        peer.write_text(wrong)
        for text in [wrong, HEADER.replace(MODULE, "not-a-gid"), HEADER, utility]:
            path.write_text(text)
            _, calls = self.run_deposit(packaged=True)
            self.assertIn("DEPOSIT_HEADER_CHECKED SL-012 " + MODULE + ".lean\n", self.stdout)
            self.assertIn("emit", [row[0] for row in calls])

    def test_first_freeze_and_repeat(self):
        package, _ = self.install_package()
        state = self.root / "Golden/Frozen/state" / (MODULE + ".lean.json")
        report = str(self.root.resolve() / ".lake/build/stratalint/delivery-lean-report.json")
        self.env["STRATALINT_LEAN_PRODUCER_DLL"] = str(package / "absent.dll")
        for action in ("deposit", "deposit-uncovered"):
            for packaged in (False, True):
                with self.subTest(action=action, packaged=packaged):
                    state.unlink(missing_ok=True)
                    message, calls = self.run_deposit(action, "HEAD", packaged=packaged)
                    self.assertEqual([row[0] for row in calls], ["lean-report-prepare", "lean-report-scoped", "emit"])
                    self.assertTrue(all(row[2] == report for row in calls))
                    self.assertEqual(calls[0][1], ["lean-report-prepare", "LEAN_TARGETS=D5.S0.Example"])
                    self.assertEqual(calls[1][1], ["lean-report-scoped", "LEAN_TARGETS=D5.S0.Example", "LEAN_REPORT=" + report])
                    self.assertEqual(bytes.fromhex(calls[2][3]), (MODULE + ".lean").encode() + b"\0")
                    self.assertFalse(Path(calls[2][1][1].removeprefix("PATHS=")).exists())
                    self.assertIn("added=1", self.stdout)
                    self.assertIn("PLAYBOOK_DEPOSIT_FROZEN gid=" + GID, message)
                    before = state.read_bytes(), state.stat().st_ino
                    (self.root / "Meta/tools-release.json").touch()
                    message, again = self.run_deposit(action, packaged=packaged)
                    self.assertEqual([row[0] for row in again], ["lean-report-prepare", "lean-report-scoped", "emit"])
                    self.assertEqual(message.count("module-already-frozen"), 2)
                    self.assertNotIn("ledger-align", message)
                    self.assertEqual((state.read_bytes(), state.stat().st_ino), before)

        state.write_bytes(b'{}\n')
        message, calls = self.run_deposit(status=2, packaged=True)
        self.assertIn("LEDGER_FROZEN_INVALID", message)
        self.assertNotIn("ledger-align", [row[0] for row in calls])
        self.assertEqual(state.read_bytes(), b'{}\n')
        state.unlink()
        self.env["DROP_WRITE"] = "1"
        message, _ = self.run_deposit(status=2, packaged=True)
        self.assertIn("LEDGER_ALIGN_FAILED", message)
        self.assertFalse(state.exists())
        del self.env["DROP_WRITE"]
        self.run_deposit(packaged=True)
        self.assertIn("added=1", self.stdout)

    def test_invalid_invocations(self):
        self.install_package()
        for args in [["deposit","HEAD"], ["other","HEAD",GID], ["deposit","HEAD","D5/Absent.result"],
                     ["deposit","HEAD","D5/S0/Example. "]]:
            with self.subTest(args=args):
                _, calls = self.run_command(*args,status=2)
                self.assertEqual(calls,[])
        message, calls = self.run_command("deposit", "missing-ref", GID, status=2,
                                          git_calls=[(self.rev_parse("missing-ref"), 128, "")])
        self.assertIn("base does not resolve to a commit: missing-ref", message)
        self.assertEqual(calls, [])
        for value in ["", "none", "atom-id"]:
            self.env["ATOM_ID"] = value
            self.assertEqual(self.run_command("deposit", BASE, GID, status=2)[1], [])

    def test_missing_mirror(self):
        self.install_package()
        self.mirror.unlink()
        message,calls = self.run_deposit(status=1)
        self.assertIn("missing Blueprint mirror", message)
        self.assertEqual(calls,[])
        self.run_deposit(base="HEAD", tracked=True)

    def test_failed_steps_stop_before_writing(self):
        self.install_package()
        for step in ["lean-report-prepare", "lean-report-scoped", "emit"]:
            with self.subTest(step=step):
                self.env["FAIL_STEP"] = step
                _, calls = self.run_deposit(status=17)
                self.assertEqual(calls[-1][0], step)
                if step == "emit":
                    self.assertFalse(Path(calls[-1][1][1].removeprefix("PATHS=")).exists())
                self.assertFalse((self.root / "Golden").exists())


class ResearchLedgerCommand(DepositFixture):
    def setUp(self):
        super().setUp()
        self.program = self.bin / PROGRAM.name
        shutil.copy2(PROGRAM, self.program)

    def test_membership_follows_git_visibility_and_decodes_the_selected_record(self):
        def check(code, module="D5/Selected.lean"):
            result = subprocess.run([self.program, "membership", module], cwd=self.root,
                                    capture_output=True, text=True)
            self.assertEqual((result.returncode, result.stdout), (code, ""), result)
            if code == 2:
                self.assertTrue(result.stderr)
            else:
                self.assertEqual(result.stderr, "")
        check(2)
        subprocess.run(["git", "init", "--quiet"], cwd=self.root, check=True)
        check(2, "D5/notcanonical.lean")
        check(2, "D5/../Selected.lean")
        state = self.root / "Golden/Frozen/state/D5/Selected.lean.json"
        state.parent.mkdir(parents=True)
        valid = '{"statement_id":"sha256:' + "a"*64 + '","declarations":[]}\n'
        for case in QUERY_CASES.split():
            kind, code = case.split(":")
            state.unlink(missing_ok=True)
            if kind == "valid":
                state.write_text(valid)
            elif kind == "unterminated":
                state.write_text(valid.rstrip("\n"))
            elif kind == "malformed":
                state.write_text("{}\n")
            elif kind == "symlink":
                state.symlink_to(self.root / "missing")
            else:
                self.assertEqual(kind, "missing")
            check(int(code))
        state.unlink(missing_ok=True)
        state.write_text(valid)
        (self.root / ".gitignore").write_text("Golden/\n")
        check(1)
        subprocess.run(["git", "add", "-f", str(state)], cwd=self.root, check=True)
        check(0)
        state.unlink()
        check(1)
        state.symlink_to(self.root / ".gitignore")
        check(2)

    def test_repin_writes_the_verified_selection_without_dotnet(self):
        paths = ["D5/A.lean", "D5/B.lean"]
        (self.root / "D5").mkdir()
        for path in paths:
            (self.root / path).touch()
        self.native_fixture(paths, "scoped report.json")
        old = '{"statement_id":"sha256:' + "a"*64 + '","declarations":[]}\n'
        root = self.root / "Golden/Frozen/state/D5"
        root.mkdir(parents=True)
        first, second = root / "A.lean.json", root / "B.lean.json"
        first.write_text(old)
        args = ["ledger-align", "--selector", paths[1], "--selector", paths[0],
                "--candidate-lean-report", "scoped report.json"]
        self.assertIn("not a registered", self.run_command(*args, status=2)[0])
        self.assertEqual(first.read_text(), old)
        second.write_text(old)
        self.assertEqual(self.run_command(*args)[1], [])
        self.assertIn("changed=2", self.stdout)
        self.assertNotEqual(first.read_text(), old)
        inode = second.stat().st_ino
        self.assertEqual(self.run_command(*args)[1], [])
        self.assertIn("unchanged=2", self.stdout)
        self.assertEqual(second.stat().st_ino, inode)
        first_before = first.read_bytes()
        first_inode = first.stat().st_ino
        second.write_text(old)
        refresh = ["ledger-align", "--refresh-annotations", *args[1:]]
        message, calls = self.run_command(*refresh, status=2)
        self.assertIn("selector D5/B.lean pin or declaration inventory", message)
        self.assertEqual(calls, [])
        self.assertEqual(first.read_bytes(), first_before)
        self.assertEqual(first.stat().st_ino, first_inode)
        self.assertEqual(second.read_text(), old)

    def test_refresh_remeasures_but_never_changes_the_pin_or_inventory(self):
        path = MODULE + ".lean"
        (self.root / path).parent.mkdir(parents=True)
        (self.root / path).write_text(HEADER)
        self.native_fixture([path], "scoped report.json")
        state = self.root / "Golden/Frozen/state" / (path + ".json")
        report = ["--candidate-lean-report", "scoped report.json"]
        refresh = ["ledger-align", "--refresh-annotations", *report, "--selector", path]
        self.assertIn("not a registered", self.run_command(*refresh, status=2)[0])
        self.assertEqual(self.run_command("ledger-align", "--add", path, *report)[1], [])
        initial = state.read_bytes()
        inode = state.stat().st_ino
        measure = self.bin / "measure"
        measure.write_text(measure.read_text() + '\nopen("measured", "a").write("1")\n')
        for _ in range(2):
            self.assertEqual(self.run_command(*refresh)[1], [])
            self.assertIn("unchanged=1", self.stdout)
            self.assertEqual(state.read_bytes(), initial)
            self.assertEqual(state.stat().st_ino, inode)
        for changes in [dict(statement_id="sha256:"+"f"*64),
                        dict(declarations=[dict(declaration_name_key="ns(n0,1:A)", kind="def")])]:
            bad = json.dumps(json.loads(initial) | changes, separators=(",", ":")) + "\n"
            state.write_text(bad)
            self.assertIn("pin or declaration inventory", self.run_command(*refresh, status=2)[0])
            self.assertEqual(state.read_text(), bad)
        self.assertEqual((self.root / "measured").read_text(), "11")

    def test_require_a_measurer_path_only_for_frozen_writes_that_need_it(self):
        path = MODULE + ".lean"
        (self.root / path).parent.mkdir(parents=True)
        (self.root / path).write_text(HEADER)
        self.native_fixture([path], "scoped report.json")
        state = self.root / "Golden/Frozen/state" / (path + ".json")
        report = ["--candidate-lean-report", "scoped report.json"]
        add = ["ledger-align", "--add", path, *report]
        repin = ["ledger-align", "--selector", path, *report]
        refresh = ["ledger-align", "--refresh-annotations", *repin[1:]]
        key = "STRATALINT_FROZEN_REFRESH_MEASURER"
        tool = Path(self.env.pop(key))
        tool.write_text(tool.read_text() + '\nopen("measured", "a").write("1")\n')
        used = self.root / "measured"
        override = self.root / "other agent"
        self.env.pop("TRURETURING_AGENT_SCRIPTS_ROOT", None)
        for root in (self.root, self.root / "build/agent-scripts", override):
            legacy = root / "tools/scripts/agent/frozen-dependencies.sh"
            legacy.parent.mkdir(parents=True)
            legacy.write_text("echo legacy >> measured\nexit 71\n")

        for value in (None, "", tool.name):
            if value is not None:
                self.env[key] = value
            message, _ = self.run_command(*add, status=2)
            self.assertFalse(used.exists())
            self.assertFalse(state.exists())
            self.assertIn(key, message)
        self.env[key] = str(tool)
        self.run_command(*add)
        self.assertEqual(used.read_text(), "1")
        before = state.stat().st_ino, state.read_bytes()
        del self.env[key]
        self.run_command(*repin)
        self.assertIn("unchanged=1", self.stdout)
        for root in (None, override):
            if root:
                self.env["TRURETURING_AGENT_SCRIPTS_ROOT"] = str(root)
            self.assertIn(key, self.run_command(*refresh, status=2)[0])
            self.assertEqual((state.stat().st_ino, state.read_bytes()), before)
        self.assertEqual(used.read_text(), "1")
        self.env[key] = str(tool.relative_to(self.root))
        self.run_command(*refresh)
        self.assertEqual(used.read_text(), "11")
        self.assertEqual((state.stat().st_ino, state.read_bytes()), before)

    def test_research_first_freeze_uses_explicit_report_without_dotnet(self):
        path = MODULE + ".lean"
        (self.root / path).parent.mkdir(parents=True)
        (self.root / path).write_text(HEADER)
        self.native_fixture([path], "scoped report.json")
        args = ["ledger-align", "--add", path, "--candidate-lean-report", "scoped report.json"]
        state = self.root / "Golden/Frozen/state" / (path + ".json")
        self.env["DROP_WRITE"] = "1"
        self.assertIn("verification failed", self.run_command(*args, status=2)[0])
        self.assertFalse(state.exists())
        del self.env["DROP_WRITE"]
        self.assertEqual(self.run_command(*args)[1], [])
        self.assertIn("added=1", self.stdout)
        self.assertEqual(json.loads(state.read_bytes())["declarations"], [])
        original = state.read_bytes()
        (self.root / path).write_text("prelude\n")
        self.assertIn("verification failed", self.run_command(*args, status=2)[0])
        self.assertEqual(state.read_bytes(), original)
        self.assertEqual(self.run_command(*args[:-1], status=2)[1], [])
        self.assertEqual(self.run_command("ledger-align", "--refresh-annotations", status=2)[1], [])


if __name__ == "__main__":
    unittest.main()
