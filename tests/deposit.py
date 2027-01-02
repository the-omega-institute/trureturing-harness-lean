"""Exercise deposit orchestration with the native ledger and mocked command boundaries."""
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

    def test_repin_validates_both_measurements_before_writing_any_owner(self):
        paths = [f"D5/M{i:02}.lean" for i in range(17)]
        (self.root / "D5").mkdir()
        for path in paths:
            (self.root / path).touch()
        self.native_fixture(paths, "report.json")
        report = self.root / "report.json"
        rows = json.loads(report.read_bytes())
        key = "ns(n0,1:A)"

        def address(data):
            return "sha256:" + hashlib.sha256(b"trureturing:statement:v1\0" + data).hexdigest()

        def encode(value):
            return json.dumps(value, sort_keys=True).encode() + b"\n"

        old = dict(statement_id="sha256:" + "a" * 64, declarations=[
            dict(declaration_name_key=key, kind="def", libraries=["Init"], axioms=[])])
        state = self.root / "Golden/Frozen/state"
        (state / "D5").mkdir(parents=True)
        files = [state / (path + ".json") for path in paths]
        for row, record in zip(rows["modules"], files):
            doc = dict(declaration_name_key=key, kind="def", module_path=row["source_path"],
                       schema="declaration-statement-v1", statement_material="T")
            row["declarations"] = [dict(name="A", name_key=key, kind="def", type_sha256=address(b"T"),
                                        statement_id=address(encode(doc)), include_in_statement=True, axioms=[])]
            record.write_text(json.dumps(old, separators=(",", ":")) + "\n")
        report.write_bytes(encode(rows))
        with zipfile.ZipFile(str(report) + ".materials.zip", "w") as archive:
            archive.writestr(address(b"T").replace(":", "/"), "T")
        tool = self.bin / "measure"
        tool.write_text(f"#!{sys.executable}\n" + r"""
import json, os, sys
from pathlib import Path
assert sys.argv[1] == "measure-dependencies"
names = json.loads(Path(sys.argv[2]).read_bytes())
with open("batches", "a") as log:
    print(json.dumps(names), file=log)
print("measured", flush=True)
fault = os.getenv("LAST_BATCH") if len(names) == 1 else None
if fault == "exit":
    sys.exit(7)
row = dict(nameKey="ns(n0,1:A)", kind="def", includeInStatement=True, axioms=[],
           statementTypeAddress=""" + repr(address(b"T")) + r""", libraries=["Mathlib"])
reply = json.dumps([dict(module=n, strictEligible=False, declarations=[row]) for n in names])
if fault == "duplicate":
    reply = reply.replace('"module":', '"module":"D5.M16","module":')
Path(sys.argv[3]).write_text("[]" if fault == "missing" else reply)
""")
        args = ["ledger-align", "--candidate-lean-report", "report.json"]
        for path in reversed(paths):
            args.extend(["--selector", path])
        names = [row["module"] for row in rows["modules"]]
        before = [(f.stat().st_ino, f.read_bytes()) for f in files]
        self.env.pop("LAST_BATCH", None)
        del self.env["STRATALINT_FROZEN_REFRESH_MEASURER"]
        self.assertIn("STRATALINT_FROZEN_REFRESH_MEASURER", self.run_command(*args, status=2)[0])
        self.assertEqual([(f.stat().st_ino, f.read_bytes()) for f in files], before)
        self.env["STRATALINT_FROZEN_REFRESH_MEASURER"] = str(tool)
        for fault, reason in [("exit", "measurement exited 7"), ("missing", "missing modules"),
                              ("duplicate", "duplicate field")]:
            self.env["LAST_BATCH"] = fault
            message, _ = self.run_command(*args, status=2)
            self.assertIn(reason, message)
            self.assertIn("measured", message)
            self.assertNotIn("measured", self.stdout)
            self.assertEqual(self.read_calls("batches"), [names[:16], names[16:]])
            self.assertEqual([(f.stat().st_ino, f.read_bytes()) for f in files], before)
        del self.env["LAST_BATCH"]
        self.run_command(*args)
        self.assertIn("changed=17", self.stdout)
        self.assertEqual(self.read_calls("batches"), [names[:16], names[16:]])
        for record in files:
            self.assertEqual(json.loads(record.read_bytes())["declarations"][0]["libraries"], ["Mathlib"])
        self.run_command(*args)
        self.assertIn("unchanged=17", self.stdout)
        self.assertEqual(self.read_calls("batches"), [])

        # An unchanged pin still requires a match with the official statement.
        stale = json.loads(files[0].read_bytes())
        stale["declarations"][0]["strict_omega"] = dict(
            declaration_name_key=key, kind="def", statement_type_address=address(b"S"),
            official_statement_type_address=address(b"wrong"), libraries=[], axioms=[])
        files[0].write_text(json.dumps(stale, separators=(",", ":")) + "\n")
        current = files[0].read_bytes()
        self.assertIn("official statement address", self.run_command(*args, status=2)[0])
        self.assertEqual(files[0].read_bytes(), current)
        self.assertEqual(self.read_calls("batches"), [])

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
