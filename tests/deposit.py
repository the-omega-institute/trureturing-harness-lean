"""Exercise the released deposit orchestration against Git, Make and ledger interfaces."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

PROGRAM = Path(sys.argv.pop(1)).resolve()
MODULE = "D5/S0/Example"
GID = MODULE + ".result"
# Distinguish a ledger miss from launcher and infrastructure errors.
QUERY_CASES = "0:0:present 0:1:present 1:0:absent 1:1:2 2:0:2 9:1:9"


class DepositCommand(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="deposit fixture ")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.bin = self.root / "bin"
        self.bin.mkdir()
        self.env = os.environ.copy()
        for name in ["ATOM_ID", "FAIL_STEP", "QUERY", "DROP_WRITE", "STRATALINT_LEAN_REPORT"]:
            self.env.pop(name, None)
        self.env["PATH"] = f"{self.bin}:{self.env['PATH']}"
        for name in ["dotnet", "make", "python3"]:
            shim = self.bin / name
            shim.write_text(f"#!{sys.executable}\n" + r"""
from pathlib import Path
import json, os, sys
name = Path(sys.argv[0]).name
args = sys.argv[1:]
if name == "dotnet":
    assert args[:6] == ["run","--project","tools/StrataLint.Cli/StrataLint.Cli.csproj",
                        "--configuration","Release","--"]
    step = args[6]
elif name == "make":
    step = args[0]
else:
    step = "historic-tools"
entry = [step, args, os.getenv("STRATALINT_LEAN_REPORT")]
if step == "emit":
    manifest = Path(args[1].removeprefix("PATHS="))
    entry.append(manifest.read_bytes().hex())
with open("calls.jsonl", "a") as file:
    file.write(json.dumps(entry) + "\n")
if os.environ.get("FAIL_STEP") == step:
    sys.exit(17)
if step == "ledger-frozen":
    if "QUERY" in os.environ:
        status, diagnostic = os.environ["QUERY"].split(":")
        if diagnostic == "1": print("ledger diagnostic",file=sys.stderr)
        sys.exit(int(status))
    sys.exit(0 if Path("frozen").exists() else 1)
if step == "ledger-align" and not os.getenv("DROP_WRITE"):
    Path("frozen").touch()
""")
            shim.chmod(0o755)
        self.git("init", "-q")
        self.git("config", "user.email", "fixture@example.invalid")
        self.git("config", "user.name", "Fixture")
        self.git("commit", "-qm", "empty base", "--allow-empty")
        self.base = self.git("rev-parse", "HEAD")
        path = self.root / (MODULE + ".lean")
        path.parent.mkdir(parents=True)
        path.touch()
        self.mirror = self.root / ("Blueprint/" + MODULE + ".md")
        self.mirror.parent.mkdir(parents=True)
        self.mirror.touch()
        self.program = PROGRAM
        if PROGRAM.suffix == ".sh":
            self.program = self.root / "tools/scripts/workflow/playbook-workflows.sh"
            self.program.parent.mkdir(parents=True)
            shutil.copyfile(PROGRAM, self.program)

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def run_deposit(self, *args, status=0):
        argv = ["/bin/bash", self.program] if self.program.suffix == ".sh" else [self.program]
        result = subprocess.run([*argv, *(args or ["deposit", self.base, GID])],
                                cwd=self.root, env=self.env, text=True, capture_output=True)
        self.assertEqual(result.returncode, status, result)
        file = self.root / "calls.jsonl"
        calls = [json.loads(line) for line in file.read_text().splitlines()] if file.exists() else []
        file.unlink(missing_ok=True)
        return result.stderr, calls

    def test_first_freeze_and_repeat(self):
        pin = self.root / "Meta/tools-release.json"
        pin.parent.mkdir()
        pin.touch()
        for command in ["deposit", "deposit-uncovered"]:
            (self.root/"frozen").unlink(missing_ok=True)
            message, calls = self.run_deposit(command, "HEAD", GID)
            report = ".lake/build/stratalint/delivery-lean-report.json"
            absolute = str(self.root.resolve()/report)
            self.assertTrue(all(row[2] == absolute for row in calls))
            self.assertEqual([c[0] for c in calls], ["lean-report-prepare","lean-report-scoped","historic-tools",
                                                     "deposit-header-check","emit","ledger-frozen","ledger-align","ledger-frozen"])
            self.assertEqual(calls[0][1], ["lean-report-prepare", "LEAN_TARGETS=D5.S0.Example"])
            self.assertEqual(calls[1][1], ["lean-report-scoped","LEAN_TARGETS=D5.S0.Example","LEAN_REPORT="+absolute])
            self.assertEqual(calls[2][1], [".github/scripts/install-tools.py","--cache-revision",self.base])
            self.assertEqual(calls[3][1][6:], ["deposit-header-check","--target",MODULE+".lean","--protected-base",self.base])
            self.assertEqual(bytes.fromhex(calls[4][3]), (MODULE+".lean").encode()+b"\0")
            self.assertFalse(Path(calls[4][1][1].removeprefix("PATHS=")).exists())
            self.assertEqual(calls[6][1][6:], ["ledger-align","--add",MODULE+".lean","--candidate-lean-report",report])
            self.assertIn("PLAYBOOK_DEPOSIT_FROZEN gid="+GID,message)
            message, again = self.run_deposit(command, self.base, GID)
            self.assertNotIn("ledger-align",[c[0] for c in again])
            self.assertIn("module-already-frozen",message)

    def test_invalid_invocations(self):
        for args in [["deposit","HEAD"], ["other","HEAD",GID], ["deposit","HEAD","D5/Absent.result"],
                     ["deposit","HEAD","D5/S0/Example. "], ["deposit","missing-ref",GID]]:
            with self.subTest(args=args):
                _, calls = self.run_deposit(*args,status=2)
                self.assertEqual(calls,[])
        for value in ["", "none", "atom-id"]:
            self.env["ATOM_ID"] = value
            self.assertEqual(self.run_deposit(status=2)[1], [])

    def test_missing_mirror(self):
        self.mirror.unlink()
        message,calls = self.run_deposit(status=1)
        self.assertIn("missing Blueprint mirror", message)
        self.assertEqual(calls,[])
        self.git("add", MODULE+".lean")
        self.git("commit","-qm","tracked module")
        self.run_deposit("deposit","HEAD",GID)

    def test_failed_steps_stop_before_writing(self):
        for step in ["lean-report-prepare","lean-report-scoped","deposit-header-check","emit","ledger-align"]:
            with self.subTest(step=step):
                self.env["FAIL_STEP"] = step
                _,calls = self.run_deposit(status=17)
                self.assertEqual(calls[-1][0],step)
                self.assertFalse((self.root/"frozen").exists())

    def test_membership(self):
        for case in QUERY_CASES.split():
            status, diagnostic, expected = case.split(":")
            self.env["QUERY"] = status+":"+diagnostic
            # With a permanently absent query the post-write membership check also fails.
            code = 0 if expected == "present" else 1 if expected == "absent" else int(expected)
            with self.subTest(case=case):
                message,calls = self.run_deposit(status=code)
                self.assertEqual("ledger-align" in [c[0] for c in calls],expected=="absent")
                self.assertEqual("ledger diagnostic" in message,diagnostic=="1")
                if expected=="absent":self.assertIn("ledger align did not freeze",message)

    def test_writer_did_not_install_record(self):
        self.env["DROP_WRITE"]="1"
        message,calls=self.run_deposit(status=1)
        self.assertIn("ledger align did not freeze",message)
        self.assertEqual([c[0] for c in calls][-2:],["ledger-align","ledger-frozen"])


if __name__ == "__main__":
    unittest.main()
