"""Exercise the released driver using independent children and their observed calls."""
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import unittest

TARGETS = [
    "regInspector/LeanInformationAuditRegTests", "regInspector/compiledJudgeTests",
    "leanInspector/reportInspector", "leanInspector/inputDiscovery",
]
CAPACITY = ["-B", "-m", "unittest", "test_typed_capacity", "-v"]


def child():
    program = Path(sys.argv[0]).name
    arguments = sys.argv[1:]
    record = [program, os.getcwd(), os.environ["PWD"], os.environ["OLDPWD"], arguments]
    with Path(os.environ["CALLS"]).open("a") as stream:
        stream.write(json.dumps(record) + "\n")
    assert os.environ["INHERITED"] == "value with spaces"
    if program == "make":
        assert sys.stdin.read() == "inherited stdin\n"
    print(program + " stdout")
    print(program + " stderr", file=sys.stderr)
    if os.environ.get("FAIL") == program:
        if os.environ["EXIT"] == "signal":
            os.kill(os.getpid(), signal.SIGTERM)
        return int(os.environ["EXIT"])
    return 0


class Driver(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name).resolve()
        self.host = self.base / "host with spaces"
        self.tests = self.host / "tools/lean-inspector/tests"
        self.tests.mkdir(parents=True)
        self.caller = self.base / "caller"
        self.caller.mkdir()
        self.bin = self.base / "bin"
        self.bin.mkdir()
        for name in ("make", "bash", "python3"):
            script = self.bin / name
            script.write_text("#!" + sys.executable + "\n" + Path(__file__).read_text())
            script.chmod(0o755)
        self.calls = self.base / "calls"
        self.env = dict(PATH=str(self.bin), PWD=str(self.caller), OLDPWD=str(self.base),
                        CALLS=str(self.calls), INHERITED="value with spaces")

    def invoke(self, argv=(), **env):
        self.calls.unlink(missing_ok=True)
        return subprocess.run([BINARY, *argv], cwd=self.caller, env=self.env | env,
                              input="inherited stdin\n", text=True, capture_output=True)

    def compare(self, charged=False, count=3, code=0, **env):
        result = self.invoke(["--host-root", "../host with spaces"], **env)
        self.assertEqual(result.returncode, code, result)
        rows = [json.loads(line) for line in self.calls.read_text().splitlines()]
        prefix = ([str(self.host / "tools/scripts/workflow/ci_compute.py"), "run", "--", "python3"]
                  if charged else [])
        expected = [
            ["make", str(self.caller), str(self.caller), str(self.base),
             ["-C", str(self.host), "lean", "LEAN_TARGETS=" + " ".join(TARGETS)]],
            ["bash", str(self.host), str(self.host), str(self.caller),
             ["tools/scripts/worktree/lean-cache-run.sh", "lake", "-d", "tools/lean-inspector-reg",
              "env", ".lake/build/lean-inspector/reg/bin/compiledJudgeTests"]],
            ["python3", str(self.tests), str(self.tests), str(self.host), prefix + CAPACITY],
        ]
        self.assertEqual(rows, expected[:count])
        for row in rows:
            if env.get("EXIT") != "signal" or row[0] != env.get("FAIL"):
                self.assertIn(row[0] + " stdout", result.stdout)
            self.assertIn(row[0] + " stderr", result.stderr)

    def test_budget(self):
        for budget, active, charged in [(None, None, False), ("", "0", False),
                                        ("with spaces", None, True), ("x", "1", False),
                                        ("x", "01", True)]:
            with self.subTest(budget=budget, active=active):
                env = {}
                if budget is not None:
                    env["STRATALINT_CI_COMPUTE_BUDGET"] = budget
                if active is not None:
                    env["STRATALINT_CI_COMPUTE_ACTIVE"] = active
                self.compare(charged, **env)

    def test_stop_and_status(self):
        for name, count, status in [("make", 1, "7"), ("bash", 2, "124"), ("python3", 3, "41"),
                                    ("bash", 2, "signal")]:
            with self.subTest(child=name, status=status):
                self.compare(count=count, code=143 if status == "signal" else int(status),
                             FAIL=name, EXIT=status)

    def test_cli(self):
        for args in [["--print-lean-targets"], ["--host-root", "absent", "--print-lean-targets"],
                     ["--print-lean-targets", "--host-root", "absent"]]:
            result = self.invoke(args)
            self.assertEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "\n".join(TARGETS) + "\n")
            self.assertFalse(self.calls.exists())
        for args in [[], ["--host-root"], ["--host-root", ""], ["wrong"], ["--host-root", "--help"]]:
            self.assertEqual(self.invoke(args).returncode, 2)
        for flag in ["--version", "--help"]:
            self.assertEqual(self.invoke([flag]).returncode, 0)

    def test_host_and_children(self):
        self.assertEqual(self.invoke(["--host-root", "missing"]).returncode, 1)
        (self.bin / "make").unlink()
        self.assertEqual(self.invoke(["--host-root", str(self.host)]).returncode, 127)
        (self.bin / "make").write_text("exit 0")
        self.assertEqual(self.invoke(["--host-root", str(self.host)]).returncode, 126)


if __name__ == "__main__":
    if Path(sys.argv[0]).name in ("make", "bash", "python3"):
        raise SystemExit(child())
    BINARY = str(Path(sys.argv.pop(1)).resolve())
    unittest.main()
