"""Exercise the released cache selector using the archive's actual Inspector sources."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile
import unittest

PAYLOAD = Path(sys.argv.pop(1)).resolve()
BINARY = PAYLOAD / "trureturing-compiled-judge-runtime"


class CacheScopeTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        self.selection = self.root / "selection.json"
        for name in ("lakefile.toml", "Reg/lakefile.toml"):
            file = self.root / name
            file.parent.mkdir(exist_ok=True)
            package = "reg" if name.startswith("Reg/") else "host"
            build = "../.lake/build/reg" if package == "reg" else ".lake/build"
            file.write_text(f'name = "{package}"\nbuildDir = "{build}"\n')

    def select(self, plan, *, report=False, env=None):
        source = self.root / "scope.json"
        source.write_text(json.dumps(plan))
        args = [BINARY, "cache-scope", self.root, source]
        if report:
            args += ["--report-selection", self.selection]
        return subprocess.run(args, capture_output=True, text=True, env=env)

    def test_empty_plan(self):
        result = self.select(dict(targets=[], programs=[], cache_suites=[]), report=True)
        self.assertEqual((result.returncode, result.stdout), (0, ""), result.stderr)
        self.assertEqual(self.selection.read_bytes(), b'{"roots": [], "members": []}\n')

    def test_legacy_plan_preserves_direct_modules(self):
        result = self.select(dict(targets=["D5.Root"], programs=["D5.Root", "A.Main"]))
        self.assertEqual((result.returncode, result.stdout), (0, "A.Main D5.Root\n"), result.stderr)
        self.assertFalse(self.selection.exists())

    def test_compiled_suite_reads_published_sources(self):
        result = self.select(dict(targets=[], programs=[], cache_suites=["compiled-audit"]))
        self.assertEqual(result.returncode, 0, result.stderr)
        names = result.stdout.split()
        self.assertEqual(names, sorted(set(names)))
        self.assertIn("LeanInformationAuditRegTests.CompiledCalculations", names)
        self.assertGreater(len(names), 10)
        self.assertFalse((self.root / "tools").exists())

    def test_invalid_report_registration_preserves_the_input_error_exit(self):
        (self.root / "D5").mkdir()
        (self.root / "D5/Root.lean").write_text("theorem sample : True := trivial\n")
        (self.root / "lean-report-inputs.json").write_text('{"unknown": true}\n')
        commands = {
            "dotnet": 'import json; print(json.dumps(["D5.Root"]))',
            "lean": ('import sys,json; rows=[{"errors": [], "result": {"imports": []}} for line in sys.stdin]; '
                     'print(json.dumps({"imports": rows}))'),
        }
        for name, body in commands.items():
            file = self.root / name
            file.write_text("#!" + sys.executable + "\n" + body + "\n")
            file.chmod(0o755)
        self.selection.write_text("previous report")
        env = os.environ | {"PATH": str(self.root) + os.pathsep + os.environ["PATH"]}
        result = self.select(dict(targets=["D5.Root"], programs=[], cache_suites=[]), report=True, env=env)
        self.assertEqual((result.returncode, result.stdout), (2, ""), result.stderr)
        self.assertIn("lean-report-inputs.json: declaration", result.stderr)
        self.assertEqual(self.selection.read_text(), "previous report")

    def test_unregistered_inputs_do_not_replace_existing_selection(self):
        self.selection.write_text("prior selection")
        for plan, message in (
            (dict(targets=["not/a/module"], programs=[]), "invalid Lean module"),
            (dict(targets=[], programs=[], cache_suites=["other"]), "unknown Lean cache suites"),
            (dict(targets=[], programs=["D5.Absent"], cache_suites=[]), "Lean cache roots missing"),
        ):
            with self.subTest(message=message):
                result = self.select(plan, report=True)
                self.assertEqual((result.returncode, result.stdout), (2, ""))
                self.assertIn(message, result.stderr)
                self.assertEqual(self.selection.read_text(), "prior selection")


if __name__ == "__main__":
    unittest.main()
