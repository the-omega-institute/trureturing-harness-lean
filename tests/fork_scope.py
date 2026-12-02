"""Exercise fork scope from the native command with real Git and worktree files."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


BINARY = Path(sys.argv.pop(1)).resolve()

# These literals also drive the native admission checks in the CLI crate.
ACCEPTED_INPUT = "D5.Old"
REJECTED_INPUTS = ["D5", "Reg", "", "D5.*", "D5.x-y", "D5.1a", "Reg.汉", "../D5.Old"]



class ForkScope(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="fork scope ")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.git("init", "-q")
        self.write("D5/Old.lean")
        self.write("Blueprint/D5/Old.scribe.cs")
        self.git("add", ".")
        self.git("-c", "user.name=test", "-c", "user.email=t@example.org", "commit", "-qm", "baseline")
        self.base = self.git("rev-parse", "HEAD").strip()

    def write(self, path, content="fixture"):
        item = self.root / path
        item.parent.mkdir(parents=True, exist_ok=True)
        item.write_text(content)

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True)

    def select(self, *modules, error=None):
        result = subprocess.run([BINARY, self.base, *modules], cwd=self.root,
                                capture_output=True, text=True)
        if error:
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
            self.assertIn(error, result.stderr)
        else:
            self.assertEqual(result.returncode, 0, result.stderr)
            return json.loads(result.stdout)

    def test_commit_untracked_mirrors_and_blueprint_paths(self):
        self.write("D5/Old.lean", "contribution")
        self.git("-c", "user.name=test", "-c", "user.email=t@example.org", "commit", "-qam", "change")
        self.write("D5/New.lean")
        self.write("Blueprint/D5/New.scribe.cs")
        self.write("Reg/D5/New.lean")
        self.write("Blueprint/changed only.md")
        self.write("notes.txt")
        result = self.select()
        self.assertEqual(result["roots"], ["D5/New.lean", "D5/Old.lean", "Reg/D5/New.lean"])
        self.assertEqual(result["paths"], sorted(result["roots"] + [
            "Blueprint/D5/New.scribe.cs", "Blueprint/D5/Old.scribe.cs", "Blueprint/changed only.md"]))

    def test_registration_and_explicit_unchanged_paths(self):
        self.assertEqual(self.select(ACCEPTED_INPUT)["roots"], ["D5/Old.lean"])
        self.write("Reg/D5/Old.lean")
        self.write("Reg/Standalone.lean")
        expected = ["D5/Old.lean", "Reg/D5/Old.lean", "Reg/Standalone.lean"]
        for modules in ([], ["Reg.D5.Old"], ["D5.Old", "D5.Old"]):
            result = self.select(*modules)
            self.assertEqual(result["roots"], expected)
            self.assertIn("Blueprint/D5/Old.scribe.cs", result["paths"])

    def test_rejections(self):
        self.select(error="no Lean targets")
        for module in REJECTED_INPUTS:
            self.select(module, error="expected an explicit D5/Reg dotted module")
        self.write("D5/New.lean")
        self.select(error="missing Blueprint Scribe: Blueprint/D5/New.scribe.cs")
        (self.root / "D5/New.lean").unlink()
        (self.root / "D5/Old.lean").unlink()
        self.select(error="missing/deleted Lean input requires separate review: D5/Old.lean")


if __name__ == "__main__":
    unittest.main()
