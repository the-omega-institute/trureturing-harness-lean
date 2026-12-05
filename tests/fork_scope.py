"""Exercise fork scope from the native command with real Git and worktree files."""
import json
import os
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


    def test_contribution_requires_a_linked_worktree_and_protected_ancestor(self):
        def check(directory, rev):
            return subprocess.run([BINARY, "check", "--repository", directory, "--base", rev],
                                  text=True, capture_output=True)
        for args, expected in [(["--help"], 0), ([], 2), (["--unknown"], 2)]:
            completed = subprocess.run([BINARY, "check", *args], capture_output=True)
            self.assertEqual(completed.returncode, expected)
        equals = subprocess.run([BINARY, "check", "--repository=" + str(self.root),
                                 "--base=" + self.base], capture_output=True)
        self.assertEqual(equals.returncode, 1)
        self.assertIn(b"use a linked worktree", equals.stderr)
        main = check(self.root, self.base)
        self.assertEqual(main.returncode, 1)
        self.assertIn("use a linked worktree", main.stderr)
        linked = self.root / "linked"
        self.git("worktree", "add", "-q", "--detach", linked, self.base)
        self.write("next", "new commit")
        self.git("add", "next")
        self.git("-c", "user.name=test", "-c", "user.email=t@example.org", "commit", "-qm", "next")
        future = check(linked, self.git("rev-parse", "HEAD").strip())
        self.assertEqual(future.returncode, 1)
        self.assertIn("protected base must be an ancestor", future.stderr)

    def test_contribution_invokes_host_components_and_preserves_failure(self):
        with tempfile.TemporaryDirectory(prefix="fork runner ") as work:
            scratch = Path(work)
            host, bin_dir = scratch / "host", scratch / "bin"
            self.git("worktree", "add", "-q", "--detach", host, self.base)
            bin_dir.mkdir()
            make = bin_dir / "make"
            make.write_text("#!/bin/sh\nprintf '%s\\n' \"$@\" >> \"$TEST_CALLS\"\n")
            make.chmod(0o755)
            mise = bin_dir / "mise"
            mise.write_text("""#!/usr/bin/env python3
import json, os, pathlib, sys
args = sys.argv[1:]
if "which" in args:
    assert os.environ["MISE_OVERRIDE_CONFIG_FILENAMES"] == "reg-interface.toml"
    print(os.path.join(os.environ["TEST_SCRATCH"], "inventory"))
elif "lean-inputs" in args:
    assert pathlib.Path(args[-1]).read_bytes().split(bytes([0])) == [
        b"Blueprint/D5/Old.scribe.cs", b"D5/Old.lean", b""]
    print("D5.Old")
elif "fork-audit" in args:
    request = json.loads(pathlib.Path(args[-1]).read_bytes())
    assert request["Roots"] == ["D5/Old.lean"]
    assert (pathlib.Path(request["Baseline"]) / "D5/Old.lean").read_text() == "fixture"
    assert os.environ["SCRIBE_LEAN_INTERFACE_INVENTORY"].endswith("/inventory")
    assert request["Report"].endswith("/.lake/build/stratalint/scoped-lean-report.json")
    sys.exit(int(os.environ.get("TEST_AUDIT_EXIT", "0")))
elif "http:trureturing-fork-scope" in args:
    os.execv(os.environ["TEST_BINARY"], [os.environ["TEST_BINARY"], *args[args.index("--") + 2:]])
else:
    raise RuntimeError(args)
""")
            mise.chmod(0o755)
            dotnet = bin_dir / "dotnet"
            dotnet.write_text("#!/bin/sh\nexit 0\n")
            dotnet.chmod(0o755)
            env = dict(os.environ, PATH=str(bin_dir) + os.pathsep + os.environ["PATH"],
                       TEST_SCRATCH=work, TEST_BINARY=str(BINARY), TEST_CALLS=str(scratch / "calls"))
            args = [BINARY, "check", "--repository", host, "--base", self.base, "--module", ACCEPTED_INPUT]
            def run(**extra):
                return subprocess.run(args, env=env | extra, text=True, capture_output=True)
            removed = run()
            self.assertEqual(removed.returncode, 1)
            self.assertIn("missing required fork audit pin", removed.stderr)
            for name in ("Meta/fork-audit/mise.toml", ".config/mise/conf.d/reg-interface.toml"):
                path = host / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            for separate_pins in (False, True):
                if separate_pins:
                    for name in (".config/mise/conf.d/fork-scope.toml", "Meta/fork-scribe-inputs/mise.toml"):
                        path = host / name
                        path.parent.mkdir(parents=True, exist_ok=True)
                        path.touch()
                accepted = run()
                self.assertEqual(accepted.returncode, 0, accepted.stderr)
                self.assertIn("FORK_CHECK_OK base=" + self.base + " targets=D5.Old", accepted.stdout)
            recorded = (scratch / "calls").read_text().splitlines()
            self.assertEqual([v for v in recorded if v in
                              ("emit", "lean-report-prepare", "lean-report-scoped")],
                             ["emit", "lean-report-prepare", "lean-report-scoped"] * 2)
            refused = run(TEST_AUDIT_EXIT="2")
            self.assertEqual(refused.returncode, 1)
            self.assertNotIn("FORK_CHECK_OK", refused.stdout)
            self.assertIn("FORK_CHECK_FAILED", refused.stderr)


if __name__ == "__main__":
    unittest.main()
