"""Run offline Reg admission on both supported Lake dependency forms."""

import copy
import json
from pathlib import Path
import subprocess
import sys
import unittest

BINARY = Path(sys.argv.pop(1)).resolve()
URL = "https://github.com/the-omega-institute/trureturing-harness-lean"
REV = "1a" * 20
HEADER = '''name = "reg"
packagesDir = "../.lake/packages"
[[require]]
name = "trureturing"
path = ".."
[[require]]
name = "leanInspectorInterface"
'''
PATH = "../tools/lean-inspector-interface"
GIT = f'git = "{URL}"\nrev = "{REV}"\nsubDir = "reg-interface"\n'


def path(name, directory):
    return dict(name=name, type="path", dir=directory, configFile="lakefile.toml",
                manifestFile="lake-manifest.json", scope="", inherited=False)


def git(name, url):
    return dict(name=name, type="git", url=url, rev=REV, inputRev=REV, subDir=None,
                configFile="lakefile.lean", manifestFile="lake-manifest.json", scope="", inherited=False)


class RegManifest(unittest.TestCase):
    def setUp(self):
        self.declaration = HEADER + GIT
        self.root = [git("omegamath", "https://github.com/the-omega-institute/omegamath")]
        self.rows = [path("trureturing", ".."), dict(git("leanInspectorInterface", URL), subDir="reg-interface"),
                     dict(self.root[0], inherited=True)]

    def run_check(self, accepted, *, rows=None, declaration=None):
        snapshot = dict(root_manifest=json.dumps(dict(packages=self.root)),
                        reg_manifest=json.dumps(dict(packagesDir="../.lake/packages",
                                                     packages=self.rows if rows is None else rows)),
                        reg_lakefile=self.declaration if declaration is None else declaration)
        run = subprocess.run([BINARY], input=json.dumps(snapshot), capture_output=True, text=True)
        self.assertEqual(run.returncode, 0 if accepted else 1, run.stderr)
        self.assertEqual(run.stdout, "")

    def test_git_and_historical_path(self):
        self.run_check(True, rows=list(reversed(self.rows)))
        self.rows[1] = path("leanInspectorInterface", PATH)
        self.run_check(False)
        self.declaration = HEADER + f'path = "{PATH}"\n'
        self.run_check(True)
        self.rows[1]["dir"] = "../other"
        self.run_check(False)

    def test_declaration_and_lock(self):
        for field, value in (("rev", "2" * 40), ("inputRev", "2" * 40), ("subDir", "src"),
                             ("url", "https://example.invalid"), ("configFile", "lakefile.toml"),
                             ("manifestFile", "other.json"), ("inherited", True), ("scope", "other")):
            with self.subTest(field=field):
                rows = copy.deepcopy(self.rows)
                rows[1][field] = value
                self.run_check(False, rows=rows)
        for source in (GIT.replace(URL, "https://example.invalid"), GIT.replace(REV, "main"),
                       GIT.replace(REV, REV.upper()), GIT.replace(REV, "2" * 40),
                       GIT.replace("reg-interface", "other"), GIT + f'path = "{PATH}"\n'):
            with self.subTest(source=source):
                self.run_check(False, declaration=HEADER + source)
        self.run_check(False, declaration=self.declaration + f'[[require]]\nname = "leanInspectorInterface"\n{GIT}')

    def test_uniqueness_and_inherited_pins(self):
        for index in range(len(self.rows)):
            with self.subTest(index=index):
                self.run_check(False, rows=self.rows + [self.rows[index]])
                self.run_check(False, rows=self.rows[:index] + self.rows[index + 1:])
        for field, value in (("rev", "2" * 40), ("url", URL), ("inherited", False)):
            rows = copy.deepcopy(self.rows)
            rows[2][field] = value
            self.run_check(False, rows=rows)
        self.root.append(self.root[0])
        self.run_check(False)

    def test_inherited_git_may_have_no_separate_manifest(self):
        self.rows[2]["manifestFile"] = None
        self.run_check(False)
        self.root[0]["manifestFile"] = None
        self.run_check(True)
        del self.rows[2]["manifestFile"]
        self.run_check(False)

    def test_root_path_inheritance(self):
        self.root.append(path("local", "src/local"))
        self.run_check(True)
        self.rows.append(dict(path("local", "../src/local"), inherited=True))
        self.run_check(True)
        self.rows[-1]["dir"] = "src/local"
        self.run_check(False)


if __name__ == "__main__":
    unittest.main()
