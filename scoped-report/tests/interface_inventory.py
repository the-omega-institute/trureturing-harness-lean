"""Exercise the released inventory CLI with real Git objects and supplied Lake observations."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

BINARY = Path(sys.argv.pop(1)).resolve()
PACKAGE = Path(".lake/packages/leanInspectorInterface")
SOURCE = Path("tools/lean-inspector-interface/LeanInformationAuditInterface/Entry.lean")
ORIGIN = "https://github.com/the-omega-institute/trureturing-harness-lean"

class InterfaceInventory(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.checkout = self.root / PACKAGE
        self.source = self.checkout / SOURCE
        self.source.parent.mkdir(parents=True)
        self.source.write_text("def entry := 1\n")
        config = self.checkout / "reg-interface/lakefile.lean"
        config.parent.mkdir()
        config.write_bytes((Path(__file__).resolve().parents[2] / "reg-interface/lakefile.lean").read_bytes())
        def git(*args):
            return subprocess.check_output(["git", "-C", self.checkout, *args], text=True).strip()
        git("init", "-q")
        git("remote", "add", "origin", ORIGIN)
        git("add", ".")
        git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.org", "commit", "-qm", "fixture")
        rev = git("rev-parse", "HEAD")
        self.dep = dict(name="leanInspectorInterface", type="git", inherited=False, url=ORIGIN,
                        configFile="lakefile.lean", subDir="reg-interface", rev=rev, inputRev=rev)
        (self.root / "Reg").mkdir()
        self.manifest = self.root / "Reg/lake-manifest.json"
        self.manifest.write_text(json.dumps(dict(packagesDir="../.lake/packages", packages=[self.dep])))
        self.olean = self.root / ".lake/build/lean-inspector/reg-interface/lib/lean/LeanInformationAuditInterface/Entry.olean"
        self.observation = self.root / "Reg/observations.json"
        self.observation.write_text(json.dumps([[str(self.source), str(self.olean)]]))
        programs = self.root / "test-bin"
        programs.mkdir()
        lake = programs / "lake"
        lake.write_text('#!/bin/sh\n[ "$*" = "script run leanInspectorInterface/interfacePaths LeanInformationAuditInterface.Entry" ] || exit 1\ncat observations.json\n')
        lake.chmod(0o755)
        self.env = {**os.environ, "PATH": str(programs) + os.pathsep + os.environ["PATH"]}

    def run_inventory(self, ok):
        result = subprocess.run([BINARY, self.root], env=self.env, text=True, capture_output=True, timeout=20)
        self.assertEqual(result.returncode == 0, ok, result.stderr)
        if ok:
            return json.loads(result.stdout)
        self.assertEqual(result.stdout, "")

    def prepare_omega_layout(self):
        root_manifest = self.root / "lake-manifest.json"
        root_manifest.write_text(json.dumps(dict(packages=[])))
        host = dict(name="trureturing", type="path", dir="..", inherited=False,
                    configFile="lakefile.toml", manifestFile="lake-manifest.json")
        declaration = 'name="reg"\npackagesDir="../.lake/packages"\n[[require]]\nname="trureturing"\npath=".."\n[[require]]\nname="leanInspectorInterface"\n'
        self.dep.update(manifestFile="lake-manifest.json")
        def select(entry, suffix):
            self.manifest.write_text(json.dumps(dict(packagesDir="../.lake/packages", packages=[host, entry])))
            (self.root / "Reg/lakefile.toml").write_text(declaration + suffix)
        current_rev = self.dep["rev"]
        select(self.dep, f'git="{ORIGIN}"\nrev="{current_rev}"\nsubDir="reg-interface"\n')
        # Both layouts exist on disk, only the selected package supplies plan inputs.
        old = self.root / SOURCE
        old.parent.mkdir(parents=True)
        old.write_text("def entry := 0\n")
        old_config = self.root / "tools/lean-inspector-interface/lakefile.toml"
        old_config.write_text('name="leanInspectorInterface"\nbuildDir="../../.lake/build/lean-inspector/interface"\n')
        fake_lake = self.root / "test-bin/lake"
        existing = fake_lake.read_text()
        fake_lake.write_text(existing.replace("#!/bin/sh\n", """#!/bin/sh
if [ "$1" = translate-config ] && [ "$2" = toml ]; then
    echo 'name="leanInspectorInterface"' > "$3"
    exit 0
fi
"""))
        return select, old_config

    def test_omega_layout_uses_active_git_then_archive(self):
        select, old_config = self.prepare_omega_layout()

        def layout():
            return json.loads(subprocess.check_output([BINARY, "--omega-layout", self.root], env=self.env))
        selected = layout()
        self.assertEqual(selected["source_files"], {"LeanInformationAuditInterface.Entry": (PACKAGE / SOURCE).as_posix()})
        self.assertEqual(selected["configuration_inputs"], [(PACKAGE / "reg-interface/lakefile.lean").as_posix()])
        self.assertEqual(selected["lakefile"], 'name="leanInspectorInterface"\n')
        self.assertEqual((self.root / selected["library"]).resolve(), self.olean.parents[1])
        legacy = dict(name="leanInspectorInterface", type="path", inherited=False,
                      dir="../tools/lean-inspector-interface", configFile="lakefile.toml",
                      manifestFile="lake-manifest.json")
        select(legacy, 'path="../tools/lean-inspector-interface"\n')
        rolled_back = layout()
        self.assertEqual(rolled_back["source_files"], {"LeanInformationAuditInterface.Entry": SOURCE.as_posix()})
        self.assertEqual(rolled_back["lakefile"], old_config.read_text())
        self.assertEqual((self.root / rolled_back["library"]).resolve(),
                         self.root / ".lake/build/lean-inspector/interface/lib/lean")

    def test_host_headers_validate_source_ownership_and_lean_observations(self):
        self.prepare_omega_layout()
        def git(*args):
            subprocess.run(["git", "-C", self.root, *args], check=True)
        def source(path, body=""):
            path = self.root / path
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(body)
        git("init", "-q")
        source(".config/mise/conf.d/reg-interface.toml")
        source("D5/Tracked.lean")
        source("Reg/Removed.lean")
        git("add", "D5", "Reg/Removed.lean")
        (self.root / "Reg/Removed.lean").unlink()
        for name in ("src/Reg/Untracked.lean", "src/Other/Ignore.lean", "Reg/lakefile.lean",
                     "Trureturing.lean", "D5/Ignored.lean"):
            source(name)
        source(".gitignore", "D5/Ignored.lean\n")
        parser = self.root / "test-bin/lean"
        parser.write_text("""#!/usr/bin/env python3
import json, os, sys
assert sys.argv[1:] == ["--deps-json", "--stdin"]
rows = [{"errors": [], "result": {"imports": [{"module": item.strip()}, {"module": "OmegaMath.Base"}]}}
        for item in sys.stdin]
case = os.environ.get("HEADER_TEST")
if case == "short":
    rows.pop()
elif case == "long":
    rows.append(rows[-1])
elif case == "error":
    rows[0] = {"result": None, "errors": ["unexpected import"]}
elif case == "failed":
    sys.exit(6)
print(json.dumps({"imports": rows}))
""")
        parser.chmod(0o755)
        def invoke(case=""):
            return subprocess.run([BINARY, "--omega-host-headers", self.root],
                                  env=self.env | {"HEADER_TEST": case}, capture_output=True,
                                  text=True, timeout=20)
        response = invoke()
        self.assertEqual(response.returncode, 0, response.stderr)
        paths = {"D5.Tracked": "D5/Tracked.lean", "Reg.Untracked": "src/Reg/Untracked.lean",
                 "Trureturing": "Trureturing.lean", "LeanInformationAuditInterface.Entry": (PACKAGE / SOURCE).as_posix()}
        self.assertEqual(json.loads(response.stdout), {name: sorted([file, "OmegaMath.Base"]) for name, file in paths.items()})
        for case, diagnostic in (("short", "expected 4"), ("long", "expected 4"),
                                 ("error", "invalid Lean module header for D5.Tracked"), ("failed", "Lean header parser failed")):
            with self.subTest(case=case):
                response = invoke(case)
                self.assertNotEqual(response.returncode, 0)
                self.assertEqual(response.stdout, "")
                self.assertIn(diagnostic, response.stderr)
        source("src/D5/Tracked.lean")
        response = invoke()
        self.assertNotEqual(response.returncode, 0)
        self.assertEqual(response.stdout, "")
        self.assertIn("ambiguous module ownership: D5.Tracked", response.stderr)

    def test_cold_then_warm(self):
        self.assertFalse(self.olean.parent.exists())
        expected = self.run_inventory(True)
        self.assertEqual(expected["sources"], [(PACKAGE / SOURCE).as_posix()])
        self.assertEqual(expected["build"], "lean-inspector/reg-interface")
        self.assertEqual(expected["config_dir"], (PACKAGE / "reg-interface").as_posix())
        self.olean.parent.mkdir(parents=True)
        self.olean.touch()
        self.assertEqual(self.run_inventory(True), expected)

    def test_old_source_and_output(self):
        old = self.root / SOURCE
        old.parent.mkdir(parents=True)
        old.write_bytes(self.source.read_bytes())
        self.observation.write_text(json.dumps([[str(old), str(self.olean)]]))
        self.run_inventory(False)
        self.observation.write_text(json.dumps([[str(self.source), str(self.root / "old.olean")]]))
        self.run_inventory(False)

    def test_changed_missing_and_extra_source(self):
        original = self.source.read_bytes()
        self.source.write_bytes(original + b"-- changed\n")
        self.run_inventory(False)
        self.source.unlink()
        self.run_inventory(False)
        self.source.write_bytes(original)
        self.source.with_name("Untracked.lean").touch()
        self.run_inventory(False)

    def test_wrong_revision_and_duplicate_entry(self):
        self.manifest.write_text(json.dumps(dict(packagesDir="../.lake/packages", packages=[self.dep, self.dep])))
        self.run_inventory(False)
        self.dep.update(rev="a" * 40, inputRev="a" * 40)
        self.manifest.write_text(json.dumps(dict(packagesDir="../.lake/packages", packages=[self.dep])))
        self.run_inventory(False)

if __name__ == "__main__":
    unittest.main()
