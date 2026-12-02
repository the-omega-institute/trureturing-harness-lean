"""Exercise the released cache-key interface with the pinned Chrono file-key command."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest


BINARY = Path(sys.argv.pop(1)).resolve()

# Also exercised by the Cargo test for the archive path parser.
ACCEPTED_INPUT = ".lake/packages/a"
REJECTED_INPUTS = [".lake/packages/../other", ".lake/build"]



class DependencyKeys(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "Meta").mkdir()
        self.revision = "a0" * 20
        self.pin = b"leanprover/lean4:v4.35.0\r\n"
        (self.root / "lean-toolchain").write_bytes(self.pin)
        (self.root / "lake-manifest.json").write_text(json.dumps({"packages": [
            {"name": "mathlib", "rev": self.revision},
        ]}))
        (self.root / "Meta/FILEMAP.toml").write_text('files=[{pattern="Meta/ci-cache-paths.json"}]\n')
        self.manifest = self.root / "Meta/ci-cache-paths.json"
        self.paths = [".lake/packages/z*", ".lake/packages/a"]
        self.register(self.paths)

    def register(self, paths):
        self.manifest.write_text(json.dumps({"schema_version": 1, "layers": {"dependency": paths}}))

    def invoke(self, **environment):
        output = self.root / "actions"
        output.write_text("previous=1\n")
        env = os.environ | {
            "GITHUB_RUN_ID": "123", "GITHUB_RUN_ATTEMPT": "02", "GITHUB_OUTPUT": str(output),
            "GITHUB_EVENT_NAME": "pull_request", "GITHUB_REF": "refs/heads/dev",
            "GITHUB_REF_PROTECTED": "false", "STRATALINT_CACHE_WRITES": "true",
            "STRATALINT_CHECK_SUCCEEDED": "true",
        } | environment
        p = subprocess.run([BINARY, "keys", "--repository", self.root], capture_output=True, text=True, env=env)
        return p.returncode, p.stdout, output.read_text()

    def test_keys_and_archive_list(self):
        code, stdout, actions = self.invoke()
        self.assertEqual(code, 0)
        system = platform.system().lower()
        machine = platform.machine().lower()
        arch = {"aarch64": "arm64", "x86_64": "x64", "amd64": "x64"}.get(machine, machine)
        prefix = f"{self.revision}-{system}-{arch}"
        self.assertIn(f"elan_key=elan-pinned-{system}-{arch}-{hashlib.sha256(self.pin).hexdigest()}\n", stdout)
        self.assertIn(f"dependency_key=lean-dependency-v4-{prefix}-123-02\n", stdout)
        joined = "\n".join(sorted(self.paths))
        delimiter = "STRATALINT_" + hashlib.sha256(joined.encode()).hexdigest()
        fields, _ = stdout.rsplit("dependency_archive_path=", 1)
        self.assertEqual(actions, f"previous=1\n{fields}dependency_archive_path<<{delimiter}\n{joined}\n{delimiter}\n")

    def test_writer_binding(self):
        ref = "refs/heads/integration-leases"
        dispatch = dict(GITHUB_EVENT_NAME="workflow_dispatch", GITHUB_REF=ref,
                        STRATALINT_CACHE_SOURCE_REF=ref, STRATALINT_CACHE_SOURCE_VALIDATED="true",
                        STRATALINT_CACHE_SOURCE_COMMIT=self.revision, STRATALINT_CACHE_CHECKED_OUT_SHA=self.revision)
        for env, allowed in [
            ({}, False),
            (dict(GITHUB_EVENT_NAME="push", GITHUB_REF_PROTECTED="true"), True),
            (dispatch, True),
            (dispatch | {"STRATALINT_CACHE_CHECKED_OUT_SHA": "0"*40}, False),
            (dispatch | {"STRATALINT_CHECK_SUCCEEDED": "false"}, False),
        ]:
            code, _, actions = self.invoke(**env)
            self.assertEqual(code, 0)
            self.assertIn(f"save_allowed={str(allowed).lower()}\n", actions)

    def test_invalid_archive_paths_preserve_outputs(self):
        for paths in ([], [ACCEPTED_INPUT, ACCEPTED_INPUT], *([path] for path in REJECTED_INPUTS)):
            self.register(paths)
            self.assertEqual(self.invoke(), (2, "", "previous=1\n"))

    def test_missing_pin_preserves_outputs(self):
        (self.root / "lean-toolchain").unlink()
        self.assertEqual(self.invoke(), (2, "", "previous=1\n"))


if __name__ == "__main__":
    unittest.main()
