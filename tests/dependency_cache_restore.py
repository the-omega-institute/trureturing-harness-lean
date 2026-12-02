"""Exercise the dependency directory consumed by the Actions restore job."""
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest

BINARY = Path(sys.argv.pop(1)).resolve()


class Restore(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.revision = "bc" * 20
        (self.root / "lake-manifest.json").write_text(json.dumps({
            "packages": [{"name": "mathlib", "rev": self.revision}],
        }))
        arch = {"x86_64": "x64", "aarch64": "arm64"}.get(platform.machine(), platform.machine())
        self.platform = f"{platform.system().lower()}-{arch}"
        self.prefix = f"lean-dependency-v4-{self.revision}-{self.platform}-"
        self.packages = self.root / ".lake/packages"
        self.packages.mkdir(parents=True)
        self.cache = self.root / "build/lean-cache"
        self.cache.mkdir(parents=True)
        self.record = self.cache / "dependency-restored.json"
        self.record.write_text("stale")
        self.stamp = self.root / ".lake/.stratalint-lean-cache-stamp.json"
        self.env = os.environ | dict(GITHUB_RUN_ID="14", GITHUB_RUN_ATTEMPT="3", GITHUB_REF="refs/heads/dev",
                                     STRATALINT_CACHE_CHECKED_OUT_SHA="ab" * 20)

    def invoke(self, outcome, key):
        r = subprocess.run([BINARY, "restore", "--repository", self.root, "--dependency-key", key,
                            "--dependency-outcome", outcome], env=self.env, text=True, capture_output=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        line = r.stdout.rstrip()
        self.assertTrue(line.startswith("LEAN_ACTIONS_CACHE "))
        return json.loads(line.removeprefix("LEAN_ACTIONS_CACHE "))

    def test_restored_partition_and_snapshot(self):
        digest = "f8" * 32
        marker = self.packages / ".stratalint-actions-inputs.json"
        marker.write_text(json.dumps({"inputs_sha256": digest}))
        matched = self.prefix + "2-1"
        self.assertEqual(self.invoke("success", matched), dict(layer="dependency", status="restored",
                         key=matched, partition=f"{self.revision}/{self.platform}", transport="actions-native"))
        self.assertEqual(json.loads(self.stamp.read_bytes())["mathlib_revision"], self.revision)
        self.assertEqual(json.loads(self.record.read_bytes()), dict(inputs_sha256=digest,
                         snapshot_key=self.prefix+"14-3", matched_key=matched))
        marker.write_text("{}")
        self.assertEqual(self.invoke("success", matched)["status"], "restored")
        self.assertFalse(self.record.exists())

    def test_skip_retains_packages_and_rejection_discards_them(self):
        self.assertEqual(self.invoke("skipped", "")["status"], "miss")
        self.assertTrue(self.packages.exists())
        self.assertFalse(self.record.exists())
        self.assertEqual(self.invoke("success", self.prefix + "3-4x")["status"], "miss")
        self.assertFalse(self.packages.exists())
        self.assertFalse(self.stamp.exists())

    def test_preparation_must_match_this_checkout_and_attempt(self):
        adoption = dict(repository=str(self.root), checkout=self.env["STRATALINT_CACHE_CHECKED_OUT_SHA"],
                        run="14", attempt="3", ref="refs/heads/dev", artifact=1, merged=False)
        marker = self.cache / "pr-adopted.json"
        marker.write_text(json.dumps(adoption))
        self.assertEqual(self.invoke("failure", "")["status"], "preparation-retained")
        self.assertEqual(self.record.read_text(), "stale")
        marker.write_text(json.dumps(adoption | {"attempt": "2"}))
        self.assertEqual(self.invoke("failure", "")["status"], "miss")
        self.assertFalse(self.record.exists())
        self.assertFalse(self.packages.exists())

    def test_rejected_package_link_keeps_its_contents(self):
        local = self.root / "local-packages"
        self.packages.rename(local)
        (local / "keep").write_text("kept")
        self.packages.symlink_to(local, target_is_directory=True)
        self.assertEqual(self.invoke("success", self.prefix + "1-2")["status"], "miss")
        self.assertFalse(self.packages.is_symlink())
        self.assertEqual((local / "keep").read_text(), "kept")


if __name__ == "__main__":
    unittest.main()
