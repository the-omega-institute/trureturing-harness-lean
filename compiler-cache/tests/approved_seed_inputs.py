"""Exercise the approved v4 restore's repository and validator boundaries."""
import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import approved_seed_inputs as inputs


MISSING = "lean-report-inputs.json: config_inputs: tools/inspector/*.lean: required registration has no files after exclusions"


class ApprovedInputs(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.package = self.root / "package"
        self.package.mkdir()
        self.selector = self.package / "selector.py"
        self.selector.write_text("issued selection")
        self.binary = self.package / "runtime"
        self.binary.write_bytes(b"issued executable")
        self.registration = {"report_execution": {"toolchain": "lean-toolchain"}}
        self.write("lean-report-inputs.json", json.dumps(self.registration))
        self.write("lean-toolchain", "lean-version\n")
        self.write(inputs.SELECTOR, json.dumps({
            "schema": "lean-report-selector-v1", "sha256": self.digest(self.selector.read_bytes()),
        }))
        self.profile = '[vars]\nfilemap_validate_inputs_sha256_linux_arm64 = "' + self.digest(self.binary.read_bytes()) + '"\n'
        self.write(inputs.PROFILE, self.profile)
        canonical = json.dumps(inputs.tomllib.loads(self.profile), sort_keys=True, separators=(",", ":"))
        patcher = patch.object(inputs, "PROFILE_SHA256", self.digest(canonical.encode()))
        patcher.start()
        self.addCleanup(patcher.stop)
        self.original = Mock(side_effect=ValueError(MISSING))
        self.from_registered = Mock(return_value={"execution_sha256": "registered"})
        self.module = SimpleNamespace(
            release_key=self.original, registered_release_key=self.from_registered,
            report_selection=SimpleNamespace(__file__=str(self.selector), MANIFEST="lean-report-inputs.json", unique_object=dict),
            platform=SimpleNamespace(system=lambda: "Linux", machine=lambda: "aarch64"),
            normalized_platform=lambda system, machine: ("linux", "arm64"),
        )
        inputs.install(self.module, self.root, self.package)

    @staticmethod
    def digest(content):
        return hashlib.sha256(content).hexdigest()

    def write(self, name, text):
        dest = self.root / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text)

    def external(self, command, *, capture_output, text, cwd, env=None):
        self.assertTrue(capture_output and text)
        if command[0] == "mise":
            self.assertEqual(command[:3], ["mise", "-C", str(cwd)])
            self.assertEqual((cwd / "mise.toml").read_text(), self.profile)
            self.assertEqual(env["MISE_CEILING_PATHS"], str(cwd.parent))
            self.assertEqual(env["MISE_OVERRIDE_CONFIG_FILENAMES"], "mise.toml")
            self.assertEqual(env["MISE_TRUSTED_CONFIG_PATHS"], str(cwd))
            if command[3] == "which":
                self.assertEqual(command[3:], ["which", inputs.RUNTIME, "--tool", inputs.TOOL])
                return SimpleNamespace(returncode=0, stdout=str(self.binary) + "\n", stderr="")
            self.assertEqual(command[3:], ["install", inputs.TOOL])
        else:
            self.assertEqual(command, [self.binary, "--host-root", self.root, "validate-inputs"])
        return SimpleNamespace(returncode=0, stdout="", stderr="")

    def test_only_validate_selected_repository_after_missing_tools(self):
        with patch.object(inputs.subprocess, "run", side_effect=self.external) as command:
            other = self.root / "other"
            with self.assertRaisesRegex(ValueError, "required registration"):
                self.module.release_key(other)
            self.original.side_effect = None
            self.original.return_value = "historical key"
            self.assertEqual(self.module.release_key(self.root), "historical key")
            self.original.side_effect = ValueError("unsupported execution or missing host input")
            with self.assertRaisesRegex(ValueError, "missing host input"):
                self.module.release_key(self.root)
            self.original.side_effect = ValueError(MISSING)
            aggregate = self.root / "Meta/tools-release.json"
            aggregate.symlink_to("missing-aggregate")
            with self.assertRaisesRegex(ValueError, "required registration"):
                self.module.release_key(self.root)
            aggregate.unlink()
            command.assert_not_called()
            self.assertEqual(self.module.release_key(self.root), {"execution_sha256": "registered"})
        self.assertEqual(command.call_count, 3)
        self.from_registered.assert_called_once_with(self.root, self.registration["report_execution"])

    def test_reject_tampered_selector_profile_and_binary(self):
        for name, path, message in (
            ("selector", self.selector, "registered selector"),
            ("profile", self.root / inputs.PROFILE, "validator profile"),
            ("binary", self.binary, "registered binary"),
        ):
            with self.subTest(name=name), patch.object(inputs.subprocess, "run", side_effect=self.external) as command:
                before = path.read_bytes()
                path.write_bytes(before + (b'changed = "yes"\n' if name == "profile" else b"!"))
                try:
                    with self.assertRaisesRegex(ValueError, message):
                        self.module.release_key(self.root)
                    self.assertEqual(command.call_count, 2 if name == "binary" else 0)
                finally:
                    path.write_bytes(before)
        self.from_registered.assert_not_called()

    def test_reject_native_failure_and_changed_inputs(self):
        for field in (None, "lean-report-inputs.json", "lean-toolchain"):
            def external(command, **kwargs):
                result = self.external(command, **kwargs)
                if command[0] == self.binary:
                    if field is None:
                        return SimpleNamespace(returncode=2, stdout="", stderr="required indexed input is missing")
                    with (self.root / field).open("a") as stream:
                        stream.write(" ")
                return result
            with self.subTest(field=field), patch.object(inputs.subprocess, "run", side_effect=external):
                with self.assertRaisesRegex(ValueError, "changed during validation" if field else "indexed input"):
                    self.module.release_key(self.root)
                if field is None:
                    self.from_registered.assert_not_called()


if __name__ == "__main__":
    unittest.main()
