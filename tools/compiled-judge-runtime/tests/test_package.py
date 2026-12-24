"""Exercise the Python packager without invoking Git or dotnet."""

import json
import os
from pathlib import Path
import runpy
import tarfile
import tempfile
import unittest
from unittest.mock import patch

PACKAGE = runpy.run_path(str(Path(__file__).resolve().parents[1] / "package.py"))
OLD_HASH = "SgMOdxbz8X65z8hraIs6hOEdnkH6hESTAIUa7viEngHOYaH+6q5XJmwr1+yb9vJpNQ19hCQY69xbFsLtXpobQA=="
NEW_HASH = "tICOyA2dfHxfaz1zYUQuos988sMUk/EMjmZ+BR97Y0I6vdjwSdAsIiZM5ev8abxYc+8Sbej1mYCYT2J3sjJ98w=="
PROPS = Path("Directory.Packages.props")
ENGINE = Path("tools/StrataLint.Engine/packages.lock.json")
LEAN = Path("tools/StrataLint.Lean/packages.lock.json")


def inputs(version, digest):
    requested = f"[{version}, )"
    lock = {"requested": requested, "resolved": version, "contentHash": digest}
    return {
        PROPS: f'<PackageVersion Include="YamlDotNet" Version="{version}" />\n',
        ENGINE: json.dumps({"YamlDotNet": {"type": "Direct", **lock}}),
        LEAN: json.dumps({
            "stratalint.engine": {"type": "Project", "dependencies": {"YamlDotNet": requested}},
            "YamlDotNet": {"type": "CentralTransitive", **lock},
        }),
    }


OLD = inputs("16.3.0", OLD_HASH)
NEW = inputs("18.1.2", NEW_HASH)


class PackageTests(unittest.TestCase):
    def setUp(self):
        self._temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self._temporary.cleanup)
        self.root = Path(self._temporary.name)

    def write_inputs(self, files):
        for name, text in files.items():
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)

    def snapshot(self):
        return {p.relative_to(self.root): p.read_bytes()
                for p in self.root.rglob("*") if p.is_file()}

    def assert_rejected(self, error, message):
        before = self.snapshot()
        with self.assertRaises(error) as caught:
            PACKAGE["patch_yaml_dotnet"](self.root)
        self.assertEqual(self.snapshot(), before)
        self.assertIn(str(message), str(caught.exception))

    def test_updates_both_locks_and_rejects_second_application(self):
        self.write_inputs(OLD)
        (self.root / ENGINE).chmod(0o640)
        PACKAGE["patch_yaml_dotnet"](self.root)
        self.assertEqual(self.snapshot(), {p: text.encode() for p, text in NEW.items()})
        self.assertEqual((self.root / ENGINE).stat().st_mode & 0o777, 0o640)
        self.assert_rejected(ValueError, PROPS)

    def test_missing_input_leaves_other_files_untouched(self):
        for missing in OLD:
            with self.subTest(missing=missing):
                self.write_inputs(OLD)
                (self.root / missing).unlink()
                self.assert_rejected(FileNotFoundError, missing)

    def test_mixed_inputs_leave_all_files_untouched(self):
        for path in OLD:
            with self.subTest(already_updated=path):
                self.write_inputs({**OLD, path: NEW[path]})
                self.assert_rejected(ValueError, path)
        for path in (ENGINE, LEAN):
            for field, invalid in (
                ("contentHash", OLD[path].replace(OLD_HASH, NEW_HASH)),
                ("resolved", OLD[path].replace('"resolved": "16.3.0"', '"resolved": "18.1.2"')),
            ):
                with self.subTest(lock=path, updated_field=field):
                    self.write_inputs({**OLD, path: invalid})
                    self.assert_rejected(ValueError, path)

    def test_last_write_failure_restores_originals_and_allows_retry(self):
        self.write_inputs(OLD)
        replace = os.replace

        def fail_last(source, destination):
            if destination == self.root / LEAN:
                raise OSError("cannot replace Lean lock")
            return replace(source, destination)

        with patch.object(os, "replace", side_effect=fail_last):
            self.assert_rejected(OSError, "cannot replace Lean lock")
        PACKAGE["patch_yaml_dotnet"](self.root)
        self.assertEqual(self.snapshot(), {p: text.encode() for p, text in NEW.items()})

    def test_packed_layout(self):
        root = self.root
        payload = root / "payload"
        (payload / "managed").mkdir(parents=True)
        native = payload / "trureturing-compiled-judge-runtime"
        native.write_bytes(b"native")
        native.chmod(0o750)
        (payload / "managed/logic.dll").write_bytes(b"fixture")
        first, second = root / "first.tgz", root / "second.tgz"
        for dest in (first, second):
            PACKAGE["package"](payload, dest)
        self.assertEqual(first.read_bytes(), second.read_bytes())
        with tarfile.open(first) as archive:
            self.assertEqual(archive.getnames(), ["managed/logic.dll", native.name])
            for entry, expected, mode in zip(archive, [b"fixture", b"native"], [0o644, 0o755]):
                self.assertTrue(entry.isfile())
                self.assertEqual(entry.mode, mode)
                self.assertEqual((entry.mtime, entry.uid, entry.gid), (0, 0, 0))
                self.assertEqual(archive.extractfile(entry).read(), expected)


if __name__ == "__main__":
    unittest.main()
