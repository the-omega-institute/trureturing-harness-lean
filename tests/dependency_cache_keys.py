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

    def invoke(self, *options, **environment):
        output = self.root / "actions"
        output.write_text("previous=1\n")
        env = os.environ | {
            "GITHUB_RUN_ID": "123", "GITHUB_RUN_ATTEMPT": "02", "GITHUB_OUTPUT": str(output),
            "GITHUB_EVENT_NAME": "pull_request", "GITHUB_REF": "refs/heads/dev",
            "GITHUB_REF_PROTECTED": "false", "STRATALINT_CACHE_WRITES": "true",
            "STRATALINT_CHECK_SUCCEEDED": "true",
        } | environment
        p = subprocess.run([BINARY, "keys", "--repository", self.root, *options], capture_output=True, text=True, env=env)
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

    def test_project_path_checks_preserve_dependency_keys(self):
        expected = self.invoke()
        self.assertEqual(expected[0], 0)
        self.assertEqual(self.invoke("--check-project-paths"), (2, "", "previous=1\n"))
        for paths, valid in [
            ([".lake/build", ".lake/build/ir/**/*.o*"], True),
            ([], False), (None, False), ([".lake/build"] * 2, False),
            ([".lake/build2/ir"], False), ([".lake/build/../ir"], False),
            ([".lake/packages"], False), ([1], False), (".lake/build", False),
        ]:
            with self.subTest(paths=paths):
                self.manifest.write_text(json.dumps({"schema_version": 1, "layers": {
                    "dependency": self.paths, "project": paths,
                }}))
                self.assertEqual(self.invoke(), expected)
                self.assertEqual(self.invoke("--check-project-paths"),
                                 expected if valid else (2, "", "previous=1\n"))

    def test_benchmark_requires_registration_and_layer_objects(self):
        layers = {"dependency": self.paths, "project": [".lake/build"]}
        cases = [[1, layers], {"schema_version": 1, "layers": list(layers.values())}]
        for document in cases:
            with self.subTest(document=document):
                self.manifest.write_text(json.dumps(document))
                self.assertEqual(self.invoke("--check-project-paths"), (2, "", "previous=1\n"))

    def test_explicit_project_outputs_use_the_run_and_sorted_paths(self):
        project = [".lake/build/reg", ".lake/build/ir"]
        self.manifest.write_text(json.dumps({"schema_version": 1, "layers": {
            "dependency": self.paths, "project": project}}))
        code, stdout, actions = self.invoke("--with-project")
        self.assertEqual(code, 0)
        dependency_prefix = next(line.split("=", 1)[1] for line in stdout.splitlines()
                                 if line.startswith("dependency_restore_prefix="))
        prefix = dependency_prefix.replace("lean-dependency-v4-", "lean-project-push-", 1)
        self.assertIn("project_key=" + prefix + "123-02\n", actions)
        self.assertIn("project_restore_prefix=" + prefix + "\n", actions)
        self.assertIn("project_archive_path=" + json.dumps(sorted(project), separators=(",", ":")) + "\n", stdout)
        paths = "\n".join(sorted(project))
        delimiter = "STRATALINT_" + hashlib.sha256(paths.encode()).hexdigest()
        self.assertIn("project_archive_path<<" + delimiter + "\n" + paths + "\n" + delimiter + "\n", actions)
        self.assertNotIn("project_archive_path", self.invoke("--check-project-paths")[2])
        self.register(self.paths)
        self.assertEqual(self.invoke("--with-project"), (2, "", "previous=1\n"))

    def test_schema_one_uses_the_selected_reader_contract(self):
        expected = self.invoke()
        for value, legacy, dependency in [("1", True, True), ("1.0", True, False),
                                          ("1e0", True, False), ("true", True, False),
                                          ("2", False, False), ("false", False, False)]:
            with self.subTest(value=value):
                self.manifest.write_text('{"schema_version":' + value + ',"layers":'
                                         + json.dumps({"dependency": self.paths, "project": [".lake/build"]}) + '}')
                invalid = (2, "", "previous=1\n")
                self.assertEqual(self.invoke("--check-project-paths"), expected if legacy else invalid)
                self.assertEqual(self.invoke(), expected if dependency else invalid)

    def test_default_skips_unselected_project_values(self):
        expected = self.invoke()
        self.manifest.write_text('{"schema_version":1,"layers":{"dependency":'
                                 + json.dumps(self.paths) + ',"project":1e400}}')
        self.assertEqual(self.invoke(), expected)
        self.assertEqual(self.invoke("--check-project-paths"), (2, "", "previous=1\n"))

    def test_missing_pin_preserves_outputs(self):
        (self.root / "lean-toolchain").unlink()
        self.assertEqual(self.invoke(), (2, "", "previous=1\n"))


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


    def combined(self, project_key, project_outcome, dependency_outcome="success"):
        output = self.root / "actions-env"
        output.write_text("previous=1\n")
        result = subprocess.run([
            BINARY, "restore", "--repository", self.root,
            "--dependency-key", self.prefix + "1-2", "--dependency-outcome", dependency_outcome,
            "--project-key", project_key, "--project-outcome", project_outcome,
        ], env=self.env | {"GITHUB_ENV": str(output)}, text=True, capture_output=True)
        return result, output.read_text()

    def test_combined_restore_removes_only_retired_reports(self):
        build = self.root / ".lake/build"
        inspector = build / "lean-inspector"
        stratalint = build / "stratalint"
        inspector.mkdir(parents=True)
        stratalint.mkdir()
        (inspector / "report.zip.part").write_bytes(b"archive")
        (inspector / "inputs.json").symlink_to(self.record)
        (inspector / "report.zip.directory").mkdir()
        (inspector / "inputs.json.bak").write_bytes(b"saved")
        (stratalint / "raw-lean-report.json.old").write_bytes(b"retired")
        (stratalint / "report.zip").write_bytes(b"saved")
        prefix = f"lean-project-push-{self.revision}-{self.platform}-"
        matched = prefix + "2-1"
        p, env = self.combined(matched, "success", dependency_outcome="cancelled")
        self.assertEqual(p.returncode, 0, p.stderr)
        dependency, project, flag = p.stdout.splitlines()
        self.assertEqual(json.loads(dependency.removeprefix("LEAN_ACTIONS_CACHE "))["status"], "miss")
        self.assertEqual(json.loads(project.removeprefix("LEAN_ACTIONS_CACHE ")),
                         dict(layer="project", status="restored", key=matched, requested_key=prefix + "14-3",
                              partition=f"{self.revision}/{self.platform}", transport="actions-native"))
        self.assertEqual(flag, "STRATALINT_ACTIONS_CACHE_SEEDED=1")
        self.assertEqual(env, f"previous=1\n{flag}\n")
        self.assertEqual(sorted(p.name for p in inspector.iterdir()), ["inputs.json.bak", "report.zip.directory"])
        self.assertEqual([p.name for p in stratalint.iterdir()], ["report.zip"])

    def test_rejected_project_key_uses_ascii_json(self):
        key = "other-一-😀" + chr(127)
        result, env = self.combined(key, "failure")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(json.dumps(key), result.stdout)
        self.assertTrue(result.stdout.isascii())
        self.assertEqual(env, "previous=1\nSTRATALINT_ACTIONS_CACHE_SEEDED=0\n")

    def test_invalid_layer_inputs_leave_checkout_and_actions_untouched(self):
        for key, dependency_outcome, project_outcome, message in [
            ("ok", "invalid", "skipped", "invalid Actions dependency restore outcome"),
            ("ok", "skipped", "invalid", "invalid Actions project restore outcome"),
            (b"bad-\xff", "success", "success", "expected UTF-8 Actions restore inputs"),
        ]:
            with self.subTest(message=message):
                result, env = self.combined(key, project_outcome, dependency_outcome)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stderr.strip(), f"CI_INPUT_FAILED {message}")
                self.assertEqual(result.stdout, "")
                self.assertEqual(env, "previous=1\n")
                self.assertEqual(self.record.read_text(), "stale")

    def test_project_skip_reject_and_adoption(self):
        build = self.root / ".lake/build"
        build.mkdir()
        (build / "sentinel").write_bytes(b"saved")
        p, env = self.combined("", "skipped")
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(env, "previous=1\nSTRATALINT_ACTIONS_CACHE_SEEDED=0\n")
        self.assertTrue((build / "sentinel").is_file())
        marker = self.cache / "pr-adopted.json"
        marker.write_text(json.dumps(dict(repository=str(self.root), checkout=self.env["STRATALINT_CACHE_CHECKED_OUT_SHA"],
                                          run="14", attempt="3", ref="refs/heads/dev", artifact=2, merged=True)))
        p, env = self.combined("other-partition", "success")
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(json.loads(p.stdout.removeprefix("LEAN_ACTIONS_CACHE "))["status"], "preparation-retained")
        self.assertEqual(env, "previous=1\n")
        self.assertTrue((build / "sentinel").is_file())
        marker.unlink()
        p, env = self.combined("other-partition", "success")
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertIn("Actions seed is outside the selected partition", p.stdout)
        self.assertEqual(env, "previous=1\nSTRATALINT_ACTIONS_CACHE_SEEDED=0\n")
        self.assertFalse(build.exists())
        self.assertTrue(self.packages.is_dir())


    def handoff(self, mode, available="0", complete="false", resumed="0", **override):
        output = self.root / "handoff-env"
        output.write_text("previous=1\n")
        env = self.env | dict(HANDOFF=mode, AVAILABLE=available, COMPLETE=complete, RESUMED=resumed,
                              DEPENDENCY_KEY=self.prefix + "9-2", DEPENDENCY_OUTCOME="success",
                              PROJECT_KEY="other", PROJECT_OUTCOME="success", GITHUB_ENV=str(output)) | override
        result = subprocess.run([BINARY, "release-handoff", "--repository", self.root],
                                env=env, text=True, capture_output=True)
        return result, output.read_text()

    def test_invalid_handoff_precedes_all_restore_writes(self):
        for mode, available, resumed, code in [
            ("complete", "0", "0", 1), ("partial", "3", "0", 1), ("legacy", "0", "1", 1),
            ("partial", "3", "02", 1), ("other", "0", "0", 2), ("other", "0", "7", 1),
        ]:
            with self.subTest(mode=mode, available=available, resumed=resumed):
                result, output = self.handoff(mode, available, resumed=resumed)
                self.assertEqual(result.returncode, code)
                self.assertEqual(result.stdout, "")
                self.assertEqual(output, "previous=1\n")
                self.assertEqual(self.record.read_text(), "stale")
                self.assertFalse(self.stamp.exists())

    def test_partial_product_and_resume_select_only_dependencies(self):
        sentinel = self.root / ".lake/build/lib/lean/D5/S0/Tower/GoldenGapWord.olean"
        sentinel.parent.mkdir(parents=True)
        sentinel.write_bytes(b"")
        self.assertEqual(self.handoff("partial", "2")[0].returncode, 1)
        sentinel.write_bytes(b"compiled")
        for mode, available, resumed in [("partial", "2", "0"), ("none", "0", "5")]:
            result, output = self.handoff(mode, available, resumed=resumed, PROJECT_OUTCOME="invalid")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn('"layer": "dependency"', result.stdout)
            self.assertNotIn('"layer": "project"', result.stdout)
            self.assertEqual(output, "previous=1\n")
            self.assertEqual(sentinel.read_bytes(), b"compiled")

    def test_complete_flag_follows_native_and_adopted_receipts(self):
        result, output = self.handoff("auto", complete="true", PROJECT_OUTCOME="skipped")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("LEAN_RELEASE_HANDOFF seed=auto", result.stdout)
        self.assertTrue(result.stdout.endswith("STRATALINT_ACTIONS_CACHE_SEEDED=0\n"))
        self.assertEqual(output, "previous=1\nSTRATALINT_ACTIONS_CACHE_SEEDED=0\nSTRATALINT_ACTIONS_CACHE_SEEDED=1\n")
        marker = self.cache / "pr-adopted.json"
        marker.write_text(json.dumps(dict(repository=str(self.root), checkout=self.env["STRATALINT_CACHE_CHECKED_OUT_SHA"],
                                          run="14", attempt="3", ref="refs/heads/dev", artifact=1, merged=True)))
        result, output = self.handoff("complete", available="3", complete="true")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('"status": "preparation-retained"', result.stdout)
        self.assertEqual(output, "previous=1\nSTRATALINT_ACTIONS_CACHE_SEEDED=1\n")


if __name__ == "__main__":
    unittest.main()
