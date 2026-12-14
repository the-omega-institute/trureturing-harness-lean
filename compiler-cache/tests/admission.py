"""Exercise the released Chrono planner and the native admission CLI using their public formats."""
from contextlib import nullcontext
from copy import deepcopy
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

COMPONENT = Path(__file__).resolve().parents[1]
ADMISSION_ARCHIVES = ["original archive", "modified archive", ""]


class PublicationLatestTests(unittest.TestCase):
    def publish(self, writer, mode, reference, source, policy):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (root / ".lake/build").mkdir(parents=True)
        tag, truth = "lean-cache-fixture", "verified-truth"
        release, latest = None, truth
        host = Mock(REPO="owner/repo", ASSET="build.tar.gz", MANIFEST="snapshot.json", CHUNK_BYTES=1024,
                    INDEXED_SCHEMA="indexed", SPARSE_PLAN=".lake/plan.json", LOG_LAST={})
        host.MaintenanceLog.from_environment.return_value = Mock(run_id="fixture")
        host.cache_guard.side_effect = host.tools_install_guard.side_effect = lambda *a, **kw: nullcontext()
        host.partition_path.return_value = "linux"
        host.release_key.return_value = "fixture-key"
        host.prefix.return_value = "lean-cache-"
        host.publication_identity.return_value = {"publication_id": "fixture", "producer_commit_sha": "a" * 40}
        host.existing_release.side_effect = lambda *_: release
        host.published_tar_filter.return_value = None
        host.restore_scoped.return_value = (0, 0)
        host.prune.return_value = (0, None)

        def restore_snapshot(target, *_args, **_kwargs):
            (target / ".lake/build").mkdir(parents=True)
            return True

        def gh(_deadline, command, action, *args):
            nonlocal release, latest
            if (command, action) == ("api", "repos/owner/repo/releases/123"):
                return json.dumps(release)
            self.assertEqual((command, args[0]), ("release", tag))
            if action == "create":
                self.assertIn("--draft", args)
                release = {"tag_name": tag, "draft": True}
            elif action == "upload":
                self.assertTrue(release["draft"])
                for asset in args[1:args.index("--repo")]:
                    self.assertTrue(Path(asset).is_file(), asset)
            elif action == "view":
                return json.dumps({"databaseId": 123, "tagName": tag, "isDraft": release["draft"]})
            elif action == "edit":
                self.assertTrue(release["draft"])
                self.assertIn("--draft=false", args)
                release["draft"] = False
                if "--latest=false" not in args:
                    latest = tag
            else:
                self.fail(f"unexpected Release command {action!r}")

        def pack_index(_root, stage, *_args):
            (stage / "index.json").write_text("{}")
            return {"index": {"name": "index.json"}, "archive_bytes": 2}

        def multipart(stage, asset, *_args):
            archive = io.BytesIO()

            def metadata():
                (stage / asset).write_bytes(archive.getvalue())
                return {"parts": [{"name": asset}]}

            archive.metadata = metadata
            return archive

        host.gh.side_effect = gh
        host.MultipartArchiveOutput.side_effect = multipart
        host.restore_snapshot.side_effect = restore_snapshot
        modules = dict(lean_cache_release=host, lean_release_index=Mock(pack=pack_index),
                       lean_release_sparse=Mock(), lean_release_volume_remote=Mock())
        child = Mock(stdin=io.StringIO(), stdout=io.StringIO("\n".join(policy) + "\n"))
        argv = [writer, str(root / "bin/trureturing-compiler-publication"), mode, str(root), reference, source]
        # Each embedded writer prepends its package's privileged publication import path.
        with (patch.dict(sys.modules, modules), patch.dict(os.environ, {}, clear=True),
              patch.object(sys, "path", sys.path.copy()), patch.object(sys, "argv", argv),
              patch.object(subprocess, "Popen", return_value=nullcontext(child)), patch.object(signal, "signal"),
              self.assertRaises(SystemExit) as outcome):
            runpy.run_path(str(COMPONENT / writer), run_name="__main__")
        self.assertEqual(outcome.exception.code, 0, host.receipt.call_args)
        self.assertEqual(host.receipt.call_args.args, ("publish", "published"))
        self.assertEqual(release, {"tag_name": tag, "draft": False})
        self.assertEqual(latest, truth, f"{writer} displaced the verified Truth download")

    def test_indexed_snapshot_preserves_latest(self):
        self.publish("write_snapshot.py", "publish", "refs/heads/dev", "a" * 40,
                     ["upload-draft", "restore-scoped", "restore-full", "promote", "finish"])

    def test_custom_v4_preserves_latest(self):
        self.publish("custom_v4.py", "production", "", "",
                     ["inspect-release", "pack", "create", "upload", "promote", "read-back", "prune"])


def exercise(chrono, admission, stage):
    registration = stage / ".chrono-harness"
    registration.mkdir()
    for name in ("cache.json", "registry.json"):
        shutil.copyfile(COMPONENT / name, registration / name)
    module = "D5.Example"
    archive = stage / "shard.tar.gz"
    original, modified, empty = (s.encode() for s in ADMISSION_ARCHIVES)
    archive.write_bytes(original)
    (stage / "source.lean").write_text("example : True := by trivial\n")
    (stage / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
    input_key = "12" * 32
    environment = ["leanprover/lean4:v4.35.0", ["mathlib/linux-arm64"], ""]
    publication = dict(schema="lean-module-shards-v1", kind="compiler", version="fixture",
                       source="ab" * 20, mathlib="mathlib")
    request = dict(module=module, environment=environment, compiler_input=input_key)
    descriptor = dict(artifact_kind="compiler", members=["D5.Other", module], bytes=archive.stat().st_size,
                      sha256=hashlib.sha256(archive.read_bytes()).hexdigest())
    index = dict(publication, targets={module: dict(key=input_key, shard="part")}, shards={"part": descriptor})
    plan = dict(publication, compiler_dag=dict(environment=environment))

    planner = [chrono, "plan", "--host-root", stage, "--config",
               ".chrono-harness/cache.json", "--consumer", "lean.restore"]

    def check(expected, *, req=request, idx=index, published=plan):
        observation = subprocess.check_output(planner)
        paths = [stage / name for name in ("request.json", "index.json", "compiler-plan.json", "observations.json")]
        for path, value in zip(paths, (req, idx, published)):
            path.write_text(json.dumps(value))
        paths[-1].write_bytes(observation)
        result = subprocess.run([admission, *paths], capture_output=True)
        assert result.returncode == expected, (expected, result.returncode, result.stderr)
    check(0)
    check(2, req=dict(request, module="D5.Other"))
    check(2, req=dict(request, compiler_input="34" * 32))
    check(2, req=dict(request, environment=["another Lean", *environment[1:]]))
    check(2, published=dict(plan, version="another publication"))
    for members in ([module, module], ["D5.Other"]):
        changed = deepcopy(index)
        changed["shards"]["part"]["members"] = members
        check(2, idx=changed)
    archive.write_bytes(modified)
    check(2)
    archive.write_bytes(empty)
    check(2)
    from route import exercise_route
    exercise_route(Path(admission).resolve().with_name("trureturing-lean-cache-fetch"))
    from leaf import exercise_leaf
    exercise_leaf(admission)
    from install import exercise_install
    exercise_install(chrono, admission, stage, planner, request, index, plan)
    archive.unlink()
    result = subprocess.run(planner, capture_output=True)
    assert result.returncode == 2 and b"E_CACHE_INPUT" in result.stderr, result


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(PublicationLatestTests)
    if not unittest.TextTestRunner().run(suite).wasSuccessful():
        sys.exit(1)
    with tempfile.TemporaryDirectory() as directory:
        exercise(*sys.argv[1:], Path(directory).resolve())
