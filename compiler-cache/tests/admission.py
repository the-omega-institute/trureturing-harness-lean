"""Exercise compiler cache admission and snapshot publication."""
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
TRUTH = "verified-truth"
CACHE = "lean-cache-fixture"
REPO = "owner/repo"
DEADLINE = 100


class FixtureArchive(io.BytesIO):
    def __init__(self, stage, asset, _chunk_bytes, _deadline):
        super().__init__()
        self.path = stage / asset

    def metadata(self):
        self.path.write_bytes(self.getvalue())
        return {"parts": [{"name": self.path.name}]}


class PublicationWrites(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.build = self.root / ".lake/build"
        self.build.mkdir(parents=True)
        (self.build / "module").write_bytes(b"module")
        self.latest = TRUTH
        self.release = None
        self.assets = {}
        self.host = Mock(REPO=REPO, MANIFEST="snapshot.json", ASSET="build.tar.gz", CHUNK_BYTES=1024,
                         INDEXED_SCHEMA="indexed", SPARSE_PLAN=".lake/plan.json", LOG_LAST={},
                         ReleaseInterrupted=InterruptedError, MultipartArchiveOutput=FixtureArchive)
        self.host.gh.side_effect = self.gh
        self.host.MaintenanceLog.from_environment.return_value = Mock(run_id="fixture")
        self.host.existing_release.side_effect = lambda *_: None if self.release is None else dict(self.release)
        self.host.operation_deadline.return_value = DEADLINE
        self.host.cache_guard.side_effect = self.host.tools_install_guard.side_effect = lambda *a, **kw: nullcontext()
        self.host.partition_path.return_value = "linux"
        self.host.release_key.return_value = "fixture-key"
        self.host.prefix.return_value = "lean-cache-"
        self.host.publication_identity.return_value = dict(publication_id="fixture", producer_commit_sha="a" * 40)
        self.host.published_tar_filter.return_value = None
        self.host.snapshot_manifest.side_effect = self.check_manifest

    def gh(self, deadline, *args):
        self.assertEqual(deadline, DEADLINE)
        if args == ("api", f"repos/{REPO}/releases/123"):
            return json.dumps(self.release)
        command, action, tag, *options = args
        self.assertEqual((command, tag), ("release", CACHE))
        repo = options.index("--repo")
        self.assertEqual(options[repo + 1], REPO)
        if action == "create":
            self.assertIn("--draft", options)
            self.assertIsNone(self.release)
            self.release = {"tag_name": tag, "draft": True}
        elif action == "upload":
            self.assertTrue(self.release["draft"])
            self.assets = {Path(path).name: Path(path).read_bytes() for path in options[:repo]}
        elif action == "view":
            return json.dumps({"databaseId": 123, "tagName": tag, "isDraft": self.release["draft"]})
        elif action == "edit":
            self.assertTrue(self.release["draft"])
            self.assertIn("--draft=false", options)
            self.assertIn(self.host.MANIFEST, self.assets)
            self.release["draft"] = False
            # GitHub defaults newly published releases to Latest.
            if "--latest=false" not in options:
                self.latest = tag
        else:
            self.fail(f"unexpected Release command {args!r}")

    def check_manifest(self, partition, tag, directory, deadline, *, expected, metadata, cache_key,
                       verification=False, expect_draft=False):
        self.assertEqual(metadata, {"tag_name": tag, "draft": expect_draft})
        self.assertEqual(json.loads(self.assets[self.host.MANIFEST]), expected)

    def write(self, writer, arguments, policy, *, modules=None, volumes=False):
        child = Mock(stdin=io.StringIO(), stdout=io.StringIO("\n".join(policy) + "\n"))
        modules = {"lean_cache_release": self.host, **(modules or {})}
        environment = {"LEAN_CACHE_RELEASE_VOLUMES": "1"} if volumes else {}
        with (patch.dict(sys.modules, modules), patch.dict(os.environ, environment, clear=True),
              patch.object(sys, "path", sys.path.copy()),
              patch.object(sys, "argv", [writer, "bin/trureturing-compiler-publication", *arguments]),
              patch.object(subprocess, "Popen", return_value=nullcontext(child)), patch.object(signal, "signal"),
              self.assertRaises(SystemExit) as exit_status):
            runpy.run_path(str(COMPONENT / writer), run_name="__main__")
        self.assertEqual(exit_status.exception.code, 0, self.host.receipt.call_args)
        self.host.receipt.assert_called_once()
        self.assertEqual(self.host.receipt.call_args.args, ("publish", "published"))
        self.assertEqual(self.release, {"tag_name": CACHE, "draft": False})
        self.assertEqual(self.latest, TRUTH, "publishing a cache displaced the verified Truth download")

    def publish_indexed(self, *, volumes):
        def stage(directory):
            asset = directory / "index.json"
            asset.write_bytes(b"fixture index")
            return {"index": {"name": asset.name}, "archive_bytes": 100}

        def restore_scoped(*args, destination_root, **kwargs):
            build = destination_root / ".lake/build"
            build.mkdir(parents=True)
            (build / "module").write_bytes(b"module")
            return 1, 10

        def restore_full(destination, *args, **kwargs):
            build = destination / ".lake/build"
            build.mkdir(parents=True)
            (build / "module").write_bytes(b"module")
            return True

        self.host.restore_scoped.side_effect = restore_scoped
        self.host.restore_snapshot.side_effect = restore_full
        self.host.archive_sha.side_effect = lambda path, _: path.read_bytes()
        remote = Mock(SCHEMA="volumes")
        remote.stage_publication.side_effect = lambda host, root, directory, *args: stage(directory)
        index = Mock()
        index.pack.side_effect = lambda root, directory, *args: stage(directory)
        self.write("write_snapshot.py", [str(self.root), "refs/heads/dev", "a" * 40],
                   ["upload-draft", "restore-scoped", "restore-full", "promote", "finish"],
                   modules={"lean_release_index": index, "lean_release_sparse": Mock(),
                            "lean_release_volume_remote": remote}, volumes=volumes)
        self.assertIn("index.json", self.assets)
        self.assertEqual((self.build / "module").read_bytes(), b"module")

    def test_indexed_verification_keeps_truth_latest(self):
        self.publish_indexed(volumes=False)

    def test_volume_verification_keeps_truth_latest(self):
        self.publish_indexed(volumes=True)

    def test_custom_v4_keeps_truth_latest(self):
        self.host.prune.return_value = (0, None)
        self.write("custom_v4.py", ["production", str(self.root), "", ""],
                   ["inspect-release", "pack", "create", "upload", "promote", "read-back", "prune"])
        self.host.prune.assert_called_once_with("linux", CACHE, DEADLINE)

    def test_candidate_v4_keeps_truth_latest(self):
        self.host.restore_snapshot.return_value = True
        self.write("custom_v4.py", ["candidate", str(self.root), "", "a" * 40],
                   ["inspect-release", "pack", "create", "upload", "promote", "recover", "finish"])
        self.host.restore_snapshot.assert_called_once()
        self.host.prune.assert_not_called()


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
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(PublicationWrites)
    if not unittest.TextTestRunner().run(suite).wasSuccessful():
        sys.exit(1)
    with tempfile.TemporaryDirectory() as directory:
        exercise(*sys.argv[1:], Path(directory).resolve())
