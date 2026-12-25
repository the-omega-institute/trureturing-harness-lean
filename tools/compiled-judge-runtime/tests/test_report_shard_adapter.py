"""The target planner and the Report worker have separate command sets."""
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import zipfile


class ReportPublisher(unittest.TestCase):
    def test_member_request_only_uses_the_prebuilt_worker_pair(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            package = root / 'worker'
            readers = package / 'tools/scripts/worktree'
            readers.mkdir(parents=True)
            files = Path(__file__).resolve().parents[1]
            bindings = dict(os=os, sys=sys, Path=Path, json=json, subprocess=subprocess, tempfile=tempfile)
            def load(adapter, name):
                script = readers / name
                script.write_bytes((files / adapter).read_bytes())
                return runpy.run_path(str(script), init_globals=bindings)
            shards = SimpleNamespace(**load('report-shard-adapter.py', 'lean_module_shards.py'))
            members = load('report-facet-adapter.py', 'lean_generation_facets.py')['_worker_members']
            program = package / 'trureturing-compiler-publication'
            program.touch(mode=0o755)
            dll = str(package / 'managed/StrataLint.Lean.dll')
            env = dict(TRURETURING_REPORT_WORKER_STAGE=str(root / 'stage'),
                       TRURETURING_SHARD_READER_HOST=str(root),
                       TRURETURING_SHARD_READER_DLL=dll, STRATALINT_LEAN_PRODUCER_DLL=dll)
            names, inputs = ['Z', 'A', 'A'], {'A', 'M'}
            data = b'{"reports": ["A", "Z"], "inputs": ["A", "M", "Z"], "prebuilt": true}'
            with patch.dict(os.environ, env, clear=True), patch.dict(sys.modules, lean_module_shards=shards), \
                    patch.object(subprocess, 'run', return_value=subprocess.CompletedProcess([], 0, data)) as run:
                for key in env:
                    with patch.dict(os.environ, {key: ''}):
                        self.assertIsNone(members(root, names, inputs, True))
                with patch.object(shards, '__file__', str(root / 'other.py')):
                    self.assertIsNone(members(root, names, inputs, True))
                for reports, deps, prebuilt in [
                        ([], inputs, True), (names, inputs, False), (['\udc00'], inputs, True),
                        (names, {1}, True), (iter(names), inputs, True)]:
                    self.assertIsNone(members(root, reports, deps, prebuilt))
                (root / 'Meta').mkdir()
                issuer = root / 'Meta/tools-release.json'
                issuer.touch()
                self.assertIsNone(members(root, names, inputs, True))
                issuer.unlink()
                run.assert_not_called()
                self.assertEqual(members(root, names, inputs, True), data.decode())
                self.assertEqual(run.call_args.args, ([program, 'report-facet-members'],))
                request, dependencies = json.loads(run.call_args.kwargs['input'])
                self.assertEqual(request, names)
                self.assertCountEqual(dependencies, inputs)
                self.assertTrue(run.call_args.kwargs['check'])
                self.assertIs(run.call_args.kwargs['stdout'], subprocess.PIPE)
                for error in (PermissionError(), subprocess.CalledProcessError(2, [])):
                    run.reset_mock()
                    run.side_effect = error
                    with self.assertRaises(type(error)) as failure:
                        members(root, names, inputs, True)
                    self.assertIs(failure.exception, error)
                    run.assert_called_once()

    def test_direct_reader_uses_only_its_paired_publisher(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            package = root / 'worker'
            readers = package / 'tools/scripts/worktree'
            readers.mkdir(parents=True)
            adapter = readers / 'lean_module_shards.py'
            adapter.write_bytes((Path(__file__).resolve().parents[1] / 'report-shard-adapter.py').read_bytes())
            module = runpy.run_path(str(adapter), init_globals=dict(
                Path=Path, os=os, sys=sys, json=json, subprocess=subprocess, zipfile=zipfile))
            select = module['_worker_publication']
            selected = {'A': SimpleNamespace(source=Path('A.lean'), build=Path('lib/lean'),
                                             report=True, report_utility=None)}
            planner = root / '631/trureturing-compiler-publication'
            planner.parent.mkdir()
            planner.touch(mode=0o755)
            env = dict(GITHUB_WORKSPACE=str(root), PYTHONPATH=str(readers),
                       GITHUB_REPOSITORY='the-omega-institute/trureturing',
                       GITHUB_REF='refs/heads/dev', GITHUB_REF_PROTECTED='true',
                       GITHUB_WORKFLOW_REF='the-omega-institute/trureturing/.github/workflows/report-release-publish.yml@refs/heads/dev',
                       GITHUB_EVENT_NAME='workflow_dispatch', STRATALINT_CACHE_WRITES='true',
                       TRURETURING_REPORT_TARGETS=str(planner))
            for op, script in [('backfill', 'report_cache_backfill.py'), ('reuse', 'report_progress_reuse.py')]:
                owner = root / ('build/report-workflow' if op == 'backfill' else 'report-workflow')
                bridge = owner / '.github/actions/lean-report-cache/run.mjs'
                with self.subTest(operation=op), patch.dict(os.environ, env, clear=True), \
                        patch.object(sys, 'argv', [str(owner / '.github/scripts' / script)]):
                    os.environ.update(INPUT_OPERATION=op, LEAN_REPORT_CACHE_BRIDGE=str(bridge))
                    self.assertIsNone(select(root))  # The executable #631 planner cannot pack.
                    publisher = package / planner.name
                    publisher.touch(mode=0o644)
                    self.assertIsNone(select(root))
                    publisher.chmod(0o755)
                    for detail in (b'', b'{"bad_zip_file":"File is not a zip file"}'):
                        # f7fcbed6 returns plain stderr. af457969 also returns the ZIP cause.
                        rejected = subprocess.CompletedProcess([], 1, detail, b'invalid report ZIP for A\n')
                        with patch.object(subprocess, 'run', return_value=rejected) as run:
                            with self.assertRaisesRegex(ValueError, '^invalid report ZIP for A$') as error:
                                module['_pack_report'](select(root), root, selected, root / 'out', 'f' * 64, set())
                            run.assert_called_once()
                            self.assertEqual(run.call_args.args[0], [publisher, 'pack-report-shard'])
                            self.assertEqual(json.loads(run.call_args.kwargs['input'])['members'], ['A'])
                            self.assertIsInstance(error.exception.__cause__, zipfile.BadZipFile if detail else type(None))
                    os.environ['TRURETURING_SHARD_READER_DLL'] = str(package / 'managed/StrataLint.Lean.dll')
                    self.assertIsNone(select(root))
                    os.environ['STRATALINT_LEAN_PRODUCER_DLL'] = os.environ['TRURETURING_SHARD_READER_DLL']
                    self.assertEqual(select(root), publisher)
                    publisher.unlink()


if __name__ == '__main__':
    unittest.main()
