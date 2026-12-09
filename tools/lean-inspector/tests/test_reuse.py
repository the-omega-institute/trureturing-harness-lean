"""Synthetic inputs and execution registration tests for report consumers."""
import copy
import importlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "tools/scripts/report"))
import build_inputs
selection = importlib.import_module("lean-report-selection")

EXECUTION = dict(toolchain='lean-toolchain', tools=['lake', 'lean'], platform=['system', 'machine'],
    environment=['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'ELAN_TOOLCHAIN', 'LEAN_OPTS'])


class ReuseTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='report entry reuse ')
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        paths = lambda *values: dict(include=[dict(pattern=v, optional=False) for v in values], exclude=[])
        self.policy = dict(schema_version=1,
            report_modules=paths('D5/**/*.lean'), inspector_sources=paths('Inspector.lean'),
            dependency_sources=paths('Audit.lean'), config_inputs=paths('lean-toolchain', 'lakefile.toml'),
            producer_scopes={'lean-report': paths('lean-report-inputs.json',
                'tools/scripts/report/lean-report-selection.py', 'producer.py'),
                'scribe-content': dict(include=[], exclude=[])}, report_execution=copy.deepcopy(EXECUTION))
        for path, value in {'D5/A.lean': 'def a := 1\n', 'Audit.lean': 'def audit := 1\n',
                'Inspector.lean': 'def inspector := 1\n', 'producer.py': '# producer\n',
                'lean-toolchain': 'fixture\n', 'lakefile.toml': 'name = "fixture"\n',
                'lake-manifest.json': json.dumps({'packages': [{'name': 'mathlib', 'rev': 'a' * 40}]})}.items():
            self.write(path, value)
        self.write_policy()
        loader = Path('tools/scripts/report/lean-report-selection.py')
        (self.root / loader).parent.mkdir(parents=True)
        shutil.copyfile(ROOT / loader, self.root / loader)

    def write(self, path, value):
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(value)

    def write_policy(self):
        self.write('lean-report-inputs.json', json.dumps(self.policy))

    def test_build_preparation_preserves_registered_program_targets(self):
        selected = ["regInspector/compiledJudgeTests", "leanInspector/reportInspector"]
        key = "STRATALINT_LEAN_BUILD_TARGETS"
        with patch.dict(os.environ, {key: json.dumps(selected)}):
            self.assertEqual(build_inputs.selected_programs(), selected)
        for invalid in ("regInspector", ["../Reg"], ["regInspector/compiledJudgeTests/extra"]):
            with self.subTest(targets=invalid), patch.dict(os.environ, {key: json.dumps(invalid)}):
                with self.assertRaisesRegex(ValueError, "invalid preparation targets"):
                    build_inputs.selected_programs()

    def test_execution_registration_is_explicit_and_strict(self):
        try:
            selection.Selection(self.root).validate('lean-report')
        except ValueError as error:
            self.fail('[FAIL] registered_execution_rejected: ' + str(error))
        original = copy.deepcopy(self.policy)
        for bad in [None, {}, dict(EXECUTION, tools=['lake', 'shell']),
                    dict(EXECUTION, tools=['lake']), dict(EXECUTION, platform=['system', 'system']),
                    dict(EXECUTION, environment=['PATH']), dict(EXECUTION, commands=['anything'])]:
            with self.subTest(contract=bad):
                self.policy['report_execution'] = bad
                self.write_policy()
                with self.assertRaisesRegex(ValueError, 'report_execution'):
                    selection.Selection(self.root)
        self.policy = original
        del self.policy['report_execution']
        self.write_policy()
        selection.Selection(self.root).validate('lean-report')
