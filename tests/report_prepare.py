"""Run the production scoped preparation command against its two host processes."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

PROGRAM = Path(sys.argv.pop(1)).resolve()
DLL = 'tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll'
TARGETS = "D5.S3.One D5.S3.A' D5.S3.One"


PROCESS_CASES = "3:3 23:23 127:127 255:255 -15:143"


def process_cases():
    return [tuple(map(int, token.split(':'))) for token in PROCESS_CASES.split()]


class ReportPrepare(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.bin = self.root / 'bin'
        self.bin.mkdir()
        self.env = dict(os.environ, PATH=str(self.bin) + os.pathsep + os.environ['PATH'])
        self.env.pop('STRATALINT_LEAN_PRODUCER_DLL', None)
        for program, script in {
            'dotnet': """import pathlib
assert sys.argv[1:] == ['build', 'tools/StrataLint.Lean/StrataLint.Lean.csproj', '-c', 'Release', '--nologo']
print('producer-build')
if not os.environ.get('OMIT_BUILD_OUTPUT'):
    dll = pathlib.Path('tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll')
    dll.parent.mkdir(parents=True, exist_ok=True)
    dll.write_bytes(b'dll')
""", 'bash': """assert len(sys.argv) == 4
assert sys.argv[1:3] == ['tools/scripts/worktree/lean-cache-run.sh', '--build-report-scope']
with open('received.json', 'w') as output:
    json.dump([sys.argv[3], os.environ['STRATALINT_LEAN_PRODUCER_DLL'],
               os.environ.get('STRATALINT_LEAN_SCOPE_SELECTOR')], output)
sys.stdout.buffer.write(b'out 1\\r\\nout 2\\r')
sys.stderr.buffer.write(b'err\\n')
"""}.items():
            shim = self.bin / program
            shim.write_text("#!/usr/bin/env python3\nimport json, os, sys\n" + script + """
sys.stdout.flush()
sys.stderr.flush()
code = int(os.environ.get('RETURN_' + os.path.basename(sys.argv[0]), '0'))
if code < 0:
    os.kill(os.getpid(), -code)
sys.exit(code)
""")
            shim.chmod(0o755)

    def call(self, *args, code=0):
        out = subprocess.run([PROGRAM, *args], cwd=self.root, env=self.env, capture_output=True)
        self.assertEqual(out.returncode, code, out)
        return out

    def test_absent_and_empty_build_the_default(self):
        for default in (None, ''):
            with self.subTest(default=default):
                if default is not None:
                    self.env['STRATALINT_LEAN_PRODUCER_DLL'] = default
                out = self.call('--targets', TARGETS)
                self.assertEqual((out.stdout, out.stderr), (b'producer-build\n', b''))
                self.assertEqual(json.loads((self.root / 'received.json').read_bytes()),
                                 [TARGETS, str(self.root / DLL), None])

    def test_explicit_producer_and_selector(self):
        path = self.root / 'custom producer'
        path.touch()
        self.env.update(STRATALINT_LEAN_PRODUCER_DLL=str(path), STRATALINT_LEAN_SCOPE_SELECTOR='custom-selector')
        out = self.call('--targets', TARGETS)
        self.assertEqual((out.stdout, out.stderr), (b'', b''))
        self.assertEqual(json.loads((self.root / 'received.json').read_bytes()), [TARGETS, str(path), 'custom-selector'])

    def test_relative_missing_and_directory_are_rejected(self):
        (self.root / 'relative.dll').touch()
        for bad in ('relative.dll', str(self.root / 'missing'), str(self.root)):
            with self.subTest(bad=bad):
                self.env['STRATALINT_LEAN_PRODUCER_DLL'] = bad
                out = self.call('--targets', TARGETS, code=2)
                self.assertIn(b'missing prebuilt Lean producer DLL', out.stderr)
                self.assertFalse((self.root / 'received.json').exists())

    def test_successful_build_must_produce_the_dll(self):
        self.env['OMIT_BUILD_OUTPUT'] = '1'
        self.call('--targets', TARGETS, code=2)
        self.assertFalse((self.root / 'received.json').exists())

    def test_dotnet_failure_and_signals_stop_preparation(self):
        for child, code in process_cases():
            self.env['RETURN_dotnet'] = str(child)
            self.call('--targets', TARGETS, code=code)
            self.assertFalse((self.root / 'received.json').exists())

    def test_cache_failure_replays_both_streams_and_returns_the_status(self):
        for child, code in process_cases():
            self.env['RETURN_bash'] = str(child)
            out = self.call('--targets', TARGETS, code=code)
            self.assertEqual(out.stdout, b'producer-build\n')
            self.assertEqual(out.stderr, b'out 1\nout 2\nerr\n')

    def test_usage_is_scoped_and_keeps_whitespace_for_the_cache_owner(self):
        for args in ([], ['--targets'], ['--targets', ''], ['--unexpected', 'a'], ['--targets', 'a', 'b']):
            self.call(*args, code=64)
        self.call('--targets', '  ')
        self.assertEqual(json.loads((self.root / 'received.json').read_bytes())[0], '  ')


class FullPreparation(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        reader = self.root / 'tools/scripts/report/lean-report-selection.py'
        reader.parent.mkdir(parents=True)
        reader.write_text("""class Selection:
    def __init__(self, repository):
        assert repository.is_dir()
    def modules(self):
        return {'D5.Real': 'D5/Real.lean', 'Reg.Other': 'Reg/Other.lean'}
""")
        producer = self.root / 'public producer.dll'
        producer.touch()
        self.env = os.environ | dict(FULL_BUILD='1', STRATALINT_LEAN_PRODUCER_DLL=str(producer),
                                     PATH=str(self.root) + os.pathsep + os.environ['PATH'])
        self.env.pop('STRATALINT_LEAN_BUILD_TARGETS', None)
        for name, body in {
            'dotnet': """assert sys.argv[1:] == [os.environ['STRATALINT_LEAN_PRODUCER_DLL'], 'lean-utility-input']
print(json.dumps([{'modulePath': 'D5/Real.lean', 'claimModule': 'Claims.Real'},
                  {'modulePath': 'Reg/Other.lean', 'claimModule': 'Claims.Real'},
                  {'modulePath': 'Else.lean', 'claimModule': 'Claims.Out'}]))
sys.exit(int(os.environ.get('FAIL_DISCOVERY', '0')))
""",
            'bash': """mode = sys.argv[2]
assert sys.argv[1] == 'tools/scripts/worktree/lean-cache-run.sh'
row = [mode, *sys.argv[3:]] if mode == '--build-report-programs' else [mode, json.loads(pathlib.Path(sys.argv[3]).read_bytes())]
with open('calls.jsonl', 'a') as out:
    print(json.dumps(row), file=out)
print(mode)
print(mode + ' stderr', file=sys.stderr)
if os.environ.get('FAIL_STAGE') == mode:
    sys.exit(37)
""",
        }.items():
            exe = self.root / name
            exe.write_text('#!/usr/bin/env python3\nimport json, os, pathlib, sys\n' + body)
            exe.chmod(0o755)

    def call(self, **extra):
        log = self.root / 'calls.jsonl'
        log.unlink(missing_ok=True)
        p = subprocess.run([PROGRAM, '--full'], cwd=self.root, env=self.env | extra, capture_output=True)
        calls = [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []
        return p, calls

    def test_programs_and_registered_utility_claims(self):
        p, calls = self.call(STRATALINT_LEAN_BUILD_TARGETS='["B.A/X","A","A"]')
        self.assertEqual((p.returncode, p.stdout, p.stderr), (0, b'', b''))
        self.assertEqual(calls, [['--build-report-programs', 'A', 'B.A/X', 'leanInspector/inputDiscovery',
                                  'leanInspector/reportInspector', 'leanInspector/reportWorkspace'],
                                 ['--build-report-modules', ['Claims.Real', 'D5.Real',
                                                            'LeanInformationAudit.TemplateEnrollment', 'Reg.Other']]])
        p, calls = self.call()
        self.assertEqual(p.returncode, 0)
        self.assertIn('reg/Reg', calls[0])

    def test_explicit_full_consent_and_program_validation_precede_compilation(self):
        for flags in ({'FULL_BUILD': flag} for flag in ('', '0', '01')):
            p, calls = self.call(**flags)
            self.assertEqual((p.returncode, calls), (2, []))
            self.assertIn(b'full report preparation requires FULL_BUILD=1', p.stderr)
        for invalid in ('{}', 'null', '["A/B/C"]', '["A/"]', '["/B"]', '["9a"]', '["A/-bad"]', '[false]'):
            p, calls = self.call(STRATALINT_LEAN_BUILD_TARGETS=invalid)
            self.assertEqual((p.returncode, calls), (2, []))
            self.assertIn(b'invalid preparation targets', p.stderr)

    def test_discovery_and_compiler_failures_stop_in_order(self):
        p, calls = self.call(FAIL_DISCOVERY='39')
        self.assertEqual((p.returncode, calls), (39, []))
        for count, stage in enumerate(('--build-report-programs', '--build-report-modules'), 1):
            p, calls = self.call(FAIL_STAGE=stage)
            self.assertEqual((p.returncode, len(calls), calls[-1][0]), (37, count, stage))
            self.assertIn(stage.encode() + b' stderr', p.stderr)
            self.assertEqual(p.stdout, b'')


if __name__ == '__main__':
    unittest.main()
