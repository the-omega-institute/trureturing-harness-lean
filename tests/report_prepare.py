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
MEASURE = 'TRURETURING_REPORT_PREPARE_MEASURE_AREA'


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
        self.env.pop(MEASURE, None)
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


class MeasuredPreparation(unittest.TestCase):
    """Run the native measurement with instrumented Lake and Inspector entry points."""

    def setUp(self):
        import shutil
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.area = self.root / 'bench with spaces'
        self.area.mkdir()
        self.targets = self.area / 'targets'
        self.targets.write_text(TARGETS + '\n')
        self.result = self.area / 'report-prepare.json'
        producer = self.root / 'released producer.dll'
        producer.touch()
        self.env = os.environ | {MEASURE: str(self.area), 'STRATALINT_LEAN_PRODUCER_DLL': str(producer),
                                 'FULL_BUILD': '1', 'PYTHON': sys.executable, 'BASH': shutil.which('bash')}
        cache = self.root / 'tools/scripts/worktree/lean-cache-run.sh'
        cache.parent.mkdir(parents=True)
        cache.write_text("""set -eu
test "$FULL_BUILD" = 0
test -f "$STRATALINT_LEAN_PRODUCER_DLL"
test -x "$1"
test "$2" = --measure-with-writer
echo writer >> calls
export TEST_WRITER=owned
exec "$@"
""")
        inspector = self.root / 'tools/lean-inspector'
        inspector.mkdir()
        (inspector / 'native.py').write_text("""def state(root):
    return root / '.lake/build/lean-inspector'
""")
        (self.root / 'lake.py').write_text("""import os, sys
from pathlib import Path
assert os.environ['TEST_WRITER'] == 'owned'
args = sys.argv[1:]
with open('calls', 'a') as out:
    print(' '.join(args), file=out)
if os.environ.get('FAIL') == args[0]:
    sys.exit(37)
if args[0] == '--log-level=info' and os.environ.get('READER') != 'absent':
    reader = Path('.lake/build/lean-inspector/producer/bin/reportWorkspace')
    reader.parent.mkdir(parents=True, exist_ok=True)
    if os.environ.get('READER') != 'reuse':
        reader.write_text('different executable bytes')
""")
        (inspector / 'scoped.py').write_text("""import os, re, sys
def require_writer():
    assert os.environ['TEST_WRITER'] == 'owned'
def parse_targets(value):
    roots = value.split()
    if not roots or not all(re.fullmatch(r"[A-Za-z][A-Za-z0-9.']*", name) for name in roots):
        raise ValueError('invalid scoped roots')
    return sorted(set(roots))
class Entry:
    def __init__(self, root, temporary, logs, *, driver):
        assert driver == 'lake' and temporary == logs
        self.environment = dict(os.environ)
    def provision(self):
        require_writer()
        with open('calls', 'a') as out:
            print('provision', file=out)
    def discover(self, roots, *, writer_owned=False):
        assert writer_owned and roots == ["D5.S3.A'", 'D5.S3.One']
        with open('calls', 'a') as out:
            print('discover', file=out)
        return ['Reg.Aux', *roots], None
    def lake_workspace(self, *args):
        return [sys.executable, '-I', '-B', 'lake.py', *args]
def preparation_targets(scope):
    return ['+mod/' + root for root in scope]
""")
        (inspector / 'build_inputs.py').write_text("""import os
FACET_PROGRAMS = ['leanInspector/inputDiscovery', 'leanInspector/reportInspector']
TOOLS = [*FACET_PROGRAMS, 'leanInspector/reportWorkspace']
if os.environ.get('FAIL') == 'targets':
    TOOLS.append('unexpected')
def prepare_server(*, environment):
    assert environment['TEST_WRITER'] == 'owned'
    with open('calls', 'a') as out:
        print('verify', file=out)
    if environment.get('FAIL') == 'verify':
        raise ValueError('program bytes differ')
""")

    def call(self, *args, **extra):
        log = self.root / 'calls'
        log.unlink(missing_ok=True)
        self.result.unlink(missing_ok=True)
        process = subprocess.run([PROGRAM, *args], cwd=self.root, env=self.env | extra, capture_output=True)
        return process, log.read_text().splitlines() if log.is_file() else []

    def test_split_build_verified_under_one_writer(self):
        for mode, rebuilt in [('new', 1), ('replace', 1), ('reuse', 0)]:
            reader = self.root / '.lake/build/lean-inspector/producer/bin/reportWorkspace'
            if mode == 'replace':
                reader.write_text('previous executable bytes')
            process, calls = self.call('--targets', TARGETS, READER=mode)
            self.assertEqual(process.returncode, 0, process.stderr)
            self.assertEqual(calls, ['writer', 'provision', 'discover',
                "--log-level=error build leanInspector/inputDiscovery leanInspector/reportInspector +mod/Reg.Aux +mod/D5.S3.A' +mod/D5.S3.One",
                '--log-level=info build leanInspector/reportWorkspace', 'verify'])
            metrics = json.loads(self.result.read_bytes())
            self.assertEqual(set(metrics), {'common_target_seconds', 'extra_build_seconds', 'extra_targets',
                'program_verification_seconds', 'program_verifications', 'workspace_readers_rebuilt'})
            self.assertEqual(metrics['extra_targets'], ['leanInspector/reportWorkspace'])
            self.assertEqual(metrics['program_verifications'], 1)
            self.assertEqual(metrics['workspace_readers_rebuilt'], rebuilt)
            for field in ('common_target_seconds', 'extra_build_seconds', 'program_verification_seconds'):
                self.assertGreater(metrics[field], 0)

    def test_failures_do_not_publish_metrics(self):
        for failure, reader, status, count in (
            ('targets', '', 1, 3), ('--log-level=error', '', 1, 4),
            ('--log-level=info', '', 1, 5), ('', 'absent', 1, 5), ('verify', '', 1, 6),
        ):
            with self.subTest(failure=failure, reader=reader):
                process, calls = self.call('--targets', TARGETS, FAIL=failure, READER=reader)
                self.assertEqual((process.returncode, len(calls)), (status, count), process.stderr)
                self.assertFalse(self.result.exists())
        for args, status, count in [(('--targets', 'Wrong.Root'), 1, 1), (('--full',), 2, 0)]:
            process, calls = self.call(*args)
            self.assertEqual((process.returncode, len(calls)), (status, count), process.stderr)
            self.assertFalse(self.result.exists())
        self.targets.write_text('\n')
        process, calls = self.call('--targets', TARGETS)
        self.assertEqual((process.returncode, calls), (1, ['writer']), process.stderr)
        self.assertFalse(self.result.exists())


class BenchmarkCheckout(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        base = Path(temporary.name).resolve()
        self.root, self.area, self.control = [base / name for name in ('host', 'bench area', 'controller')]
        for path in (self.root / 'Meta', self.area, self.control / 'Meta/report-prepare',
                     self.control / '.config/mise/conf.d'):
            path.mkdir(parents=True)
        subprocess.run(['git', 'init', '-q'], cwd=self.root, check=True)
        (self.area / 'targets').write_text(TARGETS + '\n')
        (self.control / 'Meta/report-prepare/mise.toml').write_text('pin')
        for name in ('reg-interface', 'reg-workspace'):
            (self.control / '.config/mise/conf.d' / (name + '.toml')).touch()
        self.workspace = base / 'workspace'
        self.workspace.write_text("""#!/usr/bin/env python3
import os, signal, sys
from pathlib import Path
root = Path.cwd()
assert sys.argv[1:] == ['--host-root', str(root), 'prepare', os.environ['ROOTS']]
assert 'STRATALINT_LEAN_PRODUCER_DLL' not in os.environ
assert Path(os.environ['TRURETURING_REG_CONFIG_DIR']) == Path(os.environ['CONTROL']) / '.config/mise/conf.d'
assert not os.path.lexists(root / 'tools') and not os.path.lexists(root / 'Meta/tools-release.json')
assert (root / 'Meta/report-prepare/mise.toml').read_text() == 'pin'
mode = os.environ['MODE']
out = Path(os.environ['TRURETURING_REPORT_PREPARE_MEASURE_AREA'])
assert (out / 'targets').read_text().rstrip('\\n') == sys.argv[-1]
config = root / 'tools/lean-inspector-reg/.lake/config'
if mode == 'linked-parent':
    (root / 'tools').symlink_to(os.environ['CONTROL'], target_is_directory=True)
else:
    config.parent.mkdir(parents=True)
    if mode == 'linked-config':
        config.symlink_to(root / 'Meta', target_is_directory=True)
    else:
        config.mkdir()
        (config / 'result').write_text('compiled')
if mode == 'interrupt':
    os.kill(os.getppid(), signal.SIGKILL)
if mode != 'missing':
    (out / 'report-prepare.json').write_text('' if mode == 'empty' else '{"program_verifications":1}')
sys.exit(23 if mode == 'failure' else 0)
""")
        self.workspace.chmod(0o755)
        self.env = os.environ | dict(CONTROL=str(self.control), ROOTS=TARGETS, STRATALINT_LEAN_PRODUCER_DLL='old')
        self.tools = self.root / 'tools'
        self.lock = self.root / 'Meta/tools-release.json'
        self.slot = self.root / 'Meta/report-prepare'
        self.config = self.area / 'prepared-lake-config'
        self.metrics = self.area / 'report-prepare.json'

    def call(self, mode, code):
        result = subprocess.run([PROGRAM, 'benchmark', '--area', self.area, '--workspace', self.workspace,
                                 '--controller', self.control], cwd=self.root, env=self.env | {'MODE':mode},
                                capture_output=True, timeout=20)
        self.assertEqual(result.returncode, code, result.stderr)
        return result

    def test_success_and_failures_restore_original_paths_and_protect_outputs(self):
        self.tools.symlink_to('missing-tools')
        self.lock.symlink_to('missing-lock')
        for mode, code in [('failure',23), ('missing',2), ('empty',2), ('linked-config',2), ('linked-parent',2), ('ok',0)]:
            with self.subTest(mode=mode):
                self.call(mode, code)
                self.assertEqual(os.readlink(self.tools), 'missing-tools')
                self.assertEqual(os.readlink(self.lock), 'missing-lock')
                self.assertFalse(os.path.lexists(self.slot))
                self.assertEqual(self.metrics.exists(), code == 0)
                self.assertEqual(self.config.exists(), code == 0)
        self.assertEqual((self.config / 'result').read_text(), 'compiled')
        self.assertEqual(json.loads(self.metrics.read_bytes()), {'program_verifications':1})
        self.assertIn(b'already occupied', self.call('ok',2).stderr)

    def test_interrupted_child_recovery_and_retry(self):
        self.tools.mkdir()
        (self.tools / 'historical').write_text('retained')
        self.call('interrupt', -9)
        self.call('ok', 0)
        self.assertEqual((self.tools / 'historical').read_text(), 'retained')
        self.assertFalse(os.path.lexists(self.lock))
        self.assertFalse(os.path.lexists(self.slot))
        self.assertTrue(self.metrics.is_file())

    def test_refuse_tracked_tools_and_preexisting_slot(self):
        self.slot.symlink_to('missing')
        self.call('ok', 2)
        self.assertEqual(os.readlink(self.slot), 'missing')
        self.slot.unlink()
        self.tools.mkdir()
        (self.tools / 'tracked').write_text('keep')
        subprocess.run(['git', 'add', '--', 'tools'], cwd=self.root, check=True)
        self.call('ok', 2)
        self.assertEqual((self.tools / 'tracked').read_text(), 'keep')
        self.assertFalse(self.metrics.exists())

    def test_prepared_config_for_retained_readers(self):
        self.tools.mkdir()
        self.call('ok', 0)
        active = self.tools / 'lean-inspector-reg/.lake/config'
        run = [PROGRAM, 'with-prepared-config', '--area', self.area, '--', sys.executable, '-c']
        check = (
            "from pathlib import Path; import sys; "
            "assert Path(sys.argv[1], 'result').read_text() == 'compiled'; "
            "sys.exit(int(sys.argv[2]))"
        )
        for code in (0, 23):
            result = subprocess.run([*run, check, active, str(code)], cwd=self.root, capture_output=True)
            self.assertEqual(result.returncode, code, result.stderr)
            self.assertFalse(active.exists())
        active.mkdir()
        (active / 'prior').write_text('original')
        crash = 'import os, signal; os.kill(os.getppid(), signal.SIGKILL)'
        self.assertEqual(subprocess.run([*run, crash], cwd=self.root).returncode, -9)
        self.assertEqual((active / 'result').read_text(), 'compiled')
        result = subprocess.run([*run, check, active, '19'], cwd=self.root, capture_output=True)
        self.assertEqual(result.returncode, 19, result.stderr)
        self.assertEqual((active / 'prior').read_text(), 'original')
        self.assertFalse((active.parent / '.report-prepare-reader').exists())
        self.assertEqual((self.config / 'result').read_text(), 'compiled')

    def test_recover_interrupted_output_renames(self):
        work = self.area / '.report-prepare-work'
        work.mkdir()
        (work / 'targets').write_bytes((self.area / 'targets').read_bytes())
        (work / 'ready').touch()
        (work / 'report-prepare.json').write_text('{"program_verifications":1}')
        self.config.mkdir()
        (self.config / 'result').write_text('original')
        self.call('failure', 0)
        self.assertEqual((self.config / 'result').read_text(), 'original')
        self.assertEqual(json.loads(self.metrics.read_bytes()), {'program_verifications':1})
        self.assertFalse(work.exists())


class FullPreparation(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.declaration = self.root / 'lean-report-inputs.json'
        def paths(*patterns):
            return {'include': [{'pattern': p, 'optional': False} for p in patterns], 'exclude': []}
        self.spec = dict(schema_version=1, report_modules=paths('D5/**/*.lean', 'Reg/Other.lean'),
                         config_inputs=paths(), inspector_sources=paths(),
                         producer_scopes={'lean-report': paths('lean-report-inputs.json', 'tools/scripts/report/lean-report-selection.py'),
                                          'scribe-content': paths()})
        self.declaration.write_text(json.dumps(self.spec))
        for module in ['D5/Real.lean','Reg/Other.lean']:
            path=self.root/module
            path.parent.mkdir(exist_ok=True)
            path.touch()
        producer = self.root / 'public producer.dll'
        producer.touch()
        self.env = os.environ | dict(FULL_BUILD='1', STRATALINT_LEAN_PRODUCER_DLL=str(producer),
                                     PATH=str(self.root) + os.pathsep + os.environ['PATH'])
        self.env.pop('STRATALINT_LEAN_BUILD_TARGETS', None)
        self.env.pop(MEASURE, None)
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

    def test_declaration_and_registered_file_rejections(self):
        import copy
        for case in ('version', 'extra', 'malformed-optional', 'positional-pathset', 'positional-include',
                     'bad-unexpanded', 'missing-anchor', 'unsafe-path', 'missing-required', 'excluded',
                     'non-lean', 'duplicate-field', 'module-conflict'):
            with self.subTest(case=case):
                data=copy.deepcopy(self.spec)
                if case=='version': data['schema_version']=True
                if case=='extra': data['unknown']={}
                if case=='malformed-optional': data['report_modules']['include'][0]['optional']=1
                if case=='positional-pathset': data['config_inputs']=[[],[]]
                if case=='positional-include': data['report_modules']['include'][0]=['D5/**/*.lean',False]
                if case=='bad-unexpanded': data['dependency_sources']=None
                if case=='missing-anchor': data['producer_scopes']['lean-report']['include'].pop()
                if case=='unsafe-path': data['inspector_sources']['exclude']=['a/../b']
                if case=='missing-required': data['report_modules']['include'][0]['pattern']='missing/*.lean'
                if case=='excluded': data['report_modules']['exclude']=['D5/**']
                if case=='non-lean': data['report_modules']['include'][0]['pattern']='lean-report-inputs.json'
                if case=='module-conflict':
                    (self.root/'D5.Real.lean').touch()
                    data['report_modules']['include'].append({'pattern':'D5.Real.lean','optional':False})
                contents=json.dumps(data)
                if case=='duplicate-field': contents=contents.replace('"schema_version": 1','"schema_version": 1,"schema_version": 1')
                self.declaration.write_text(contents)
                p,calls=self.call()
                self.assertEqual((p.returncode,calls),(2,[]),p.stderr)

    def test_full_declaration_root_exit_codes(self):
        for value, status in [
            ('null', 1), ('true', 1), ('false', 1), ('42', 1), (' -1.25e7\n', 1),
            ('NaN', 1), ('Infinity', 1), ('-Infinity', 1),
            ('[]', 2), ('"text"', 2), ('{}', 2), ('', 2), ('tru', 2),
            ('null false', 2), ('nan', 2), ('1x', 2), ('1e', 2), ('1.', 2),
        ]:
            with self.subTest(value=value):
                self.declaration.write_text(value)
                process, calls = self.call()
                self.assertEqual((process.returncode, calls), (status, []), process.stderr)

    def test_symlinks_literal_brackets_and_excluded_subtrees(self):
        import copy
        import os
        target=self.root/'D5/Real.lean'
        (self.root/'D5/link.lean').symlink_to(target)
        (self.root/'D5/dir.lean').symlink_to(self.root/'Reg',target_is_directory=True)
        (self.root/'D5/[12].lean').touch()
        for pattern,exclude,ok in [
            ('D5/**/*.lean',[],False),('D5/link.lean',[],False),
            ('D5/dir.lean/*.lean',[],False),('D5/**/*.lean',['D5/link.lean'],True),
            ('D5/[12].lean',[],True),('**/Real.lean',[],True)]:
            with self.subTest(pattern=pattern,exclude=exclude):
                data=copy.deepcopy(self.spec)
                data['report_modules']={'include':[{'pattern':pattern,'optional':False}],'exclude':exclude}
                self.declaration.write_text(json.dumps(data))
                p,calls=self.call()
                self.assertEqual(p.returncode,0 if ok else 2,p.stderr)
                if not ok:self.assertEqual(calls,[])
        (self.root/'D5/link.lean').unlink()
        os.mkfifo(self.root/'D5/nonregular.lean')
        self.declaration.write_text(json.dumps(self.spec))
        p,calls=self.call()
        self.assertEqual((p.returncode,calls),(2,[]),p.stderr)
        original=self.root/'original.json'
        self.declaration.rename(original)
        self.declaration.symlink_to(original)
        p,calls=self.call()
        self.assertEqual((p.returncode,calls),(2,[]),p.stderr)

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
