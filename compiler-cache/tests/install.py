"""Exercise admitted compiler publication installs through the released Chrono archive commands."""
from copy import deepcopy
import fcntl
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch

INSTALL_OUTPUTS = {"o":["1234567890abcdef.olean"],"i":"1234567890abcdef.ilean","c":"1234567890abcdef.c"}


def exercise_install(chrono, admission, stage, planner, request, index, plan):
    module = request['module']
    base = module.replace('.', '/')
    trace = 'lib/lean/' + base + '.trace'
    files = {trace: json.dumps(dict(outputs=INSTALL_OUTPUTS)).encode()}
    for path in ('lib/lean/' + base + '.olean', 'lib/lean/' + base + '.ilean', 'ir/' + base + '.c'):
        files[path] = b'Lean product'
        files[path + '.hash'] = b'1234567890abcdef'
    manifest = {module: dict(build='.', paths=list(files)), 'D5.Other': dict(build='.', paths=[])}
    archive = stage / 'shard.tar.gz'

    def run(members=manifest, payload=files, *, corrupt=False, conflict=False, changed_key=False):
        index_copy = deepcopy(index)
        desc = index_copy['shards']['part']
        with tarfile.open(archive, 'w:gz') as tar:
            for path, data in [('shard-members.json', json.dumps(members).encode()), *payload.items()]:
                header = tarfile.TarInfo(path)
                header.size = len(data)
                tar.addfile(header, BytesIO(data))
        desc.update(bytes=archive.stat().st_size, sha256=sha256(archive.read_bytes()).hexdigest())
        if changed_key:
            index_copy['targets'][module]['key'] = '34' * 32
        with tempfile.TemporaryDirectory(dir=stage) as private:
            parent = Path(private)
            destination = parent / 'build'
            destination.mkdir()
            if conflict:
                local = destination / trace
                local.parent.mkdir(parents=True)
                local.write_bytes(b'local build')
            records = [parent / name for name in ['request', 'index', 'plan', 'observation']]
            for path, record in zip(records, (request, index_copy, plan)):
                path.write_text(json.dumps(record))
            records[-1].write_bytes(subprocess.check_output(planner))
            if corrupt:
                with archive.open('r+b') as writer:
                    writer.write(b'!')
            command = [admission, 'install', *records, archive, parent / 'stage', destination, chrono]
            result = subprocess.run(command, capture_output=True)
            restored = {p.relative_to(destination).as_posix(): p.read_bytes() for p in destination.rglob('*') if p.is_file()}
            if not result.returncode:
                shutil.rmtree(parent / 'stage')
                subprocess.run(command, check=True, capture_output=True)
            return result.returncode, restored

    assert run() == (0, files)
    for options in [dict(corrupt=True), dict(changed_key=True), dict(members={module: manifest[module]}),
                    dict(members={**manifest, 'D5.Other': dict(build='.', paths=[trace])}),
                    dict(payload={**files, 'ir/' + base + '.c.hash': b'0000000000000000'})]:
        assert run(**options) == (2, {}), options
    assert run(conflict=True) == (2, {trace: b'local build'})
    exercise_restore_workspace(stage, chrono)


def exercise_download(exact, stage):
    contents = b'x' * (1024**2) + b'y'
    asset = dict(id=42, state='uploaded', size=len(contents), digest='sha256:' + sha256(contents).hexdigest())

    def run(argv, *, stdout, check):
        assert argv == ['gh', 'api', '-H', 'Accept: application/octet-stream',
                        exact.REPOSITORY + 'releases/assets/42']
        assert check
        stdout.write(contents)

    with (patch.object(exact.subprocess, 'run', side_effect=run),
          patch.object(exact.hashlib, 'file_digest', side_effect=AssertionError, create=True)):
        target = stage / 'downloaded'
        exact.download(asset, target)
        assert target.read_bytes() == contents
        with TestCase().assertRaisesRegex(ValueError, 'length or digest changed'):
            exact.download(dict(asset, digest='sha256:' + '0' * 64), stage / 'wrong-digest')

    def download(_asset, target, *, budget):
        target.write_bytes(contents)

    def slow_hash(_chunk):
        time.sleep(0.5)

    with (patch.object(exact, 'download_asset', side_effect=download),
          patch.object(exact.hashlib, 'sha256', return_value=SimpleNamespace(update=slow_hash))):
        with TestCase().assertRaisesRegex(TimeoutError, 'Release operation deadline exhausted'):
            exact.download(asset, stage / 'slow-hash', budget=exact.OperationBudget(0.2))


def exercise_final_install(exact, report, stage):
    command = stage / 'install'
    command.write_text(f'#!{sys.executable}\n'
                       'import sys, time\n'
                       'sys.stdin.read()\n'
                       'time.sleep(1.1)\n'
                       'print(\'{"restored":["D5.Example"]}\')\n')
    command.chmod(0o755)
    budget = exact.OperationBudget(1)
    assert report.chrono(command, [], {}, budget=budget, final_install=True) == {'restored': ['D5.Example']}
    with TestCase().assertRaisesRegex(TimeoutError, 'Release operation deadline exhausted'):
        report.chrono(command, [], {}, budget=budget, final_install=True)


def mock_live_install():
    cancel, command, stage_flag, staged, root_flag, target, lock_flag = sys.argv[1:]
    assert (command, stage_flag, root_flag, lock_flag) == ('install-groups', '--stage', '--host-root', '--try-lock')
    group, = json.load(sys.stdin)['groups']
    fd = os.open(target, os.O_RDONLY | os.O_DIRECTORY)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            if cancel == 'True':
                os.kill(os.getppid(), signal.SIGTERM)
            sys.exit(2)
        for path in group['paths']:
            os.link(Path(staged) / path, Path(target) / path)
        print(json.dumps({'restored': [group['id']]}))
    finally:
        os.close(fd)


def exercise_restore_workspace(stage, released_chrono):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    import exact
    import report
    import restore

    exercise_download(exact, stage)
    exercise_final_install(exact, report, stage)
    root = stage / 'checkout'
    destination = root / 'build'
    tools = stage / 'bin'
    tools.mkdir()
    admission = tools / 'trureturing-compiler-cache'
    admission.touch()
    entry = stage / 'admission-link'
    entry.symlink_to(admission)
    module = 'D5.Example'
    product, report_path = 'compiler-product', 'report-product'
    chosen = {'asset': {}, 'bytes': 1, 'sha256': 'a' * 64, 'plan': {}}
    responses = {
        'checkout': {'environment': [], 'input': {'source': 'Example.lean', 'compiler_input': 'key'},
                     'source': 'source'},
        'release': {'index.json': {}, 'compiler-plan-v2.json': {}},
        'compiler': chosen,
        'recheck': None,
    }

    def policy(executable, command, record, *paths, budget):
        assert executable == tools / 'trureturing-compiler-publication', executable
        if command in ('checkout', 'recheck'):
            assert paths[-1] == admission
        return responses[command]

    def download(asset, path, **kwargs):
        assert path.parent.parent == destination, path
        assert path.parent.stat().st_mode & 0o077 == 0
        path.write_text('{}')

    def admit(root, name, source, current, index, plan, archive, *tools, destination, **kwargs):
        assert archive.parents[1] == root / 'build'
        (destination / product).write_bytes(b'compiler')

    def paired(*args, admission, budget):
        assert admission == tools / 'trureturing-report-admission'
        work = args[-2]
        unpacked = work / 'report'
        unpacked.mkdir()
        (unpacked / report_path).write_bytes(b'report')
        return unpacked, [report_path]

    cancel_on_contention = False
    chrono = report.chrono

    def transfer(program, args, request, *, budget, final_install=False):
        command, _, unpacked, _, target, *flags = args
        assert command == 'install-groups'
        assert unpacked.stat().st_dev == target.stat().st_dev
        if final_install and budget is not None:
            assert target == destination and flags == ['--try-lock'], args
            if not cancel_on_contention:
                return chrono(released_chrono, args, request, budget=budget, final_install=True)
            fixture = ['-B', __file__, str(cancel_on_contention)]
            return chrono(sys.executable, [*fixture, *args], request, budget=budget, final_install=True)
        assert flags == [] and final_install == (target == destination), args
        group, = request['groups']
        assert group['id'] == module
        if any((target / path).exists() for path in group['paths']):
            return {'restored': []}
        for path in group['paths']:
            os.link(unpacked / path, target / path)
        return {'restored': [module]}

    with (patch.object(exact, 'policy', side_effect=policy), patch.object(exact, 'api', return_value={}),
          patch.object(exact, 'download', side_effect=download), patch.object(restore, 'admit_staged', side_effect=admit),
          patch.object(report, 'paired_report', side_effect=paired), patch.object(report, 'chrono', side_effect=transfer)):
        assert exact.restore(root, module, 'version', destination, 'chrono', entry, with_report=True) == module
        assert {p.name: p.read_bytes() for p in destination.iterdir()} == {product: b'compiler', report_path: b'report'}
        (destination / product).unlink()
        with TestCase().assertRaisesRegex(ValueError, 'local products conflict'):
            exact.restore(root, module, 'version', destination, 'chrono', entry, with_report=True)
        assert list(destination.iterdir()) == [destination / report_path]
        assert exact.restore(root, module, 'version', destination, 'chrono', entry) == module
        assert (destination / product).read_bytes() == b'compiler'
        (destination / product).unlink()

        (destination / report_path).rename(destination / 'unaffected')

        def restore_with_budget(seconds):
            return exact.restore(root, module, 'version', destination, 'chrono', entry,
                                 with_report=True, budget=exact.OperationBudget(seconds))

        def interrupted(signum, _frame):
            raise InterruptedError(signum)

        fd = os.open(destination, os.O_RDONLY | os.O_DIRECTORY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            with TestCase().assertRaises(subprocess.CalledProcessError) as error:
                restore_with_budget(1)
            assert error.exception.returncode == 2
            assert [p.name for p in destination.iterdir()] == ['unaffected']

            cancel_on_contention = True
            previous = signal.signal(signal.SIGTERM, interrupted)
            try:
                with TestCase().assertRaises(InterruptedError) as error:
                    restore_with_budget(5)
                assert error.exception.args == (signal.SIGTERM,)
                assert [p.name for p in destination.iterdir()] == ['unaffected']
            finally:
                signal.signal(signal.SIGTERM, previous)
                cancel_on_contention = False
        finally:
            os.close(fd)
        assert restore_with_budget(5) == module
        assert {p.name: p.read_bytes() for p in destination.iterdir()} == {
            product: b'compiler', report_path: b'report', 'unaffected': b'report',
        }
        (destination / 'unaffected').unlink()
        (destination / product).unlink()

    parent_link = stage / 'parent-link'
    parent_link.symlink_to(root, target_is_directory=True)
    destination_link = stage / 'destination-link'
    destination_link.symlink_to(destination, target_is_directory=True)
    for unsafe in (parent_link / 'build', destination_link):
        with TestCase().assertRaisesRegex(ValueError, 'unsafe compiler destination'):
            restore.restore_workspace(unsafe)

    checkout_module = SimpleNamespace(package='trureturing', build=Path('.'), source=Path('Example.lean'),
                                      extra_builds=(), conditional_backends=False, shared_builds=(), plugin_input=False)
    cache = SimpleNamespace(checkout_targets=lambda *args, **kwargs: ({module: checkout_module}, {module: {}}),
                            materialize_shared=None)
    remote = SimpleNamespace(download=download)
    index = dict(kind='compiler', targets={module: {'shard': 'part'}}, shards={'part': {}})
    with (patch.dict(sys.modules, {'lean_module_cache': cache, 'lean_module_shards': SimpleNamespace(restore_shard=None)}),
          patch.object(restore, 'publication_plan', return_value={'compiler_dag': {'environment': []}}),
          patch.object(restore, 'admit_staged', side_effect=admit)):
        assert restore.restore_one(root, module, destination, index, remote, 'chrono', entry) == module
        assert (destination / product).read_bytes() == b'compiler'
        assert sorted(p.name for p in destination.iterdir()) == sorted([product, report_path])


if __name__ == '__main__':
    mock_live_install()
