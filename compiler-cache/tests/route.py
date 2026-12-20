"""Compare route outcomes through the installed fetch executable."""
import hashlib
import json
import os
from pathlib import Path
import signal
import sys
import time

COMPATIBILITY_SOURCES = ["zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz", "0000000000000000000000000000000000000000"]
SOURCE = 'a' * 40
VERSION = 'lean-modules-' + SOURCE
TIMEOUT = 'STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS'


def mock_command():
    root = Path.cwd()
    command = Path(sys.argv[0]).name
    if command == 'git':
        arg = sys.argv[-1]
        print({'--show-toplevel': root, 'HEAD': SOURCE}.get(arg, '.git'))
    elif command == 'gh':
        route = sys.argv[-1].split('trureturing/', 1)[1]
        with (root / 'requests').open('a') as log:
            print(route, file=log)
        delay = json.loads(os.environ.get('REQUEST_DELAYS', '{}')).get(route)
        if delay is not None:
            with (root / 'child-pid').open('w') as pid:
                print(os.getpid(), file=pid)
            if os.environ.get('CANCEL_FETCH'):
                os.kill(os.getppid(), signal.SIGTERM)
            time.sleep(delay)
        if route == 'releases/tags/' + VERSION + '-report':
            if os.environ.get('REPORT_AVAILABLE'):
                print('HTTP/2.0 200 OK\n\n{}')
                return
            print('HTTP/2.0 404 Not Found\n\n{"message":"Not Found","status":"404"}')
            sys.exit(1)
        print('{"version":"' + VERSION + '"}' if '/assets/' in route else '{}', end='')
    elif command == 'trureturing-compiler-publication':
        if sys.argv[1] == 'fetch-local-compiler':
            print('LEAN_CACHE_FETCH ' + json.dumps(dict(status='miss', selection=sys.argv[2:])))
            sys.exit(1)
        json.load(sys.stdin)
        payload = json.dumps({'version': VERSION}, separators=(',', ':')).encode()
        asset = dict(state='uploaded', size=len(payload), digest='sha256:' + hashlib.sha256(payload).hexdigest())
        print(json.dumps({
            'checkout': {'environment': [], 'input': {'source': 'Test.lean', 'compiler_input': 'key'},
                         'source': SOURCE},
            'release': {'index.json': dict(asset, id=1), 'compiler-plan-v2.json': dict(asset, id=2)},
            'compiler': {'asset': dict(asset, id=3), 'bytes': len(payload), 'sha256': asset['digest'][7:],
                         'plan': {}},
        }[sys.argv[1]]))
    elif command == 'trureturing-report-admission':
        request = json.loads(sys.stdin.readline())
        if os.environ.get('REPORT_AVAILABLE'):
            assert request['release_lookup']['http_status'] == 200
            print(json.dumps({'tag': VERSION + '-report'}), flush=True)
            json.loads(sys.stdin.readline())
            print(json.dumps({'index_asset': 4}), flush=True)
            assert json.loads(sys.stdin.readline()) is None
            print(json.dumps({'archive_asset': 5, 'unpack': {}}), flush=True)
            sys.stdin.read()
            return
        assert request['release_lookup']['http_status'] == 404
        print(json.dumps(dict(error='companion report release is missing', unsupported=True)))
        sys.exit(2)
    else:
        raise AssertionError(command)


def exercise_route(fetch):
    # This file doubles as the mock executables inside the measured fetch budget.
    import fcntl
    import shutil
    import subprocess
    import tempfile

    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp).resolve()
        component = root / 'bin'
        component.mkdir()
        installed = component / fetch.name
        shutil.copy2(fetch, installed)
        subprocess.run([installed, '--package-scripts', component], check=True, timeout=5)
        mock = component / 'git'
        mock.write_text('#!/usr/bin/env python3\n' + Path(__file__).read_text())
        mock.chmod(0o755)
        for name in ('gh', 'trureturing-compiler-publication', 'trureturing-report-admission'):
            (component / name).symlink_to(mock.name)
        script = root / 'tools/scripts/worktree/lean-cache-publish.sh'
        script.parent.mkdir(parents=True)
        script.write_text('[[ "$1" == fetch ]] || exit 1\nprintf "%s\\n" compatibility\n')
        arguments = [installed, '--repository', root, '--mode', 'production', '--indexed', '--target', 'D5.Test',
                     '--tag', VERSION]

        def run(args, **settings):
            env = {k: v for k, v in os.environ.items() if k not in (
                'GITHUB_ACTIONS', 'STRATALINT_ACTIONS_CACHE_SEEDED', 'LEAN_COMPILER_CACHE',
                'STRATALINT_CACHE_REPO', TIMEOUT, 'REQUEST_DELAYS', 'CANCEL_FETCH', 'REPORT_AVAILABLE',
                'PYTHONINTMAXSTRDIGITS',
            )}
            env.update(PATH=str(component) + os.pathsep + env['PATH'], HOME=str(root), **settings)
            return subprocess.run(args, cwd=root, env=env, text=True, capture_output=True, timeout=10)

        def receipt(result, code=0):
            assert result.returncode == code, result
            return json.loads(result.stdout.removeprefix('LEAN_CACHE_FETCH '))

        def assert_compatibility(result):
            assert result.returncode == 0 and result.stdout.strip() == 'compatibility', result

        assert receipt(run(arguments, GITHUB_ACTIONS='true'))['reason'] == 'CI does not consume Release seeds'
        assert receipt(run(arguments, STRATALINT_ACTIONS_CACHE_SEEDED='1'))['status'] == 'skipped'
        assert_compatibility(run(arguments, LEAN_COMPILER_CACHE='bundle', GITHUB_ACTIONS='true'))
        assert_compatibility(run(arguments + ['--target', 'D5.Another']))
        for source in COMPATIBILITY_SOURCES:
            assert_compatibility(run(arguments[:-1] + ['lean-modules-' + source]))

        requests = root / 'requests'
        guard_area = root / '.cache/stratalint-lean-cache-guards'
        for invalid in ('', '0', '21601', '+1', '１'):
            outcome = receipt(run(arguments, **{TIMEOUT: invalid}), 1)
            assert outcome == dict(status='miss', reason=f'{TIMEOUT} must be 1..21600')
            assert not requests.exists()

        for digits, settings in [(4301, {}), (641, {'PYTHONINTMAXSTRDIGITS': '640'})]:
            outcome = receipt(run(arguments, **{TIMEOUT: '21600'.zfill(digits)}, **settings), 1)
            assert outcome == dict(status='miss', reason=f'{TIMEOUT} must be 1..21600'), outcome
            assert not requests.exists() and not guard_area.exists()
        for digits, settings in [(4300, {}), (4301, {'PYTHONINTMAXSTRDIGITS': '0'}),
                                 (640, {'PYTHONINTMAXSTRDIGITS': '640'}),
                                 (4301, {'PYTHONINTMAXSTRDIGITS': '4500'})]:
            result = run(arguments, **{TIMEOUT: '21600'.zfill(digits)}, **settings)
            if result.returncode or result.stdout.strip() != 'compatibility':
                observed_requests = requests.read_text().splitlines() if requests.exists() else []
                raise AssertionError((digits, settings, observed_requests, result))
            assert 'releases/tags/' + VERSION in requests.read_text().splitlines()
            requests.unlink()

        def assert_cleanup():
            lake = root / '.lake'
            assert not list(lake.glob('build/.lean-module-restore.*'))
            guard = hashlib.sha256(os.fsencode(lake)).hexdigest() + '.lock'
            with (guard_area / guard).open('a+b') as lock:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)

        def timeout(delays, last_request, *, seconds='00001', **settings):
            requests.write_text('')
            # Allow the preceding mock processes to start under load. Scale both
            # sides so the two individually short waits still exceed one budget.
            scale = 3
            delayed = {route: delay * scale for route, delay in delays.items()}
            budget = str(int(seconds) * scale).zfill(len(seconds))
            result = run(arguments, REQUEST_DELAYS=json.dumps(delayed), **{TIMEOUT: budget}, **settings)
            outcome = receipt(result, 1)
            assert outcome == dict(status='miss', reason='Release operation deadline exhausted'), outcome
            observed = requests.read_text().splitlines()
            assert observed and observed[-1] == last_request, (observed, last_request)
            assert_cleanup()

        # The legacy snapshot transport pauses its budget, while this module
        # route charges the physical compiler shard stream as well as metadata.
        for delayed in ('releases/tags/' + VERSION, 'releases/assets/1', 'releases/assets/3',
                        'releases/tags/' + VERSION + '-report'):
            timeout({delayed: 1.5}, delayed)
            try:
                os.kill(int((root / 'child-pid').read_text()), 0)
            except ProcessLookupError:
                pass
            else:
                raise AssertionError('timed-out child survived the restore')

        companion = 'releases/tags/' + VERSION + '-report'
        timeout({'releases/tags/' + VERSION: 0.75, companion: 1.5}, companion, seconds='2')
        for delayed in ('releases/assets/4', 'releases/assets/5'):
            timeout({delayed: 2.5}, delayed, seconds='2', REPORT_AVAILABLE='1')
        result = run(arguments, REQUEST_DELAYS='{"releases/assets/3": 1.5}', CANCEL_FETCH='1', **{TIMEOUT: '21600'})
        assert receipt(result, 143) == dict(status='interrupted', reason='SIGTERM', exit_code=143)
        assert_cleanup()
        assert_compatibility(run(arguments, **{TIMEOUT: '21600'}))
        assert_cleanup()

        profile = root / 'Meta/checkpoint-workspace'
        profile.mkdir(parents=True)
        (profile / 'mise.toml').touch()
        pin = root / 'Meta/tools-release.json'
        pin.touch()
        assert_compatibility(run(arguments + ['--target', 'D5.Another']))
        pin.unlink()
        script.unlink()
        default = [installed, '--repository', root, '--mode', 'production', '--indexed', '--tag', '']
        assert receipt(run(default), 1)['selection'] == ['', 'keep']
        assert receipt(run(default, GITHUB_ACTIONS='true'))['status'] == 'skipped'
        assert receipt(run(arguments + ['--target', 'D5.Another', '--refresh-stale']), 1)['selection'] == [
            VERSION, 'refresh', 'D5.Test', 'D5.Another']
        assert receipt(run(arguments), 1)['selection'] == [VERSION, 'keep', 'D5.Test']


if __name__ == '__main__':
    mock_command()
