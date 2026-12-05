"""Compare the installed compiler-progress command with the pinned host helper."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def products(build):
    return {str(p.relative_to(build)): (p.stat().st_mode & 0o777, p.read_bytes())
            for p in build.rglob('*') if p.is_file()}


def replay(args, root):
    binary = args.binary.resolve(strict=True)
    helper = root / '.github/actions/lean-report-compile-checkpoint/progress.py'
    helper.parent.mkdir(parents=True)
    source = args.historical.read_bytes()
    assert digest(source) == 'af53c8b1f75079f3720b4c0a9a424d212cebc11880fa09551622d003a2c864c2'
    helper.write_bytes(source)
    tools = (args.historical_tools or binary.parent.parent / 'lib/checkpoint/tools').resolve(strict=True)
    local_tools = root / 'tools'
    local_tools.symlink_to(tools, target_is_directory=True)
    work = root / 'progress'
    work.mkdir()
    build = root / '.lake/build'
    build.mkdir(parents=True)
    env = os.environ | {'GITHUB_REPOSITORY': 'the-omega-institute/trureturing',
        'GITHUB_REF': 'refs/heads/dev', 'GITHUB_SHA': '1' * 40, 'GITHUB_RUN_ID': '17',
        'RUNNER_OS': sys.platform, 'RUNNER_ARCH': os.uname().machine,
        'PROJECT_SEED': 'project', 'DEPENDENCY_SEED': 'dependencies', 'PYTHONDONTWRITEBYTECODE': '1'}
    cases = []

    def run(mode, op, location, expected=0, overlay=None):
        if mode == 'old':
            argv = [sys.executable, '-B', helper, op, location]
        elif args.driver:
            argv = ['node', args.driver.resolve(), op, location]
        else:
            argv = [binary, 'compiler-progress', op, root, location]
        result = subprocess.run(argv, cwd=root, env=env | (overlay or {}),
                                capture_output=True, text=True)
        assert result.returncode == expected, (argv, result.returncode, expected, result.stdout, result.stderr)
        cases.append((mode, op, expected))
        return result.stdout

    first, second = work/'original', work/'installed'
    baseline = work/'report-preparation-baseline.json'
    for mode, path in [('old', first), ('new', second)]:
        run(mode, 'mark', path)
        assert json.loads(baseline.read_bytes()) == {}
        run(mode, 'changed', path, 1)
        assert run(mode, 'save', path) == 'LEAN_REPORT_PROGRESS groups=0 bytes=0\n'
        assert not path.exists()
    if args.layer:
        with tarfile.open(args.layer) as archive:
            files = {m.name: archive.extractfile(m).read() for m in archive}
        manifest = json.loads(files.pop('compile-layer.json'))
        for name, data in sorted(files.items(), key=lambda row: row[0].endswith('.trace')):
            assert manifest['files'][name] == digest(data)
            path = build / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
    else:
        (root/'lean-toolchain').write_text('leanprover/lean4:v4.35.0\n')
        (root/'lakefile.toml').write_text('name = "progress"\n[[lean_lib]]\nname = "Probe"\n')
        (root/'Probe.lean').write_text('theorem probe_output : (2 : Nat) + 1 = 3 := rfl\n')
        subprocess.run(['lake','build','+Probe:olean'], cwd=root, env=env, check=True)
    run('old', 'changed', first)
    run('new', 'changed', second)
    expected_save = run('old', 'save', first)
    local_tools.unlink()
    assert run('new', 'save', second) == expected_save
    assert products(first) == products(second)
    expected = json.loads((first/'manifest.json').read_bytes())
    assert expected['files'] > 0 and expected['groups'] > 0
    old_archive = (first/'outputs.tar.gz').read_bytes()
    assert digest(old_archive) == expected['sha256']
    saved_bytes = products(build)
    members = set()
    with tarfile.open(first/'outputs.tar.gz') as archive:
        members = set(archive.getnames())
    expected_bytes = {name:saved_bytes[name] for name in members}
    for name in members:
        (build/name).unlink()
    before = products(build)
    run('new','restore',first,1,{'GITHUB_RUN_ID':'18'})
    assert 'native-seed-changed' in run('new','restore',first,0,{'PROJECT_SEED':'different'})
    assert products(build) == before
    payload = first/'outputs.tar.gz'
    payload.write_bytes(old_archive[:len(old_archive)//2])
    run('new','restore',first,1)
    assert products(build) == before
    payload.write_bytes(old_archive)
    broken = dict(expected, files=expected['files'] + 1)
    record = first/'manifest.json'
    record.write_text(json.dumps(broken))
    run('new','restore',first,1)
    assert products(build) == before
    record.write_text(json.dumps(expected))
    key = digest(os.fsencode((root/'.lake').resolve()))
    guard = Path.home()/'.cache/stratalint-lean-cache-guards'/(key+'.lock')
    with guard.open('a+b') as handle:
        fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        run('new','restore',first,1)
        assert products(build) == before
    expected_message = run('new','restore',first)
    assert products(build) == before | expected_bytes
    assert run('new','restore',first) == expected_message
    run('new','mark',second)
    marked = json.loads(baseline.read_bytes())
    local_tools.symlink_to(tools, target_is_directory=True)
    run('old','mark',first)
    assert marked == json.loads(baseline.read_bytes())
    local_tools.unlink()
    run('new','changed',second,1)
    return {'cases':cases, 'payload_sha256':expected['sha256'], 'groups':expected['groups'],
            'products':{p:digest(data) for p, (_,data) in sorted(expected_bytes.items())},
            'platform':os.uname().sysname, 'machine':os.uname().machine}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('historical', type=Path)
    parser.add_argument('--historical-tools', type=Path)
    parser.add_argument('--layer', type=Path)
    parser.add_argument('--driver', type=Path)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        result = replay(args, Path(tmp).resolve())
    print(json.dumps(result))
    if args.report:
        args.report.write_text(json.dumps(result, indent=2)+'\n')
