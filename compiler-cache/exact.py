"""Read an addressed compiler publication for an ordinary module at its producing checkout."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess

REPOSITORY = 'repos/the-omega-institute/trureturing/'
MAX_METADATA = 128 * 1024**2


class Unsupported(Exception):
    """The request needs another supported compiler layout or reader."""


def policy(executable, command, record, *paths):
    result = subprocess.run([executable, command, *paths], input=json.dumps(record),
                            text=True, capture_output=True)
    if result.returncode == 2:
        raise Unsupported(result.stderr.strip())
    if result.returncode:
        raise ValueError(result.stderr.strip() or f'compiler publication exited {result.returncode}')
    return json.loads(result.stdout)


def api(route):
    return json.loads(subprocess.check_output(['gh', 'api', REPOSITORY + route]))


def publication(executable, version, source):
    return policy(executable, 'release', {
        'version': version,
        'source': source,
        'kind': 'compiler',
        'release': api('releases/tags/' + version),
        'reference': api('git/ref/tags/' + version),
    })


def download(asset, target, *, expected=None, max_size=MAX_METADATA):
    size = asset['size']
    digest_field = asset['digest']
    if (asset['state'] != 'uploaded' or type(size) is not int or not 0 < size <= max_size
            or not re.fullmatch(r'sha256:[0-9a-f]{64}', digest_field) or type(asset['id']) is not int
            or (expected and (digest_field, size) != expected)):
        raise ValueError('invalid or mismatched release asset metadata')
    with target.open('xb') as stream:
        subprocess.run(['gh', 'api', '-H', 'Accept: application/octet-stream',
                        REPOSITORY + 'releases/assets/' + str(asset['id'])], stdout=stream, check=True)
    with target.open('rb') as stream:
        if os.fstat(stream.fileno()).st_size != size:
            raise ValueError('release asset length or digest changed')
        digest = hashlib.sha256()
        for chunk in iter(lambda: stream.read(1024**2), b''):
            digest.update(chunk)
    if digest.hexdigest() != digest_field[7:]:
        raise ValueError('release asset length or digest changed')


def host_platform():
    return {'system': platform.system(), 'machine': platform.machine()}


def restore(root, name, version, destination, chrono, admission, *, with_report=False):
    from restore import admit_staged, restore_workspace

    admission = Path(admission).resolve()
    publication_tool = admission.with_name('trureturing-compiler-publication')
    checkout = policy(publication_tool, 'checkout', host_platform(), root, version, name, admission)
    env = checkout['environment']
    path = checkout['input']['source']
    current = checkout['input']['compiler_input']
    assets = publication(publication_tool, version, checkout['source'])
    with restore_workspace(destination) as temp:
        work = Path(temp).resolve()
        index_path = work / 'index.json'
        plan_path = work / 'plan.json'
        download(assets['index.json'], index_path)
        download(assets['compiler-plan-v2.json'], plan_path)
        selected = policy(publication_tool, 'compiler', {
            'module': name, 'version': version, 'checkout': checkout, 'assets': assets,
        }, index_path, plan_path)
        index = json.loads(index_path.read_bytes())
        plan = selected['plan']
        archive = work / 'shard.tar.gz'
        download(selected['asset'], archive, expected=('sha256:' + selected['sha256'], selected['bytes']),
                 max_size=selected['bytes'])
        if with_report:
            from report import paired_report, chrono as transfer
            report_stage, report_paths = paired_report(
                root, name, index, current, path, work, chrono,
                admission=admission.with_name('trureturing-report-admission'),
            )
            compiler_stage = work / 'compiler'
            compiler_stage.mkdir()
            admit_staged(root, name, Path(path), {'key': current}, index, plan, archive, chrono, admission,
                         destination=compiler_stage, environment=env)
            group = {'groups': [{'id': name, 'paths': report_paths}]}
            result = transfer(chrono, ['install-groups', '--stage', report_stage, '--host-root', compiler_stage], group)
            if result['restored'] != [name]:
                raise ValueError('failed to stage paired reports')
            paths = [p.relative_to(compiler_stage).as_posix() for p in compiler_stage.rglob('*') if p.is_file()]
        policy(publication_tool, 'recheck', {'original': checkout, 'platform': host_platform()}, root, name, admission)
        if with_report:
            group = {'groups': [{'id': name, 'paths': paths}]}
            result = transfer(chrono, ['install-groups', '--stage', compiler_stage, '--host-root', destination], group)
            if result['restored'] != [name]:
                raise ValueError('local products conflict with the paired publication')
        else:
            admit_staged(root, name, Path(path), {'key': current}, index, plan, archive, chrono, admission,
                         destination=destination, environment=env)
    return name
