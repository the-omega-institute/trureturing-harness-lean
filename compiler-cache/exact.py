"""Read an addressed compiler publication for an ordinary module at its producing checkout."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile

REPOSITORY = 'repos/the-omega-institute/trureturing/'
TAG = re.compile(r'lean-modules-([0-9a-f]{40})')
MODULE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*')
MAX_METADATA = 128 * 1024**2


class Unsupported(Exception):
    """The request needs another supported compiler layout or reader."""


def git(root, *args):
    return subprocess.check_output(['git', '-C', root, *args], text=True).strip()


def api(route):
    return json.loads(subprocess.check_output(['gh', 'api', REPOSITORY + route]))


def publication(version, source, *, kind='compiler'):
    release = api('releases/tags/' + version)
    ref = api('git/ref/tags/' + version)['object']
    if release['tag_name'] != version or release['draft'] or release['prerelease'] or (ref['type'], ref['sha']) != ('commit', source):
        raise ValueError('release does not identify the published source')
    assets = {row['name']: row for row in release['assets']}
    if len(assets) != len(release['assets']):
        raise ValueError('duplicate release asset')
    index = assets.get('index.json')
    if not index or index.get('label') != f'verified-{kind}-index':
        raise Unsupported('promotion requires the rolling publication reader')
    return assets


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
        if target.stat().st_size != size or hashlib.file_digest(stream, 'sha256').hexdigest() != digest_field[7:]:
            raise ValueError('release asset length or digest changed')


def current_environment(root):
    if any(os.environ.get(v) for v in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LEAN_OPTS')):
        raise ValueError('overridden compiler environment')
    lock = json.loads((root / 'lake-manifest.json').read_bytes())
    revisions = [p['rev'] for p in lock['packages'] if p['name'] == 'mathlib']
    if len(revisions) != 1 or not re.fullmatch(r'[0-9a-f]{40}', revisions[0]):
        raise ValueError('invalid resolved mathlib revision')
    machine = platform.machine().lower()
    machine = {'aarch64': 'arm64', 'x86_64': 'x64', 'amd64': 'x64'}.get(machine, machine)
    host = platform.system().lower() + '-' + machine
    names = ('darwin-arm64', 'linux-arm64') if host in ('darwin-arm64', 'linux-arm64') else (host,)
    return [(root / 'lean-toolchain').read_text().strip(), [revisions[0] + '/' + name for name in names], os.environ.get('ELAN_TOOLCHAIN', '')]


def restore(root, name, version, destination, chrono, admission, *, with_report=False):
    from restore import admit_staged
    tag = TAG.fullmatch(version)
    if not tag or not MODULE.fullmatch(name) or git(root, 'rev-parse', '--verify', 'HEAD') != tag[1]:
        raise Unsupported('requires the producing checkout and an addressed ordinary module')
    if git(root, 'status', '--porcelain=v1', '--untracked-files=all', '--', '*.lean', 'lean-toolchain', '*lake-manifest.json',
           '*lakefile.toml', 'Meta/tools-release.json', 'lean-report-inputs.json', 'src/D5Checks/*.py', 'src/OmegaChecks/*.py'):
        raise Unsupported('current compiler inputs differ from the checkout')
    env = current_environment(root)
    result = subprocess.run([admission, 'leaf-input', root, name], input=json.dumps(env), text=True, capture_output=True)
    if result.returncode == 2:
        raise Unsupported(result.stderr.strip())
    result.check_returncode()
    inputs = json.loads(result.stdout)
    path, current = inputs['source'], inputs['compiler_input']
    assets = publication(version, tag[1])
    plan_asset = assets.get('compiler-plan-v2.json')
    if not plan_asset:
        raise Unsupported('publication does not supply a compiler DAG')
    with tempfile.TemporaryDirectory(prefix='lean-compiler-publication.') as temp:
        work = Path(temp)
        download(assets['index.json'], work / 'index.json')
        download(plan_asset, work / 'plan.json')
        index = json.loads((work / 'index.json').read_bytes())
        plan = json.loads((work / 'plan.json').read_bytes())
        identity = ('schema','kind','source','version','mathlib')
        if tuple(index[k] for k in identity) != ('lean-module-shards-v1','compiler',tag[1],version,env[1][0].split('/')[0]) or any(plan[k] != index[k] for k in identity):
            raise ValueError('compiler publication identity mismatch')
        dag = plan['compiler_dag']
        graph = plan['targets'].get(name)
        target = index['targets'].get(name)
        if not graph or graph.get('deps') != [] or dag['modules'].get(name) != ['trureturing',path,'.',[],False,[],False]:
            raise Unsupported('module has dependency or backend obligations')
        if not target or graph['key'] != current or target.get('compiler_input',target['key']) != current or dag['environment'] != env:
            raise ValueError('compiler inputs do not match the published plan')
        shard = index['shards'][target['shard']]
        if shard['version'] != version or shard['asset'] not in assets:
            raise Unsupported('shard uses a separate publication owner')
        archive = work / 'shard.tar.gz'
        download(assets[shard['asset']], archive, expected=('sha256:' + shard['sha256'],shard['bytes']), max_size=shard['bytes'])
        if with_report:
            from report import paired_report, chrono as transfer
            report_stage, report_paths = paired_report(root,name,index,current,path,work,chrono)
            compiler_stage = work / 'compiler'
            compiler_stage.mkdir()
            admit_staged(root,name,Path(path),{'key':current},index,plan,archive,chrono,admission,destination=compiler_stage,environment=env)
            group = {'groups':[{'id':name,'paths':report_paths}]}
            if transfer(chrono,['install-groups','--stage',report_stage,'--host-root',compiler_stage],group)['restored'] != [name]:
                raise ValueError('failed to stage paired reports')
            paths = [p.relative_to(compiler_stage).as_posix() for p in compiler_stage.rglob('*') if p.is_file()]
        if git(root, 'rev-parse', '--verify', 'HEAD') != tag[1] or current_environment(root) != env:
            raise ValueError('checkout changed during compiler restore')
        observed = subprocess.check_output([admission, 'leaf-input', root, name], input=json.dumps(env), text=True)
        if json.loads(observed) != inputs:
            raise ValueError('compiler input changed during restore')
        if destination.is_symlink() or destination.parent.is_symlink():
            raise ValueError('unsafe compiler destination')
        destination.mkdir(parents=True, exist_ok=True)
        if with_report:
            group = {'groups':[{'id':name,'paths':paths}]}
            if transfer(chrono,['install-groups','--stage',compiler_stage,'--host-root',destination],group)['restored'] != [name]:
                raise ValueError('local products conflict with the paired publication')
        else:
            admit_staged(root,name,Path(path),{'key':current},index,plan,archive,chrono,admission,destination=destination,environment=env)
    return name
