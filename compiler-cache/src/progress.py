"""Save finished Lake compiler outputs changed since the immutable project seed was restored."""
from contextlib import nullcontext
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

BINARY = Path(sys.argv[1]).resolve()
ROOT = Path(sys.argv[3]).resolve()
sys.path.insert(0, str(BINARY.parent.parent / 'lib/checkpoint/tools/scripts/worktree'))
from lean_actions_shards import archive_sha, extract_payload, install_continuation, transport_payload, write_payload
from lean_cache_release import cache_guard
from lean_release_index import valid_artifact_description

BUILD = ROOT / '.lake/build'
PACKAGES = ('', 'reg', 'lean-inspector/interface', 'lean-inspector/producer', 'lean-inspector/reg')
FIELDS = {'o': ('olean', 'olean.server', 'olean.private'), 'i': ('ilean',),
          'c': ('c',), 'b': ('bc',), 'r': ('ir',), 'rs': ('ir.sig',)}


def trace_files():
    for package in PACKAGES:
        base = BUILD / package
        for tree in ('bin', 'lib/lean', 'ir'):
            directory = base / tree
            for path in directory.rglob('*.trace'):
                if path.is_file() and not path.is_symlink():
                    yield base, tree, path


def version(path):
    info = path.stat()
    return [info.st_ino, info.st_size, info.st_mtime_ns]


def output_group(base, tree, trace):
    metadata = json.loads(trace.read_bytes())
    outputs = metadata.get('outputs') if isinstance(metadata, dict) else None
    files = [trace]
    if tree == 'lib/lean' and isinstance(outputs, dict):
        if not valid_artifact_description(outputs) or outputs.keys() - (FIELDS.keys() | {'m'}):
            return []
        stem = trace.relative_to(base / tree).with_suffix('')
        for key, extensions in FIELDS.items():
            if key not in outputs:
                continue
            values = outputs[key] if key == 'o' else [outputs[key]]
            if not isinstance(values, list) or not values:
                return []
            for descriptor in values:
                if not isinstance(descriptor, str):
                    return []
                digest, _, extension = descriptor.partition('.')
                if extension not in extensions:
                    return []
                directory = 'ir' if key in ('c', 'b') else tree
                files.extend(verified_output(base / directory / (str(stem) + '.' + extension), digest))
    elif tree in ('bin', 'ir') and isinstance(outputs, str):
        files.extend(verified_output(trace.with_suffix(''), outputs.partition('.')[0]))
    else:
        return []
    return files


def verified_output(path, digest):
    sidecar = Path(str(path) + '.hash')
    if (not re.fullmatch('[0-9a-f]{16}', digest) or not path.is_file() or path.is_symlink()
            or sidecar.is_symlink() or sidecar.read_text().strip() != digest):
        raise ValueError('incomplete Lake output')
    return [path, sidecar]


def identity():
    coordinates = ('GITHUB_REPOSITORY', 'GITHUB_REF', 'GITHUB_SHA', 'GITHUB_RUN_ID', 'RUNNER_OS', 'RUNNER_ARCH')
    return {key: os.environ[key] for key in coordinates}


def seeds():
    return {key: os.environ[key] for key in ('PROJECT_SEED', 'DEPENDENCY_SEED')}


def observe(command, data):
    return subprocess.check_output([BINARY, '--compiler-progress-observation', command],
                                   input=json.dumps(data), text=True).strip()


def observations(before):
    for base, tree, path in trace_files():
        try:
            current = version(path)
            previous = before.get(str(path.relative_to(BUILD)))
            if previous == current:
                continue
            group = output_group(base, tree, path)
            if group:
                products = {str(p.relative_to(BUILD)): p.stat().st_mtime_ns for p in group}
                yield json.dumps({'previous': previous, 'current': current, 'products': products}) + '\n'
        except (ValueError, FileNotFoundError):
            continue


def select(before, probe):
    command = [BINARY, '--compiler-progress-observation', 'changed' if probe else 'save']
    rows = observations(before)
    if probe:
        for row in rows:
            result = subprocess.run(command, input=row, text=True)
            if result.returncode == 0:
                return
            if result.returncode != 1:
                result.check_returncode()
        raise SystemExit(1)
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as child:
        with child.stdin:
            child.stdin.writelines(rows)
        result = child.stdout.read()
        if child.wait() != 0:
            raise ValueError('compiler progress selection failed')
        return json.loads(result)


def run(operation, directory):
    baseline = directory.parent / 'report-preparation-baseline.json'
    if operation == 'mark':
        with cache_guard(ROOT, shared=True):
            baseline.write_text(json.dumps({str(p.relative_to(BUILD)): version(p) for _, _, p in trace_files()}))
        return
    record = directory / 'manifest.json'
    if operation in ('save', 'changed'):
        before = json.loads(baseline.read_bytes())
        with (nullcontext() if operation == 'changed' else cache_guard(ROOT, shared=True)):
            plan = select(before, operation == 'changed')
            if operation == 'changed':
                return
            files = plan['paths']
            if not files:
                print('LEAN_REPORT_PROGRESS groups=0 bytes=0', flush=True)
                return
            # Read all metadata before publishing the manifest and payload pair.
            header = {'identity': identity(), 'seeds': seeds()}
            digest = write_payload(ROOT, BUILD, files)
            directory.mkdir(parents=True, exist_ok=True)
            archive = directory / 'outputs.tar.gz'
            shutil.move(ROOT / transport_payload(digest), archive)
            groups = plan['groups']
            record.write_text(json.dumps(header | {'sha256': digest, 'groups': groups, 'files': len(files)}))
            print(f'LEAN_REPORT_PROGRESS groups={groups} files={len(files)} bytes={archive.stat().st_size}')
        return
    header = json.loads(record.read_bytes())
    if observe('restore', header) == 'skip':
        print('LEAN_REPORT_PROGRESS restored=0 reason=native-seed-changed')
        return
    archive = directory / 'outputs.tar.gz'
    digest = archive_sha(archive, None)
    if digest != header['sha256']:
        raise ValueError('report preparation checkpoint digest mismatch')
    allowed = [str(Path('.lake/build') / package / tree) for package in PACKAGES for tree in ('bin', 'ir', 'lib/lean')]
    with cache_guard(ROOT), tempfile.TemporaryDirectory(dir=ROOT / '.lake') as temp:
        stage = Path(temp)
        paths = set()
        extract_payload(archive, stage / 'new', allowed, paths)
        observe('install', {'record': header, 'actual': len(paths), 'sha256': digest})
        install_continuation(BUILD, stage / 'new', paths, stage / 'old')
    print(f'LEAN_REPORT_PROGRESS restored={len(paths)} bytes={archive.stat().st_size}')


run(sys.argv[2], Path(sys.argv[4]).resolve())
