"""Read the protected compiler check's local and GitHub inputs."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, sys.argv[1])
import lean_cache_release as host
from lean_generation_objects import GitHubHTTP

MAX_INDEX = 128 * 1024 * 1024


def distinct(pairs):
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("duplicate field in generation index")
    return fields


def read(path):
    with Path(path).open("rb") as stream:
        data = stream.read(MAX_INDEX + 1)
    if len(data) > MAX_INDEX:
        raise ValueError("generation index exceeds size limit")
    return json.loads(data, object_pairs_hook=distinct)


class Observer:
    def __init__(self, root):
        self.root = root
        self.deadline = host.operation_deadline()
        self.http = GitHubHTTP(self.deadline)

    def catalog(self, tag):
        path = 'releases/tags/' + tag
        for attempt in range(4):
            try:
                return self.http.api(path)
            except host.GitHubCommandError as error:
                try:
                    missing = str(json.loads(error.output)['status']) == '404'
                except (KeyError, TypeError, ValueError):
                    missing = bool(re.search(r'\bHTTP 404\b', error.stderr or ''))
                if missing:
                    return None
                transient = re.match(r'HTTP (500|502|503|504):', error.stderr or '')
                delay = 2 ** attempt
                if not transient or attempt == 3 or host.remaining(self.deadline) <= delay:
                    raise
                print(f'Retrying GET {path} in {delay}s after HTTP {transient[1]}.',
                      file=sys.stderr, flush=True)
                time.sleep(delay)

    def index(self, tag, asset, digest):
        with tempfile.TemporaryDirectory() as stage:
            path = Path(stage) / 'index.json'
            key = 'lean-module-index-' + tag.removeprefix('lean-modules-')
            found = False
            if os.environ.get('LEAN_MODULE_ACTIONS_CACHE') == '1':
                command = ['node', self.root / '.github/actions/lean-cache-shards/run.mjs',
                           'module-get', key, digest, path]
                try:
                    result = subprocess.run(command, cwd=self.root, stdout=sys.stderr,
                                            timeout=host.remaining(self.deadline), check=False)
                except (OSError, subprocess.TimeoutExpired) as error:
                    print(f'Actions cache get unavailable for {key}: {error}', file=sys.stderr)
                else:
                    if result.returncode not in (0, 4):
                        print(f'Actions cache get unavailable for {key} (exit {result.returncode})',
                              file=sys.stderr)
                    found = (result.returncode == 0 and path.is_file()
                             and path.stat().st_size == asset['size']
                             and host.archive_sha(path, self.deadline) == digest)
            if not found:
                with path.open('wb') as output:
                    for block in self.http.asset(asset, tag):
                        output.write(block)
                if path.stat().st_size != asset['size'] or host.archive_sha(path, self.deadline) != digest:
                    raise ValueError('Release asset readback differs from metadata')
            return read(path)

    def observe(self, request):
        if request[0] == 'plan':
            return read(request[1])
        if request[0] == 'catalog':
            return self.catalog(request[1])
        if request[0] == 'index':
            return self.index(*request[1:])
        raise ValueError('unknown staged compiler observation')


observer = Observer(Path(sys.argv[2]))
for line in sys.stdin.buffer:
    try:
        value = observer.observe(json.loads(line))
        print(json.dumps({'observation': value}, separators=(',', ':')), flush=True)
    except Exception as error:
        print(json.dumps({'error': getattr(error, 'stderr', None) or str(error)}), flush=True)
