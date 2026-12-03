"""Read the prepared report workspace through its pinned Lean runtime."""

from contextlib import contextmanager
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys


class _ModuleSources:
    """Point lookups in Lake's declared module set, in package precedence order."""

    def __init__(self, workspace):
        self.workspace = workspace

    def __contains__(self, name):
        return self.workspace.lookup(name)['workspace']

    def scoped(self, requests):
        """Resolve this frontier and compare both headers for each eligible module."""
        ws = self.workspace
        rows = ws._query('scope-modules', requests)
        for (name, required), (location, source, header) in zip(requests, rows, strict=True):
            if ws._locations.setdefault(name, location) != location:
                raise ValueError('module location changed during scope selection: ' + name)
            if not required and not location['workspace']:
                yield name, None
                continue
            if not location['target']:
                raise ValueError('scoped report module is not in the prepared workspace: ' + name)
            if not location['olean']:
                raise ValueError('missing compiled module: ' + name)
            if not source:
                raise ValueError('missing source for module: ' + name)
            yield name, (Path(source), ws._remember_scope(name, header))


class PreparedWorkspace:
    def __init__(self, process):
        self.process = process
        self._locations = {}
        self._headers = {}
        self._compiler_configs = {}
        self._receive()  # Prepared-workspace handshake.
        self.module_sources = _ModuleSources(self)

    def _receive(self):
        line = self.process.stdout.readline()
        if not line:
            raise ValueError(f'prepared workspace reader exited ({self.process.wait()}); '
                             'run make lean-report-prepare with the selected LEAN_TARGETS')
        return json.loads(line)

    def _query(self, *request):
        self.process.stdin.write(json.dumps(request) + '\n')
        self.process.stdin.flush()
        return self._receive()

    def lookup(self, name):
        if name not in self._locations:
            self._locations[name] = self._query('lookup', name)
        return self._locations[name]

    def olean_for(self, name):
        path = self.lookup(name)['olean']
        if not path:
            raise ValueError(f'missing compiled module: {name}')
        return Path(path).resolve(strict=True)

    def source_for(self, name):
        path = self.lookup(name)['source']
        if not path or not Path(path).is_file():
            raise ValueError(f'missing source for module: {name}')
        return Path(path).resolve(strict=True)

    def header_for(self, name):
        """Compiled isModule and ordered (name, isExported, isMeta, importAll)."""
        if name not in self._headers:
            mode, rows = self._query('header', str(self.olean_for(name)))
            self._headers[name] = (mode, [tuple(row) for row in rows])
        return self._headers[name]

    def _remember_scope(self, name, result):
        if result is None:
            raise ValueError(f'stale compiled imports: {name}')
        (modern, rows), config = result
        self._headers[name] = modern, [tuple(row) for row in rows]
        self._compiler_configs[name, modern] = config
        return [row[0] for row in rows]

    def compiler_config_for(self, name, modern):
        if (name, modern) in self._compiler_configs:
            return self._compiler_configs[name, modern]
        return self._query('compiler-config', name, modern)

    def file_hashes(self, binary_paths, text_paths):
        binary, text = self._query('hashes', list(map(str, binary_paths)), list(map(str, text_paths)))
        return binary, text


@contextmanager
def open_workspace(root, reader, *, environment=None):
    """Open a read-only resolver for the already prepared Reg inspector package."""
    root = Path(root).resolve()
    directory = (root / 'tools/lean-inspector-reg').resolve()
    env = dict(os.environ if environment is None else environment)
    lean = env.get('LEAN') or shutil.which('lean', path=env.get('PATH'))
    if not lean:
        raise ValueError('missing pinned Lean runtime')
    sysroot = Path(subprocess.check_output([lean, '--print-prefix'], cwd=root, env=env, text=True).strip())
    libdir = str(sysroot / 'lib/lean')
    loader_path = 'DYLD_LIBRARY_PATH' if sys.platform == 'darwin' else 'LD_LIBRARY_PATH'
    env[loader_path] = os.pathsep.join(filter(None, [libdir, env.get(loader_path)]))
    command = [str(reader), str(directory), str(sysroot)]
    with subprocess.Popen(command, cwd=root, env=env, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True, encoding='utf-8') as process:
        try:
            yield PreparedWorkspace(process)
        finally:
            process.stdin.close()
        if exit_code := process.wait():
            raise ValueError(f'prepared workspace reader exited ({exit_code})')
