"""Supply GitHub, Chrono, Inspector and Lake observations to native report admission."""
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from zipfile import BadZipFile

from exact import REPOSITORY, DeadlineExceeded, Unsupported, api, child, download_asset, limit, run

HERE = Path(__file__).resolve().parent


def chrono(program, args, request, *, budget=None, final_install=False):
    with limit(budget):
        data = json.dumps(request).encode()
    result = run([program, *args], input=data, stdout=subprocess.PIPE, check=True,
                 budget=budget, final_install=final_install)
    with limit(None if final_install else budget):
        return json.loads(result.stdout)


def release_lookup(version, *, budget=None):
    result = run(['gh', 'api', '--include', REPOSITORY + 'releases/tags/' + version],
                 capture_output=True, budget=budget)
    response = re.split(rb'\r?\n\r?\n', result.stdout, maxsplit=1)
    status = body = None
    if len(response) == 2:
        line = response[0].split(b'\n', 1)[0].rstrip(b'\r')
        match = re.fullmatch(rb'HTTP/[0-9]+(?:\.[0-9]+)? ([0-9]{3})(?: .*)?', line)
        if match:
            status = int(match[1])
            body = response[1].decode('utf-8')
    return dict(exit_code=result.returncode, http_status=status, body=body,
                diagnostic=result.stderr.decode('utf-8', errors='replace').strip())


def observe(process, value, budget):
    with limit(budget):
        process.stdin.write(json.dumps(value) + '\n')
        process.stdin.flush()
        line = process.stdout.readline()
        if not line:
            raise ValueError(f'report admission exited {process.wait()} without a result')
        result = json.loads(line)
        if 'error' in result and budget is not None:
            # An error is the native reader's final frame. Reap it under the
            # same deadline before owned-child cleanup tries to signal its group.
            process.wait()
    if 'error' in result:
        if result['unsupported']:
            raise Unsupported(result['error'])
        raise ValueError(result['error'])
    return result


def inspect(publication, artifact, unpack):
    sys.path.insert(0, str(publication.parent))
    try:
        spec = importlib.util.spec_from_file_location('report_inspector_publication', publication)
        public = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(public)
    finally:
        sys.path.pop(0)
    unpack.mkdir()
    document = public.unpack(artifact, unpack, ('', '.materials.zip', '.provenance.json'))
    digest = public.digest(document)
    rows = public.validate_rows(document, public.member(document, '.materials.zip'))
    public.validate_origin(document, rows)
    return digest


def paired_report(root, module, compiler, current, source, work, program, *, admission=None, budget=None):
    version = compiler['version'] + '-report'
    admission = admission if admission is not None else HERE / 'trureturing-report-admission'
    lookup = release_lookup(version, budget=budget)
    with child([admission], owned=budget is not None, stdin=subprocess.PIPE,
               stdout=subprocess.PIPE, text=True) as native:
        reference = observe(native, dict(root=str(root), work=str(work), module=module, compiler=compiler,
                                         current=current, source=str(source), release_lookup=lookup), budget)
        index = observe(native, api('git/ref/tags/' + reference['tag'], budget=budget), budget)
        download_asset(index['index_asset'], work / 'report-index.json', budget=budget)
        shard = observe(native, None, budget)
        archive = work / 'report.tar.gz'
        download_asset(shard['archive_asset'], archive, budget=budget)
        stage = work / 'report'
        unpacked = chrono(program, ['unpack-files', '--archive', archive, '--output', stage],
                          shard['unpack'], budget=budget)
        entry = shutil.which('trureturing-lean-report')
        publication = Path(entry).resolve().with_name('publication.py') if entry else None
        selected = observe(native, dict(members=unpacked['members'],
                                        inspector_available=bool(publication and publication.is_file())), budget)
        artifact, trace = (work / selected[name] for name in ('artifact', 'trace'))
        try:
            with limit(budget):
                digest = inspect(publication, artifact, work / 'inspection')
        except DeadlineExceeded:
            raise
        except (ValueError, OSError, BadZipFile) as error:
            observe(native, dict(inspector='invalid', error=str(error)), budget)
            raise
        lake = run(['lean', '--run', HERE / 'ModuleArtifactHashes.lean'], cwd=root, stdout=subprocess.PIPE,
                   input=json.dumps(dict(files=[str(artifact)], traces=[str(trace)], localTraces=[])),
                   text=True, check=True, budget=budget).stdout.splitlines()
        result = observe(native, dict(inspector='valid', document_sha256=digest, lake_hashes=lake), budget)
        with limit(budget):
            if native.wait():
                raise ValueError(f'report admission exited {native.returncode}')
    return stage, result['paths']
