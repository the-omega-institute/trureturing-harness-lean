"""Supply GitHub, Chrono, Inspector and Lake observations to native report admission."""
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys
from zipfile import BadZipFile

from exact import REPOSITORY, Unsupported, api

HERE = Path(__file__).resolve().parent


def chrono(program, args, request):
    return json.loads(subprocess.check_output([program, *args], input=json.dumps(request).encode()))


def download(asset_id, path):
    with path.open('xb') as stream:
        subprocess.run(['gh', 'api', '-H', 'Accept: application/octet-stream',
                        REPOSITORY + 'releases/assets/' + str(asset_id)], stdout=stream, check=True)


def observe(process, value):
    process.stdin.write(json.dumps(value) + '\n')
    process.stdin.flush()
    line = process.stdout.readline()
    if not line:
        raise ValueError(f'report admission exited {process.wait()} without a result')
    result = json.loads(line)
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


def paired_report(root, module, compiler, current, source, work, program):
    version = compiler['version'] + '-report'
    release = api('releases/tags/' + version)
    reference = api('git/ref/tags/' + version)
    admission = Path(__file__).resolve().with_name('trureturing-report-admission')
    with subprocess.Popen([admission], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as native:
        index = observe(native, dict(root=str(root), work=str(work), module=module, compiler=compiler,
                                     current=current, source=str(source), release=release, reference=reference))
        download(index['index_asset'], work / 'report-index.json')
        shard = observe(native, None)
        archive = work / 'report.tar.gz'
        download(shard['archive_asset'], archive)
        stage = work / 'report'
        unpacked = chrono(program, ['unpack-files', '--archive', archive, '--output', stage], shard['unpack'])
        entry = shutil.which('trureturing-lean-report')
        publication = Path(entry).resolve().with_name('publication.py') if entry else None
        selected = observe(native, dict(members=unpacked['members'],
                                        inspector_available=bool(publication and publication.is_file())))
        artifact, trace = (work / selected[name] for name in ('artifact', 'trace'))
        try:
            digest = inspect(publication, artifact, work / 'inspection')
        except (ValueError, OSError, BadZipFile) as error:
            observe(native, dict(inspector='invalid', error=str(error)))
            raise
        lake = subprocess.check_output(['lean', '--run', HERE / 'ModuleArtifactHashes.lean'], cwd=root,
                                       input=json.dumps(dict(files=[str(artifact)], traces=[str(trace)],
                                                             localTraces=[])), text=True).splitlines()
        result = observe(native, dict(inspector='valid', document_sha256=digest, lake_hashes=lake))
        if native.wait():
            raise ValueError(f'report admission exited {native.returncode}')
    return stage, result['paths']
