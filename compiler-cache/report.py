"""Verify an ordinary module report using its paired compiler index, Lake and the installed Inspector."""
import hashlib
import importlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

from exact import Unsupported, download, publication

HERE = Path(__file__).resolve().parent


def key(record):
    return hashlib.sha256(json.dumps(record, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def chrono(program, args, request):
    return json.loads(subprocess.check_output([program, *args], input=json.dumps(request).encode()))


def paired_report(root, module, compiler, current, source, work, program):
    version = compiler['version'] + '-report'
    assets = publication(version, compiler['source'], kind='report')
    index_path = work / 'report-index.json'
    download(assets['index.json'], index_path)
    report = json.loads(index_path.read_bytes())
    if ((report['schema'], report['kind'], report['version'], report['compiler_version']) !=
            (compiler['schema'], 'report', version, compiler['version']) or
            any(report[k] != compiler[k] for k in ('source', 'mathlib'))):
        raise ValueError('unpaired report publication')
    if module not in report['targets']:
        raise Unsupported('module needs the report selection reader')
    target = report['targets'][module]
    format_id = 'stratalint-raw-lean-report-v4'
    if target['report_inputs'] != [module] or target['key'] != key(['report-v1',module,format_id,None,[[module,current]]]):
        raise Unsupported('module has additional report inputs')
    physical = compiler['targets'][module]['shard']
    if target['shard'] != physical or target['compiler_input'] != current:
        raise ValueError('report differs from the admitted compiler target')
    comp_shard = compiler['shards'][physical]
    shard = report['shards'][physical]
    members = sorted(n for n,t in report['targets'].items() if t['shard'] == physical)
    expected = key([[compiler['schema'], 'report'], compiler['mathlib'], [[n,report['targets'][n]['key']] for n in members]])
    if (shard['members'] != members or not set(members) <= set(comp_shard['members']) or shard['fingerprint'] != expected
            or shard['artifact_kind'] != 'report' or shard['key'] != comp_shard['key'] + '-report' or shard['asset'] != shard['key']):
        raise ValueError('report shard differs from compiler membership or fingerprint')
    for n in members:
        item = compiler['targets'][n]
        if item['shard'] != physical or report['targets'][n]['compiler_input'] != item.get('compiler_input',item['key']):
            raise ValueError('report shard member differs from the paired compiler')
    if shard['version'] != version or shard['asset'] not in assets:
        raise Unsupported('report shard uses a separate publication owner')
    archive = work / 'report.tar.gz'
    download(assets[shard['asset']], archive, expected=('sha256:'+shard['sha256'],shard['bytes']),max_size=shard['bytes'])
    stage = work / 'report'
    unpacked = chrono(program,['unpack-files','--archive',archive,'--output',stage],dict(sha256=shard['sha256'],bytes=shard['bytes'],manifest_path='shard-members.json',manifest_max_bytes=128*1024**2))
    manifest = json.loads((stage/'shard-members.json').read_bytes())
    if set(manifest) != set(members) or unpacked['members'] != 1 + 3*len(members):
        raise ValueError('report archive members differ from the index')
    for n,row in manifest.items():
        if not re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*',n):
            raise ValueError('invalid reported module name')
        paths = [f'lean-inspector/modules/{n}.zip'+suffix for suffix in ('','.hash','.trace')]
        if row.get('report') is not True or sorted(row['paths']) != paths or any(not (stage/p).is_file() for p in paths):
            raise ValueError('report archive paths differ from module ownership')
    entry = shutil.which('trureturing-lean-report')
    if not entry or not (Path(entry).resolve().parent / 'publication.py').is_file():
        raise Unsupported('the independent Inspector is required for paired reports')
    sys.path.insert(0, str(Path(entry).resolve().parent))
    try:
        public = importlib.import_module('publication')
    finally:
        sys.path.pop(0)
    policy = json.loads((root / 'lean-report-inputs.json').read_bytes())['report_modules']
    public.selection.path_set(policy, 'report_modules')
    includes = [public.selection.compile_glob(row['pattern'], 'report_modules') for row in policy['include']]
    excludes = public.selection.patterns(policy['exclude'], 'report_modules')
    if not any(pattern.fullmatch(source) for pattern in includes) or any(pattern.fullmatch(source) for pattern in excludes):
        raise Unsupported('module is outside the checkout report selection')
    relative = Path('lean-inspector/modules') / (module + '.zip')
    artifact = stage/relative
    unpack = work / 'inspection'
    unpack.mkdir()
    document = public.unpack(artifact, unpack, ('','.materials.zip','.provenance.json'))
    rows = public.validate_rows(document, public.member(document, '.materials.zip'))
    if len(rows) != 1 or rows[0]['module'] != module or rows[0]['source_path'] != source or rows[0]['source_sha256'] != 'sha256:' + hashlib.sha256((root/source).read_bytes()).hexdigest():
        raise ValueError('report does not identify the current module and source')
    public.validate_origin(document, rows)
    trace = Path(str(artifact) + '.trace')
    expected_output = json.loads(trace.read_bytes())['outputs']
    observed = subprocess.check_output(['lean','--run',HERE/'ModuleArtifactHashes.lean'],cwd=root,input=json.dumps(dict(files=[str(artifact)],traces=[str(trace)],localTraces=[])),text=True).splitlines()
    if len(observed) != 1 or expected_output != observed[0]+'.zip' or Path(str(artifact)+'.hash').read_text() != observed[0]:
        raise ValueError('report differs from its Lake output or sidecar')
    return stage, manifest[module]['paths']
