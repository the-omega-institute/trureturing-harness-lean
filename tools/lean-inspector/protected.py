"""Pass protected rows from the native reader to the scoped report and material publishers."""
import hashlib
import io
import os
import re
from pathlib import Path
import subprocess
import zipfile

import materials
import native
import publication as public

ASSEMBLER = Path(native.__file__).with_name('bin') / 'trureturing-scoped-report'
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
SCHEMA = 'stratalint-scoped-lean-report-facts-v1'


def plan(entry):
    manifest = os.environ.get('STRATALINT_REPORT_FACT_SELECTION')
    if not manifest:
        return None
    data = subprocess.check_output([ASSEMBLER, 'protected-facts', manifest,
        entry.temporary / 'selected-modules.json', entry.logs / 'utility-scope.stdout.log',
        entry.root / '.lake/build'])
    return public.read_json(data)


def trusted_rows():
    manifest = os.environ.get('STRATALINT_REPORT_FACT_SELECTION')
    if not manifest:
        return {}
    data = public.read_json(Path(manifest).read_bytes())
    rows = data.get('rows', {}) if data['schema'] == 'lean-report-fact-selection-v1' else {}
    if not isinstance(rows, dict) or any(not MODULE.fullmatch(name)
            or not isinstance(key, str) or not public.HEX.fullmatch(key) for name, key in rows.items()):
        raise ValueError('invalid protected module report digests')
    return rows


def archives(entry, names, phase):
    if not names:
        return
    request = entry.temporary / (phase + '.json')
    request.write_bytes(materials.canonical_json(dict(reports=sorted(names), inputs=sorted(names), prebuilt=True)))
    entry.phase(phase, entry.guarded('script', 'run', 'leanInspector/shardModuleReports', str(request)))


def read_module(path, name):
    with zipfile.ZipFile(path) as bundle:
        report = public.read_json(bundle.read(public.RAW))
        origin = public.read_json(bundle.read(public.RAW + '.provenance.json'))
    if report['schema'] != materials.REPORT_SCHEMA or len(report['modules']) != 1:
        raise ValueError('invalid module report')
    row, = report['modules']
    if row['module'] != name:
        raise ValueError('module report differs from requested facts: ' + name)
    public.require_module_keys(row)
    public.check_origin(origin, row)
    return {'row': row, 'origin': origin}


def module_archive(build, name, digest):
    for directory in ('modules', 'report-candidates'):
        path = build / directory / (name + '.zip')
        if path.is_file():
            with zipfile.ZipFile(path) as bundle, bundle.open(public.RAW) as stream:
                if hashlib.file_digest(stream, 'sha256').hexdigest() == digest:
                    return path


def named_materials(modules, names):
    declarations = {name: {row['name']: row['type_sha256'] for row in item['row']['declarations']}
                    for name, item in modules.items()}
    required = {name: set(declarations[name].values()) for name in names if name in declarations}
    def templates(value):
        if isinstance(value, list):
            for child in value:
                templates(child)
        elif isinstance(value, dict):
            binding = value.get('source_binding', {})
            if 'definition_entry' in binding:
                owner = binding['definition_entry'].get('owner')
                for source in value.get('extraction_inputs', []):
                    name = source.get('name')
                    if source.get('owner') == owner and name in declarations.get(owner, {}):
                        required.setdefault(owner, set()).add(declarations[owner][name])
            for child in value.values():
                if isinstance(child, (list, dict)):
                    templates(child)
    for item in modules.values():
        templates(item['row'].get('information_templates', []))
    return required


def publish_materials(entry, modules, required, report):
    build = native.state(entry.root)
    paths = {name: module_archive(build, name, modules[name]['origin']['report_sha256']) for name in required}
    absent = {name for name, path in paths.items() if path is None}
    archives(entry, absent, 'named-archives')
    written = set()
    with zipfile.ZipFile(public.member(report, '.materials.zip'), 'w') as output:
        for name, addresses in sorted(required.items()):
            wanted = {'sha256/' + address.removeprefix('sha256:') for address in addresses} - written
            if not wanted:
                continue
            path = paths[name] or build / 'modules' / (name + '.zip')
            with zipfile.ZipFile(path) as outer:
                if hashlib.sha256(outer.read(public.RAW)).hexdigest() != modules[name]['origin']['report_sha256']:
                    raise ValueError('named material owner differs from published report: ' + name)
                packed = outer.read(public.RAW + '.materials.zip')
            with zipfile.ZipFile(io.BytesIO(packed)) as source:
                for member in sorted(wanted):
                    info = source.getinfo(member)
                    native.append_compressed(output, info, native.compressed_member(source, info))
                    written.add(member)


def assemble(entry, selected, coordinates, sidecars):
    modules = selected['modules']
    missing = {row['module'] for row in coordinates['scope']['modules']} - modules.keys()
    archives(entry, missing, 'report')
    build = native.state(entry.root)
    for name in missing:
        modules[name] = read_module(build / 'modules' / (name + '.zip'), name)
    report = entry.temporary / public.RAW
    request = entry.temporary / 'protected-identities.json'
    request.write_bytes(materials.canonical_json(native.scoped_identities(coordinates)))
    rows = entry.temporary / 'protected-rows.jsonl'
    with rows.open('wb') as stream:
        for name, item in sorted(modules.items()):
            stream.write(materials.canonical_json(item['row']))
    with rows.open('rb') as stream:
        subprocess.run([ASSEMBLER, 'assemble-protected', request, report], stdin=stream, check=True)
    required = named_materials(modules, set(selected['roots']) | missing)
    publish_materials(entry, modules, required, report)
    origins = {name: item['origin'] for name, item in modules.items()}
    sidecars(report, coordinates, origins, protected_facts=True)
    return report
