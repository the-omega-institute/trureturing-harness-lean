"""Recompute the pinned report facet's input and output hashes from prepared compiler files."""
from __future__ import annotations

from dataclasses import dataclass
from graphlib import TopologicalSorter
from pathlib import Path
import re

import materials

HEX = re.compile(r'[0-9a-f]{16}')
TRANSITIVE = re.compile(r'(.+) transitive imports \((public|meta|all|legacy)\)')
ARTS = {'public': ':importArts', 'meta': ':importArts (meta)',
        'all': ':importAllArts', 'legacy': ':importAllArts'}
PARTS = ('olean', 'olean.server', 'olean.private', 'ir.sig', 'ir')
NIL = '00000000000006bb'


def trace_hash(parts):
    # Lake.Hash.nil and lean_uint64_mix_hash in the pinned Lean runtime.
    multiplier = 0xc6a4a7935bd1e995
    mask = (1 << 64) - 1
    result = int(NIL, 16)
    for item in parts:
        k = (int(item, 16) * multiplier) & mask
        result = ((result ^ k ^ (k >> 47) ^ multiplier) * multiplier) & mask
    return f'{result:016x}'


def pairs(tree):
    return isinstance(tree, list) and all(isinstance(item, list) and len(item) == 2
                                           and isinstance(item[0], str) for item in tree)


def section(tree, name):
    if pairs(tree):
        values = [value for caption, value in tree if caption == name]
        if len(values) == 1:
            return values[0]
    return None


def read_edges(document, modern):
    imports = section(section(document.get('inputs'), 'deps'), 'imports')
    if imports == NIL:
        return []
    if not pairs(imports) or not imports or len(imports) % 2:
        return None
    edges = []
    for (caption, trans), (label, arts) in zip(imports[::2], imports[1::2], strict=True):
        match = TRANSITIVE.fullmatch(caption)
        if not match:
            return None
        name, mode = match.groups()
        if (modern == (mode == 'legacy') or label != name + ARTS[mode]
                or not is_hash(trans) or not is_hash(arts)):
            return None
        edges.append([name, mode, trans, arts])
    return edges


def empty_trace(value):
    if value == NIL:
        return True
    return pairs(value) and all(empty_trace(child) for _, child in value)


def is_hash(value):
    return isinstance(value, str) and HEX.fullmatch(value) is not None


def trace_record(document, native):
    if (not isinstance(document, dict) or document.get('synthetic') is not False
            or document.get('schemaVersion') != '2025-09-10'):
        return None
    outputs = document.get('outputs')
    if not isinstance(outputs, dict) or type(modern := outputs.get('m')) is not bool:
        return None
    oleans = outputs.get('o')
    if not isinstance(oleans, list) or len(oleans) != (3 if modern else 1):
        return None
    descriptors = [*oleans, outputs.get('rs'), outputs.get('r')] if modern else oleans
    parts = []
    for item, suffix in zip(descriptors, PARTS):
        if not isinstance(item, str) or not re.fullmatch('[0-9a-f]{16}\\.' + re.escape(suffix), item):
            return None
        parts.append(item[:16])
    edges = read_edges(document, modern)
    if edges is None:
        return None
    inputs = document['inputs']
    deps = section(inputs, 'deps')
    # Plugins, dynamic libraries and custom Lake prerequisites have their own
    # products. Their edges are outside the module import graph.
    native |= (not empty_trace(section(inputs, 'libs'))
               or any(not empty_trace(value) for label, value in deps if label != 'imports'))
    return {'parts': parts, 'imports': edges, 'native': native}


TRACE_FIELDS = {'depHash', 'inputs', 'outputs', 'log', 'schemaVersion', 'synthetic'}


def input_hash(tree):
    if not pairs(tree):
        raise ValueError('malformed Lake input trace')
    hashes = []
    for _, child in tree:
        if isinstance(child, list):
            child = input_hash(child)
        if not is_hash(child):
            raise ValueError('invalid Lake input hash')
        hashes.append(child)
    return trace_hash(hashes)


def read_metadata(path, *, compiler=False):
    doc = materials.read_json(path.read_bytes())
    if compiler and isinstance(doc, dict) and doc.keys() - {'log'} == {'depHash', 'outputs', 'schemaVersion'}:
        # Lake's ltar stores output descriptors and retains nonempty build logs.
        # Reconstruct its omitted inputs from the workspace and check depHash.
        doc = dict(doc, synthetic=True, inputs=[], log=doc.get('log', []))
    if (not isinstance(doc, dict) or set(doc) != TRACE_FIELDS or doc['schemaVersion'] != '2025-09-10'
            or not is_hash(doc['depHash']) or not isinstance(doc['log'], list)
            or type(doc['synthetic']) is not bool):
        raise ValueError(f'invalid build metadata: {path}')
    if doc['synthetic']:
        if doc['inputs'] != []:
            raise ValueError(f'invalid synthetic trace: {path}')
    elif not doc['inputs'] or input_hash(doc['inputs']) != doc['depHash']:
        raise ValueError(f'inconsistent dependency hash: {path}')
    return doc


@dataclass
class ModuleInput:
    source: Path
    source_hash: str | None
    compiler_hash: str
    prefix: tuple[str, str]
    parts: dict[Path, str]
    imports: list
    build_edges: list | None


@dataclass
class Exports:
    arts: dict[str, str]
    trans: dict[str, str]


def module_exports(name, inputs, exports):
    """Lake ModuleImportInfo.addImport and computeExportInfo, preserving order and repeats."""
    parts = list(inputs.parts.values())
    ordinary = trace_hash(parts[:1])
    all_parts = trace_hash(parts)
    arts = dict(public=ordinary, meta=trace_hash([parts[0], *parts[3:]]),
                all=all_parts, legacy=all_parts)
    trans = {mode: [] for mode in arts}
    built = []
    modern = len(parts) > 1
    for dep, exported, meta, import_all in inputs.imports:
        dep_exports = exports[dep]

        def pair(mode):
            return dep_exports.trans[mode], dep_exports.arts[mode]

        declared = 'all' if import_all else 'meta' if meta else 'public'
        build_mode = declared if modern else 'legacy'
        built.append([dep, build_mode, *pair(build_mode)])
        trans['legacy'].extend(pair('legacy'))
        trans['all'].extend(pair(declared))
        trans['meta'].extend(pair('meta'))
        if exported:
            trans['public'].extend(pair('meta' if meta else 'public'))
    if inputs.build_edges is not None and inputs.build_edges != built:
        raise ValueError(f'stale compiler import trace: {name}')
    edges = trace_hash(value for _, _, t, a in built for value in (t, a))
    return Exports(arts, {mode: trace_hash(values) for mode, values in trans.items()}), edges


def matching_tree(actual, expected, alternate_file=None):
    """File captions in genuine publisher traces may include the publishing worktree."""
    if not pairs(actual) or len(actual) != len(expected):
        return False
    for (label, value), (wanted, child) in zip(actual, expected, strict=True):
        if label != wanted:
            if '/' not in wanted and not wanted.endswith(('.lean', *PARTS)):
                return False
            path = label.replace('\\', '/')
            if not path.endswith('/' + wanted) and not (alternate_file and alternate_file(path, wanted)):
                return False
        if isinstance(child, list):
            if not matching_tree(value, child, alternate_file):
                return False
        elif value != child:
            return False
    return True


def file_stamp(path):
    st = path.stat()
    return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns


class ReportTraces:
    """Invocation-local observations of the prepared compiler inputs."""

    def __init__(self, root, workspace):
        self.root = Path(root).resolve()
        self.workspace = workspace
        self.inputs = {}
        self.exports = {}
        self.hashes = {}
        self.text_hashes = {}
        self.compiler_stamps = {}
        self.widget_extras = {}

    def _widget_extra(self, widget):
        # ProofWidgets' lean_lib needs widgetJsAll. inputDir folds its four
        # supported extensions in path order; the job then mixes three text
        # files. isDev affects the JS build check but is not the job's output.
        if widget in self.widget_extras:
            return self.widget_extras[widget]
        directory = widget / 'src'
        tree = sorted(directory.rglob('*'))
        sources = [p for p in tree if p.suffix in ('.ts', '.tsx', '.js', '.jsx') and p.is_file()]
        configs = [widget / name for name in ('rollup.config.js', 'tsconfig.json', 'package-lock.json')]
        package = widget / 'package.json'
        self._hash_files([], [*sources, *configs, package])
        lock = read_metadata(widget / 'package-lock.json.trace')
        if lock['depHash'] != trace_hash([self.text_hashes[package][1], NIL]):
            raise ValueError('stale ProofWidgets package lock')
        src_hash = trace_hash(self.text_hashes[p][1] for p in sources)
        js = trace_hash([src_hash, *(self.text_hashes[p][1] for p in configs)])
        for p in [*sources, *configs, package]:
            self.compiler_stamps[p] = self.text_hashes[p][0]
        for path in [directory, *(p for p in tree if p.is_dir())]:
            self.compiler_stamps[path] = file_stamp(path)
        self.widget_extras[widget] = trace_hash([NIL, js])
        return self.widget_extras[widget]

    def _inputs(self, name):
        olean = Path(self.workspace.olean_for(name))
        source = Path(self.workspace.source_for(name))
        trace = olean.with_suffix('.trace')
        self.compiler_stamps[trace] = file_stamp(trace)
        document = read_metadata(trace, compiler=True)
        modern, imports = self.workspace.header_for(name)
        # Core modules come from the pinned toolchain, outside Lake.findModules.
        imports = [imp for imp in imports if imp[0] in self.workspace.module_sources]
        if document['synthetic']:
            outputs = document['outputs']
            if not isinstance(outputs, dict) or outputs.get('m') is not modern:
                raise ValueError(f'invalid cached compiler output: {name}')
            parts = outputs.get('o')
            if not isinstance(parts, list) or len(parts) != (3 if modern else 1):
                raise ValueError(f'incomplete cached compiler output: {name}')
            descriptors = [*parts, outputs.get('rs'), outputs.get('r')] if modern else parts
            if any(not isinstance(item, str) or not re.fullmatch('[0-9a-f]{16}\\.' + re.escape(suffix), item)
                   for item, suffix in zip(descriptors, PARTS)):
                raise ValueError(f'invalid cached compiler artifact descriptor: {name}')
            hashes = [item[:16] for item in descriptors]
            # A synthetic compiler trace omits the input tree. Try the ordinary Lake
            # library/package extraDep and empty native libraries; the computed
            # hash must still equal its published depHash, for this exact source.
            prefix = trace_hash([NIL]), trace_hash([NIL] * 4)
            if name.startswith('ProofWidgets.'):
                widget = source.parents[len(name.split('.')) - 1] / 'widget'
                if (widget / 'js/lake.trace').is_file():
                    prefix = self._widget_extra(widget), prefix[1]
            source_hash, edges = None, None
        else:
            record = trace_record(document, False)
            if record is None or modern != (len(record['parts']) > 1):
                raise ValueError(f'invalid compiler trace for module: {name}')
            if section(document['inputs'], 'Module.name: ' + name) is None:
                raise ValueError(f'wrong module in compiler trace: {name}')
            source_rows = [value for caption, value in document['inputs'] if caption.endswith('.lean')]
            if len(source_rows) != 1 or not is_hash(source_rows[0]):
                raise ValueError(f'missing compiler source hash: {name}')
            deps = section(document['inputs'], 'deps')
            extra = [value for caption, value in deps if caption != 'imports']
            if len(extra) != 1:
                raise ValueError(f'invalid compiler extras: {name}')
            libs = section(document['inputs'], 'libs')
            prefix = tuple(input_hash(node) if isinstance(node, list) else node for node in (extra[0], libs))
            if not all(is_hash(value) for value in prefix):
                raise ValueError(f'invalid compiler prerequisite trace: {name}')
            hashes, edges, source_hash = record['parts'], record['imports'], source_rows[0]
        parts = {olean.with_suffix('.' + suffix): digest for suffix, digest in zip(PARTS, hashes)}
        return ModuleInput(source, source_hash, document['depHash'], prefix, parts, imports, edges)

    def _hash_files(self, binaries, texts):
        pending = []
        for paths, memo in [(binaries, self.hashes), (texts, self.text_hashes)]:
            stamps = {Path(path): file_stamp(path) for path in paths}
            pending.append({p: st for p, st in stamps.items() if memo.get(p, (None,))[0] != st})
        if not any(pending):
            return
        readings = self.workspace.file_hashes(*[list(group) for group in pending])
        for group, memo, hashes in zip(pending, [self.hashes, self.text_hashes], readings, strict=True):
            for (path, stamp), value in zip(group.items(), hashes, strict=True):
                if not is_hash(value) or stamp != file_stamp(path):
                    raise ValueError(f'file changed during report input hashing: {path}')
                memo[path] = stamp, value

    def prepare(self, names, files=()):
        pending = list(names)
        new = {}
        while pending:
            name = pending.pop()
            if name in self.exports or name in new:
                continue
            obj = self._inputs(name)
            new[name] = obj
            pending.extend(imp[0] for imp in obj.imports)
        binaries = [p for obj in new.values() for p in obj.parts]
        self._hash_files([*binaries, *files], [obj.source for obj in new.values()])
        graph = {name: [dep for dep, *_ in obj.imports if dep in new] for name, obj in new.items()}
        for name in TopologicalSorter(graph).static_order():
            obj = new[name]
            source_hash = self.text_hashes[obj.source][1]
            if obj.source_hash is not None and source_hash != obj.source_hash:
                raise ValueError(f'stale compiler source: {name}')
            for path, digest in obj.parts.items():
                if self.hashes[path][1] != digest:
                    raise ValueError(f'compiler artifact differs from trace: {path}')
            exports, import_hash = module_exports(name, obj, self.exports)
            platform, (lean, options, mode, module, package, args) = self.workspace.compiler_config_for(
                name, len(obj.parts) > 1)
            extra, libraries = obj.prefix
            config = [trace_hash([extra, import_hash]), libraries]
            if platform is not None:
                config.append(platform)
            current = trace_hash([*config, lean, source_hash, options, mode, module, package, args])
            if current != obj.compiler_hash:
                raise ValueError(f'compiler input hash differs from prepared configuration: {name}')
            self.exports[name] = exports
            self.inputs[name] = obj
            self.compiler_stamps[obj.source] = self.text_hashes[obj.source][0]
            self.compiler_stamps.update((path, self.hashes[path][0]) for path in obj.parts)

    def verify_current(self):
        """Reject a compile or edit racing this invocation's snapshot before publishing its results."""
        for path, stamp in self.compiler_stamps.items():
            if file_stamp(path) != stamp:
                raise ValueError(f'compiler input changed during report production: {path}')

    def file_hash(self, path):
        path = Path(path)
        self._hash_files([path], [])
        return self.hashes[path][1]
