"""Exercise admitted compiler publication installs through the released Chrono archive commands."""
from copy import deepcopy
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile


def exercise_install(chrono, admission, stage, planner, request, index, plan):
    module = request['module']
    base = module.replace('.', '/')
    trace = 'lib/lean/' + base + '.trace'
    outputs = dict(o=['1234567890abcdef.olean'], i='1234567890abcdef.ilean', c='1234567890abcdef.c')
    files = {trace: json.dumps(dict(outputs=outputs)).encode()}
    for path in ('lib/lean/' + base + '.olean', 'lib/lean/' + base + '.ilean', 'ir/' + base + '.c'):
        files[path] = b'Lean product'
        files[path + '.hash'] = b'1234567890abcdef'
    manifest = {module: dict(build='.', paths=list(files)), 'D5.Other': dict(build='.', paths=[])}
    archive = stage / 'shard.tar.gz'

    def run(members=manifest, payload=files, *, corrupt=False, conflict=False, changed_key=False):
        index_copy = deepcopy(index)
        desc = index_copy['shards']['part']
        with tarfile.open(archive, 'w:gz') as tar:
            for path, data in [('shard-members.json', json.dumps(members).encode()), *payload.items()]:
                header = tarfile.TarInfo(path)
                header.size = len(data)
                tar.addfile(header, BytesIO(data))
        desc.update(bytes=archive.stat().st_size, sha256=sha256(archive.read_bytes()).hexdigest())
        if changed_key:
            index_copy['targets'][module]['key'] = '34' * 32
        with tempfile.TemporaryDirectory(dir=stage) as private:
            parent = Path(private)
            destination = parent / 'build'
            destination.mkdir()
            if conflict:
                local = destination / trace
                local.parent.mkdir(parents=True)
                local.write_bytes(b'local build')
            records = [parent / name for name in ['request', 'index', 'plan', 'observation']]
            for path, record in zip(records, (request, index_copy, plan)):
                path.write_text(json.dumps(record))
            records[-1].write_bytes(subprocess.check_output(planner))
            if corrupt:
                with archive.open('r+b') as writer:
                    writer.write(b'!')
            command = [admission, 'install', *records, archive, parent / 'stage', destination, chrono]
            result = subprocess.run(command, capture_output=True)
            restored = {p.relative_to(destination).as_posix(): p.read_bytes() for p in destination.rglob('*') if p.is_file()}
            if not result.returncode:
                shutil.rmtree(parent / 'stage')
                subprocess.run(command, check=True, capture_output=True)
            return result.returncode, restored

    assert run() == (0, files)
    for options in [dict(corrupt=True), dict(changed_key=True), dict(members={module: manifest[module]}),
                    dict(members={**manifest, 'D5.Other': dict(build='.', paths=[trace])}),
                    dict(payload={**files, 'ir/' + base + '.c.hash': b'0000000000000000'})]:
        assert run(**options) == (2, {}), options
    assert run(conflict=True) == (2, {trace: b'local build'})
