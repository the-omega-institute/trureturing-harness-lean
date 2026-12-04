"""Cross-check the published backend contexts against the historical Python frames."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

binary, source = (Path(v).resolve() for v in sys.argv[1:])
registry = Path(__file__).resolve().parents[1] / 'tools/omega-audit-profile/src/worker-inputs.txt'
members = {path: checksum for checksum, path in
           (row.split('  ', 1) for row in registry.read_text().splitlines())}
assert len(members) == 26

def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()

def expected(q, shared):
    shared = digest(shared)
    reference = digest([shared, q['overlay_files'], q['plan_sources']])
    strict = digest([reference, q['strict_files']])
    return dict(product=shared, reference=reference, strict=strict,
                hosted=digest([strict, q['hosted_files'], q['hosted_sources']]),
                both=digest([reference, q['audit_sources']]))

def invoke(root, q, expected_error=None):
    proc = subprocess.run([binary, 'compiler-context', root], input=json.dumps(q).encode(), capture_output=True)
    if expected_error is not None:
        assert proc.returncode == 1 and expected_error in proc.stderr.decode() and not proc.stdout, proc
        return
    assert proc.returncode == 0, proc.stderr
    return json.loads(proc.stdout)

with tempfile.TemporaryDirectory(prefix='Omega context ') as temp:
    root = Path(temp)
    pin = root / 'Meta/tools-release.json'
    pin.parent.mkdir()
    q = dict(host=[{'path': 'Σ/𐀀', 'options': [False, 3, None]}], product={'a': {}, 'z': []},
             shared_files={'z': digest('z'), 'a': digest('a')}, overlay_files={'o': digest('o')},
             plan_sources={}, strict_files={}, hosted_files={}, hosted_sources={}, audit_sources={})
    pin.write_bytes(b'{"version":"one"}\n')
    def aggregate():
        return [q['host'], q['product'], q['shared_files'] | {
            'Meta/tools-release.json': hashlib.sha256(pin.read_bytes()).hexdigest()}]
    old = invoke(root, q)
    assert old == expected(q, aggregate())
    pin.write_bytes(pin.read_bytes() + b'\n')
    assert invoke(root, q) == expected(q, aggregate()) != old
    pin.unlink()
    invoke(root, q, 'compiler worker input')
    for name, checksum in members.items():
        actual = source / name
        assert hashlib.sha256(actual.read_bytes()).hexdigest() == checksum, name
        target = root / name
        target.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(actual, target)
    alternate = expected(q, [q['host'], q['product'], q['shared_files'], ['omega-compiler-worker-v1', members]])
    assert invoke(root, q) == alternate and all(alternate[k] != old[k] for k in old)
    for field, changed in [('strict_files', {'strict','hosted'}), ('audit_sources', {'both'}),
                           ('plan_sources', {'strict','hosted','reference','both'})]:
        inputs = q | {field: {'edit': digest('edit')}}
        assert {k for k, v in invoke(root, inputs).items() if v != alternate[k]} == changed
    name = 'tools/scripts/worktree/lean_module_shards.py'
    (root / name).write_bytes(b'changed')
    invoke(root, q, 'differs from its registered source: ' + name)
    (root / name).unlink()
    invoke(root, q, 'compiler worker input ' + name)
    pin.write_bytes(b'{"version":"one"}\n')
    assert invoke(root, q) == old
print('Omega compiler contexts matched the historical and independently supplied worker inputs')
