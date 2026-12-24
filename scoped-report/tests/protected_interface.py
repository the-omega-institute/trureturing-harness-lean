"""Historical Reg scope used by both benchmark bases and its released interface membership."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

BINARY = Path(sys.argv.pop(1)).resolve()
CRATE = Path(__file__).resolve().parents[1]
FIXTURE = CRATE / 'tests/fixtures/protected-reg'
INTERFACE = Path('tools/lean-inspector-interface')
PROFILE = CRATE/'interfaces/inspector-164.toml'
REISSUED = CRATE/'interfaces/inspector-839-from-164.toml'
REV = '6d62d51d68b590b4d7aece5cfe095c9bd086d0fc'
CHECKOUT = Path('.lake/packages/leanInspectorInterface')
FILES = {'reg_lakefile':'Reg/lakefile.toml', 'reg_manifest':'Reg/lake-manifest.json',
         'root_manifest':'lake-manifest.json'}
SNAPSHOT = {key:(FIXTURE/path).read_text() for key,path in FILES.items()}
SNAPSHOT['inspector_profile'] = PROFILE.read_text()
EXPECTED = {str(p.relative_to(CRATE.parent)):p.read_bytes()
            for p in (CRATE.parent/INTERFACE).rglob('*.lean')}

def call(*args, data=None, cwd=None):
    # No external tools are needed to read a protected interface.
    return subprocess.run([BINARY,*args],input=json.dumps(data).encode() if data is not None else None,
                          capture_output=True,env=dict(os.environ,PATH=''),cwd=cwd,timeout=30)

def rows(result):
    if result.returncode:
        raise AssertionError(result.stderr.decode())
    return {row['path']:bytes(row['bytes']) for row in json.loads(result.stdout)}

def git_snapshot():
    repo = 'https://github.com/the-omega-institute/trureturing-harness-lean'
    manifest = json.loads(SNAPSHOT['reg_manifest'])
    package = next(p for p in manifest['packages'] if p['name'] == 'leanInspectorInterface')
    package.pop('dir')
    package.update(type='git', url=repo, rev=REV, inputRev=REV,
                   subDir='reg-interface', configFile='lakefile.lean')
    declaration = SNAPSHOT['reg_lakefile'].replace('path = "../tools/lean-inspector-interface"',
        f'git = "{repo}"\nrev = "{REV}"\nsubDir = "reg-interface"')
    return SNAPSHOT | dict(reg_manifest=json.dumps(manifest), reg_lakefile=declaration)

def write_snapshot(root, snapshot):
    paths = FILES | {'inspector_profile': 'Meta/inspector-manifests/mise.toml'}
    for key, name in paths.items():
        dest = root/name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(snapshot[key])

class ProtectedInterface(unittest.TestCase):
    def test_historical_sources_and_read_only_git_snapshot(self):
        with tempfile.TemporaryDirectory() as temp:
            self.assertEqual(rows(call('--protected-ledger-sources',data=SNAPSHOT,cwd=temp)), EXPECTED)
            self.assertEqual(list(Path(temp).iterdir()), [])
            bound = git_snapshot()
            self.assertEqual(rows(call('--protected-ledger-sources',data=bound,cwd=temp)),EXPECTED)
            unknown='a'*40
            for key in ('reg_manifest', 'reg_lakefile'):
                bound[key] = bound[key].replace(REV, unknown)
            self.assertNotEqual(call('--protected-ledger-sources',data=bound,cwd=temp).returncode,0)

    def test_both_profiles_bind_the_same_sources(self):
        for profile in (PROFILE, REISSUED):
            text = profile.read_text()
            for kind, snapshot in [('path', SNAPSHOT), ('git', git_snapshot())]:
                with self.subTest(profile=profile, kind=kind), tempfile.TemporaryDirectory() as temp:
                    root = Path(temp)
                    # Unrelated tool tables and comments are outside the Inspector binding.
                    selection = text + '\n# Other tool\n[tools.other]\nversion = "1"\n'
                    inputs = snapshot | {'inspector_profile': selection}
                    write_snapshot(root, inputs)
                    disk = call('--ledger-sources', root)
                    self.assertEqual(rows(disk), EXPECTED)
                    self.assertEqual(call('--protected-ledger-sources', data=inputs).stdout, disk.stdout)
                    self.assertFalse((root/'.lake').exists())
                    if kind == 'path':
                        self.assertEqual(json.loads(call(root).stdout)['revision'], text.splitlines()[0][9:])

    def test_reject_unpaired_inspector_inputs(self):
        for profile, other in [(REISSUED, PROFILE), (PROFILE, REISSUED)]:
            text = profile.read_text()
            header, body = text.split('\n', 1)
            cases = {
                'mixed': other.read_text().splitlines()[0] + '\n' + body,
                'unknown': '# Source ' + 'f'*40 + '\n' + body,
                'missing': body,
                'variables': text.replace('sha256:d7fd', 'sha256:0000'),
                'no variables': text.split('[vars]')[0],
                'url': text.replace('github.com/', 'invalid.example/', 1),
                'version': text.replace('version = "', 'version = "other-'),
                'no selector': header + '\n' + text[text.index('[vars]'):],
            }
            for line in text.splitlines():
                if line.startswith('checksum = '):
                    cases[line] = text.replace(line, line.replace('sha256:', 'sha256:0'))
            for name, altered in cases.items():
                with self.subTest(profile=profile, case=name), tempfile.TemporaryDirectory() as temp:
                    self.assertNotEqual(text, altered)
                    bad = {'inspector_profile': altered}
                    write_snapshot(Path(temp), git_snapshot() | bad)
                    for result in (call('--protected-ledger-sources', data=SNAPSHOT | bad),
                                   call('--ledger-sources', temp)):
                        self.assertNotEqual(result.returncode, 0)
                        self.assertEqual(result.stdout, b'')
                    self.assertFalse((Path(temp)/'.lake').exists())

    def test_protected_ledger_rejects_mixed_lock_entries(self):
        for profile in (PROFILE, REISSUED):
            for snapshot, extra in [(git_snapshot(), {'dir': '../overlay'}), (SNAPSHOT, {'rev': REV})]:
                with self.subTest(profile=profile, extra=extra):
                    manifest = json.loads(snapshot['reg_manifest'])
                    package = next(p for p in manifest['packages'] if p['name'] == 'leanInspectorInterface')
                    package.update(extra)
                    data = snapshot | dict(inspector_profile=profile.read_text(),
                                           reg_manifest=json.dumps(manifest))
                    result = call('--protected-ledger-sources', data=data)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertEqual(result.stdout, b'')
                    self.assertIn(b'mixed Reg interface source declarations', result.stderr)

    def test_clean_git_ledger_needs_neither_lake_nor_a_checkout(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            write_snapshot(root, git_snapshot())
            self.assertEqual(rows(call('--ledger-sources', root)), EXPECTED)
            self.assertFalse((root/'.lake').exists())
            self.assertNotEqual(call(root).returncode, 0)
            (root/CHECKOUT.parent).mkdir(parents=True)
            self.assertEqual(rows(call('--ledger-sources', root)), EXPECTED)
            self.assertFalse((root/CHECKOUT).exists())

    def test_clean_git_ledger_rejects_unbound_inputs(self):
        for name in ('revision', 'source', 'digest', 'lock', 'mixed', 'absent', 'linked'):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                snapshot = git_snapshot()
                if name == 'revision':
                    for key in ('reg_lakefile', 'reg_manifest'):
                        snapshot[key] = snapshot[key].replace(REV, 'a'*40)
                if name == 'source':
                    snapshot['reg_manifest'] = snapshot['reg_manifest'].replace('trureturing-harness-lean', 'other')
                if name == 'digest':
                    snapshot['inspector_profile'] = snapshot['inspector_profile'].replace('sha256:', 'sha256:0')
                if name == 'lock':
                    snapshot['reg_manifest'] = snapshot['reg_manifest'].replace(REV, 'b'*40)
                if name == 'mixed':
                    manifest = json.loads(snapshot['reg_manifest'])
                    next(p for p in manifest['packages'] if p['name'] == 'leanInspectorInterface')['dir'] = '../overlay'
                    snapshot['reg_manifest'] = json.dumps(manifest)
                write_snapshot(root, snapshot)
                pin = root/'Meta/inspector-manifests/mise.toml'
                if name in ('absent', 'linked'):
                    pin.unlink()
                if name == 'linked':
                    pin.symlink_to(PROFILE)
                result = call('--ledger-sources', root)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, b'')

    def test_checkout_and_overlay_never_fall_back_to_released_bytes(self):
        for path in (CHECKOUT, CHECKOUT.parent, Path('.lake'), INTERFACE):
            for state in ('file', 'dangling', 'redirect', 'incomplete'):
                if state == 'incomplete' and path not in (CHECKOUT, INTERFACE):
                    continue
                with self.subTest(path=path, state=state), tempfile.TemporaryDirectory() as temp:
                    root = Path(temp)
                    write_snapshot(root, git_snapshot())
                    target = root/path
                    target.parent.mkdir(parents=True, exist_ok=True)
                    if state == 'file':
                        target.write_text('invalid')
                    elif state == 'incomplete':
                        target.mkdir()
                    else:
                        if state == 'redirect':
                            (root/'redirect').mkdir()
                        target.symlink_to(root/'redirect', target_is_directory=True)
                    result = call('--ledger-sources', root)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertEqual(result.stdout, b'')

    def test_selected_registration_and_lock(self):
        cases={
            'asset':('inspector_profile','sha256:','sha256:bad'),
            'issuer':('inspector_profile','# Source 54','# Source 89'),
            'declaration':('reg_lakefile','../tools/lean-inspector-interface','../other'),
            'inherited':('root_manifest','7c27e57f','9c27e57f'),
            'agreement':('reg_manifest','../tools/lean-inspector-interface','../other'),
        }
        for name,(key,previous,new) in cases.items():
            with self.subTest(name=name):
                value=SNAPSHOT[key].replace(previous,new)
                self.assertNotEqual(value,SNAPSHOT[key])
                self.assertNotEqual(call('--protected-ledger-sources',data=SNAPSHOT|{key:value}).returncode,0)

    def test_installed_and_retired_inventory(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            write_snapshot(root, SNAPSHOT)
            self.assertEqual(rows(call('--ledger-sources',root)), EXPECTED)
            self.assertFalse((root/'.lake').exists())
            for state in ('retired','installed'):
                if state=='installed':
                    import shutil
                    shutil.copytree(CRATE.parent/INTERFACE,root/INTERFACE)
                output=call(root);self.assertEqual(output.returncode,0,output.stderr)
                binding=json.loads(output.stdout);source=root/binding['source_dir']
                self.assertEqual(binding['build'],'lean-inspector/interface')
                self.assertEqual(state=='installed',Path(binding['source_dir'])==INTERFACE)
                for path in binding['sources']:
                    rel=(root/path).relative_to(source)
                    self.assertEqual((root/path).read_bytes(),EXPECTED[str(INTERFACE/rel)])
                self.assertEqual((root/binding['config_dir']/'lakefile.toml').read_bytes(),
                                 (CRATE.parent/INTERFACE/'lakefile.toml').read_bytes())
            altered=root/next(iter(EXPECTED));altered.write_bytes(b'changed')
            self.assertNotEqual(call(root).returncode,0)
            self.assertEqual(rows(call('--protected-ledger-sources',data=SNAPSHOT,cwd=root)),EXPECTED)

if __name__=='__main__':
    unittest.main()
