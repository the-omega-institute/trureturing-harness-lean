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

class ProtectedInterface(unittest.TestCase):
    def test_historical_sources_and_read_only_git_snapshot(self):
        with tempfile.TemporaryDirectory() as temp:
            self.assertEqual(rows(call('--protected-ledger-sources',data=SNAPSHOT,cwd=temp)), EXPECTED)
            self.assertEqual(list(Path(temp).iterdir()), [])
            rev='6d62d51d68b590b4d7aece5cfe095c9bd086d0fc'
            repo='https://github.com/the-omega-institute/trureturing-harness-lean'
            manifest=json.loads(SNAPSHOT['reg_manifest'])
            package=next(p for p in manifest['packages'] if p['name']=='leanInspectorInterface')
            package.pop('dir')
            package.update(type='git',url=repo,rev=rev,inputRev=rev,subDir='reg-interface',configFile='lakefile.lean')
            declaration=SNAPSHOT['reg_lakefile'].replace('path = "../tools/lean-inspector-interface"',
                f'git = "{repo}"\nrev = "{rev}"\nsubDir = "reg-interface"')
            bound=SNAPSHOT|dict(reg_manifest=json.dumps(manifest),reg_lakefile=declaration)
            self.assertEqual(rows(call('--protected-ledger-sources',data=bound,cwd=temp)),EXPECTED)
            unknown='a'*40
            bound.update(reg_manifest=bound['reg_manifest'].replace(rev,unknown),reg_lakefile=declaration.replace(rev,unknown))
            self.assertNotEqual(call('--protected-ledger-sources',data=bound,cwd=temp).returncode,0)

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
            for key,name in FILES.items():
                dest=root/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(SNAPSHOT[key])
            pin=root/'Meta/inspector-manifests/mise.toml';pin.parent.mkdir(parents=True)
            pin.write_text(SNAPSHOT['inspector_profile'])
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
