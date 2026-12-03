"""Exercise the consuming checkout's compiler key for an ordinary root-package module."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


def exercise_leaf(admission):
    def hashed(value):
        return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()

    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        (root / 'D5').mkdir()
        source = root / 'D5/Example.lean'; source.write_bytes(b'def sample := 1\n')
        (root / 'lakefile.toml').write_text('name="trureturing"\n[[lean_lib]]\nname="Project"\nroots=["D5"]\n')
        (root / 'lake-manifest.json').write_text('{"version":"1.1.0","packages":[]}')
        env = ['lean', ['rev/linux-arm64'], '']
        command = [admission, 'leaf-input', root, 'D5.Example']
        settings = dict(name='trureturing', lean_lib=[dict(name='Project')], lean_exe=[])
        expected = hashed([env, 'trureturing', hashed([{'version':'1.1.0'},[],[]]), 'D5/Example.lean', '.', hashed(settings), hashlib.sha256(source.read_bytes()).hexdigest(), []])
        def run():
            return subprocess.run(command, input=json.dumps(env), text=True, capture_output=True)
        result = run(); assert result.returncode == 0 and json.loads(result.stdout)['compiler_input'] == expected, result
        source.write_bytes(b'def sample := 2\n')
        assert json.loads(run().stdout)['compiler_input'] != expected
        source.write_bytes(b'import Other\n'); assert run().returncode == 2
        source.write_bytes(b'def sample := 1\n'); (root / 'lakefile.lean').touch(); assert run().returncode == 2
