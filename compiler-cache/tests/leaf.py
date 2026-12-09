"""Exercise the consuming checkout's compiler key for an ordinary root-package module."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

IMPLICIT_IMPORTS = '[{"module":"Init","importAll":false,"isExported":true,"isMeta":false},{"module":"Init","importAll":false,"isExported":true,"isMeta":true}]'


def exercise_leaf(admission):
    def hashed(value):
        return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()

    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary).resolve()
        (root / 'D5').mkdir()
        source = root / 'D5/Example.lean'
        (root / 'lakefile.toml').write_text('name="trureturing"\n[[lean_lib]]\nname="Project"\nroots=["D5"]\n')
        (root / 'lake-manifest.json').write_text('{"version":"1.1.0","packages":[]}')
        env = ['lean', ['rev/linux-arm64'], '']
        command = [admission, 'leaf-input', root, 'D5.Example']
        settings = dict(name='trureturing', lean_lib=[dict(name='Project')], lean_exe=[])
        package_pin = hashed([{'version': '1.1.0'}, [], []])
        process_env = dict(os.environ, PATH=f"{root}{os.pathsep}{os.environ['PATH']}")
        lean = root / 'lean'
        lean.write_text(f'#!{sys.executable}\n' + """\
from pathlib import Path
import sys

assert sys.argv[1:] == ['--deps-json', '/dev/stdin']
assert sys.stdin.buffer.read() == Path('D5/Example.lean').read_bytes()
payload = Path('header.json').read_text()
if payload == 'tool failed':
    sys.exit(1)
print(payload)
""")
        lean.chmod(0o755)

        implicit = json.loads(IMPLICIT_IMPORTS)
        init = implicit[0]

        def header(imports, *, is_module=False):
            return dict(imports=[dict(errors=[], result=dict(imports=imports, isModule=is_module))])

        def run(body, reading):
            source.write_bytes(body)
            (root / 'header.json').write_text(reading if isinstance(reading, str) else json.dumps(reading))
            return subprocess.run(command, input=json.dumps(env), text=True, capture_output=True, env=process_env)

        for body in (b'def sample := 1\n', b'def sample := 2\n',
                     b'-- import Missing\r\n/- import Missing /- nested -/ -/\r\n',
                     b'def sample := "import Missing"\n'):
            expected = hashed([env, 'trureturing', package_pin, 'D5/Example.lean', '.',
                               hashed(settings), hashlib.sha256(body).hexdigest(), []])
            result = run(body, header(implicit))
            assert result.returncode == 0 and json.loads(result.stdout) == {
                'source': 'D5/Example.lean', 'compiler_input': expected,
            }, result

        for body, reading in (
            (b'/- /- nested -/ -/import Other\n', header([*implicit, dict(init, module='Other')])),
            (b'import Init\n', header([*implicit, init])),
            (b'prelude\nimport Init\n', header([init])),
            (b'prelude\nimport Init\nimport Other\n', header([init, dict(init, module='Other')])),
            (b'prelude\n', header([])),
            (b'module\n', header([dict(row, isExported=False) for row in implicit], is_module=True)),
            (b'/- unclosed', dict(imports=[dict(errors=['unterminated comment'])])),
            (b'import\n', dict(imports=[dict(errors=['unexpected end of input'])])),
            (b'def sample := 1\n', dict(imports=[dict(header(implicit)['imports'][0], errors=['parser error'])])),
        ):
            result = run(body, reading)
            assert result.returncode == 2 and not result.stdout, (body, result)

        for unavailable in (dict(imports=[]), 'invalid JSON', 'tool failed'):
            result = run(b'def sample := 1\n', unavailable)
            assert result.returncode == 1 and not result.stdout, result

        (root / 'lakefile.lean').touch()
        assert run(b'def sample := 1\n', header(implicit)).returncode == 2
