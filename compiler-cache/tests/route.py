"""Compare route outcomes through the installed fetch executable."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

COMPATIBILITY_SOURCES = ["zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz", "0000000000000000000000000000000000000000"]

def exercise_route(fetch):
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        subprocess.run(['git', 'init', '-q', root], check=True)
        subprocess.run(['git', '-C', root, '-c', 'user.name=test', '-c', 'user.email=test@invalid',
                        'commit', '--allow-empty', '-qm', 'source'], check=True)
        head = subprocess.check_output(['git', '-C', root, 'rev-parse', 'HEAD'], text=True).strip()
        script = root / 'tools/scripts/worktree/lean-cache-publish.sh'
        script.parent.mkdir(parents=True)
        script.write_text('[[ "$1" == fetch ]] || exit 1\nprintf "%s\\n" compatibility\n')
        arguments = [fetch, '--repository', root, '--mode', 'production', '--indexed', '--target', 'D5.Test',
                     '--tag', 'lean-modules-' + head]
        def run(args, **settings):
            env = {k:v for k,v in os.environ.items() if k not in ('GITHUB_ACTIONS','STRATALINT_ACTIONS_CACHE_SEEDED','LEAN_COMPILER_CACHE','STRATALINT_CACHE_REPO')}
            return subprocess.run(args, cwd=root, env=dict(env, **settings), text=True,capture_output=True,check=True).stdout.strip()
        assert json.loads(run(arguments, GITHUB_ACTIONS='true').removeprefix('LEAN_CACHE_FETCH '))['reason'] == 'CI does not consume Release seeds'
        assert json.loads(run(arguments, STRATALINT_ACTIONS_CACHE_SEEDED='1').removeprefix('LEAN_CACHE_FETCH '))['status'] == 'skipped'
        assert run(arguments, LEAN_COMPILER_CACHE='bundle', GITHUB_ACTIONS='true') == 'compatibility'
        assert run(arguments + ['--target', 'D5.Another']) == 'compatibility'
        for source in COMPATIBILITY_SOURCES:
            assert run(arguments[:-1] + ['lean-modules-' + source]) == 'compatibility'
