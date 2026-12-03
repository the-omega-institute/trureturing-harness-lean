"""Fulfill a paired, immutable compiler fetch from the independent component."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from exact import TAG, Unsupported, current_environment, git, restore


def receipt(status, **fields):
    print('LEAN_CACHE_FETCH ' + json.dumps(dict(status=status, **fields), separators=(',', ':')))


def main():
    parser = argparse.ArgumentParser(add_help=False, allow_abbrev=False)
    parser.add_argument('--repository', type=Path, default=Path.cwd())
    parser.add_argument('--tag', default='')
    parser.add_argument('--target', action='append', default=[])
    parser.add_argument('--mode', default='production')
    parser.add_argument('--source-ref', default='')
    parser.add_argument('--source-commit', default='')
    parser.add_argument('--indexed', action='store_true')
    parser.add_argument('--refresh-stale', action='store_true')
    args, unknown = parser.parse_known_args()
    tag = TAG.fullmatch(args.tag)
    if (unknown or args.source_ref or args.source_commit or args.mode != 'production' or not tag
            or len(args.target) != 1 or not args.indexed or os.environ.get('STRATALINT_CACHE_REPO', 'the-omega-institute/trureturing') != 'the-omega-institute/trureturing'):
        raise Unsupported('requires the general release reader')
    root = args.repository.resolve()
    if git(root, 'rev-parse', '--show-toplevel') != str(root):
        raise Unsupported('repository is outside the checkout root')
    current_environment(root)
    if os.environ.get('GITHUB_ACTIONS') == 'true':
        receipt('skipped', reason='CI does not consume Release seeds')
        return 0
    common = git(root, 'rev-parse', '--path-format=absolute', '--git-common-dir')
    if common != git(root, 'rev-parse', '--absolute-git-dir'):
        receipt('refused', reason='linked worktree: release archive disabled')
        return 1
    if os.environ.get('STRATALINT_ACTIONS_CACHE_SEEDED','').lower() in ('1','true'):
        receipt('skipped', reason='Actions supplied an applicable seed')
        return 0
    if git(root,'rev-parse','--verify','HEAD') != tag[1]:
        raise Unsupported('requires the producing checkout')
    lake = root / '.lake'
    if lake.is_symlink():
        raise ValueError('unsafe local compiler build directory')
    lock_area = Path.home() / '.cache/stratalint-lean-cache-guards'
    lock_area.mkdir(parents=True, exist_ok=True)
    lock_name = hashlib.sha256(os.fsencode(lake.resolve())).hexdigest() + '.lock'
    with (lock_area / lock_name).open('a+b') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        restore(root, args.target[0], args.tag, lake / 'build', 'chrono-cache',
                Path(__file__).resolve().with_name('trureturing-compiler-cache'), with_report=True)
    receipt('scoped', mode='partition', producer_commit_sha=tag[1], requested=1, restored=1, source=tag[1],
            compiler_restored=1, reports_requested=1, reports_restored=1)
    return 0


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except Unsupported as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(75)
    except (OSError, ValueError, KeyError, TypeError, ImportError, subprocess.SubprocessError) as error:
        receipt('miss', reason=str(error))
        raise SystemExit(1)
