"""Fulfill a paired, immutable compiler fetch from the independent component."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from exact import Unsupported, restore


def receipt(status, **fields):
    print('LEAN_CACHE_FETCH ' + json.dumps(dict(status=status, **fields), separators=(',', ':')))


def main():
    root_arg, version, module = sys.argv[1:]
    root = Path(root_arg).resolve()
    lake = root / '.lake'
    if lake.is_symlink():
        raise ValueError('unsafe local compiler build directory')
    lock_area = Path.home() / '.cache/stratalint-lean-cache-guards'
    lock_area.mkdir(parents=True, exist_ok=True)
    lock_name = hashlib.sha256(os.fsencode(lake.resolve())).hexdigest() + '.lock'
    with (lock_area / lock_name).open('a+b') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        restore(root, module, version, lake / 'build', 'chrono-cache',
                Path(__file__).resolve().with_name('trureturing-compiler-cache'), with_report=True)
    receipt('scoped', mode='partition', producer_commit_sha=version.removeprefix('lean-modules-'), requested=1, restored=1, source=version.removeprefix('lean-modules-'),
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
