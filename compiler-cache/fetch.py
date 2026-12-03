"""Fulfill a paired, immutable compiler fetch from the independent component."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys

from exact import OperationBudget, Unsupported, restore


class Interrupted(KeyboardInterrupt):
    def __init__(self, signum):
        self.signum = signum
        super().__init__(signal.Signals(signum).name)


def interrupt(signum, _frame):
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
    raise Interrupted(signum)


def receipt(status, **fields):
    print('LEAN_CACHE_FETCH ' + json.dumps(dict(status=status, **fields), separators=(',', ':')))


def main():
    root_arg, version, module, seconds, digits, launcher, *arguments = sys.argv[1:]
    # Rust admits the numeric value. The legacy int(raw) also counted leading zeros.
    digit_limit = sys.get_int_max_str_digits()
    if digit_limit and int(digits) > digit_limit:
        raise ValueError('STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600')
    budget = OperationBudget(int(seconds))
    root = Path(root_arg).resolve()
    lake = root / '.lake'
    if lake.is_symlink():
        raise ValueError('unsafe local compiler build directory')
    lock_area = Path.home() / '.cache/stratalint-lean-cache-guards'
    lock_area.mkdir(parents=True, exist_ok=True)
    lock_name = hashlib.sha256(os.fsencode(lake.resolve())).hexdigest() + '.lock'
    try:
        with (lock_area / lock_name).open('a+b') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            restore(root, module, version, lake / 'build', 'chrono-cache',
                    Path(__file__).resolve().with_name('trureturing-compiler-cache'), with_report=True, budget=budget)
    except Unsupported as error:
        print(str(error), file=sys.stderr, flush=True)
        os.execv(launcher, [launcher, '--compatibility-reader', *arguments])
    receipt('scoped', mode='partition', producer_commit_sha=version.removeprefix('lean-modules-'), requested=1, restored=1, source=version.removeprefix('lean-modules-'),
            compiler_restored=1, reports_requested=1, reports_restored=1)
    return 0


if __name__ == '__main__':
    signal.signal(signal.SIGINT, interrupt)
    signal.signal(signal.SIGTERM, interrupt)
    try:
        raise SystemExit(main())
    except Interrupted as error:
        code = 128 + error.signum
        receipt('interrupted', reason=str(error), exit_code=code)
        raise SystemExit(code)
    except (OSError, ValueError, KeyError, TypeError, ImportError, subprocess.SubprocessError) as error:
        receipt('miss', reason=str(error))
        raise SystemExit(1)
