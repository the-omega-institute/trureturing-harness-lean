"""Exercise the packaged command against deterministic Git, sysctl and command fixtures."""
import fcntl
import json
import os
from pathlib import Path
import selectors
import signal
import subprocess
import sys
import tempfile

binary = Path(sys.argv[1]).resolve()
python = sys.executable
waiting = b"lean-exclusive: waiting for a free Lean command slot\n"


def line(stream):
    with selectors.DefaultSelector() as select:
        select.register(stream, selectors.EVENT_READ)
        assert select.select(timeout=10), "missing waiter/holder notification"
        return stream.readline()


def executable(path, source):
    path.write_text(source)
    path.chmod(0o755)
    return str(path)


with tempfile.TemporaryDirectory(prefix="direct slots ") as tmp:
    root = Path(tmp)
    common = root / "common git dir"
    common.mkdir()
    programs = root / "bin"
    programs.mkdir()
    git = programs / "git"
    executable(git, """#!/bin/sh
case "$*" in
    'rev-parse --is-inside-work-tree') echo "${INSIDE:-true}";;
    'rev-parse --path-format=absolute --git-common-dir') echo "$COMMON";;
    *) exit 64;;
esac
""")
    counter = programs / "sysctl"
    executable(counter, """#!/bin/sh
case "$2" in
    kern.free_vnodes) echo "$FREE";;
    kern.maxvnodes) echo "$MAXIMUM";;
    *) exit 2;;
esac
""")
    env = {**os.environ, "COMMON": str(common), "PATH": str(programs),
           "LEAN_EXCLUSIVE_SYSCTL": str(counter), "LEAN_EXCLUSIVE_SLOTS": "1",
           "FREE": "40000", "MAXIMUM": "50000", "LEAN_EXCLUSIVE_MIN_FREE_VNODES": "40000"}
    slot = common / "stratalint-lean-direct-0.lock"

    def execute(args, **overrides):
        return subprocess.run([binary, *args], env={**env, **overrides}, capture_output=True,
                              input=b"raw\x00stdin", timeout=10)

    assert execute([]).returncode == 2
    assert execute([python], PATH=str(root / "absent")).returncode == 69
    assert execute([python], INSIDE="false").returncode == 3
    assert execute(["missing-direct-command"]).returncode == 127
    arguments = ["", "*", "two words", "a\nb", "--flag", "参数"]
    read = execute([python, "-c", "import json,sys;print(json.dumps(sys.argv[1:]));"
                    "sys.stderr.buffer.write(sys.stdin.buffer.read());sys.exit(37)", *arguments])
    assert read.returncode == 37 and json.loads(read.stdout) == arguments and read.stderr == b"raw\x00stdin"
    initial_inode = slot.stat().st_ino
    for key, values in {"LEAN_EXCLUSIVE_SLOTS": ["", "0", "-1", "+2"],
                        "LEAN_EXCLUSIVE_MIN_FREE_VNODES": ["", "-1", " 0"]}.items():
        for value in values:
            assert execute([python], **{key:value}).returncode == 2, (key, value)
    assert execute([python, "-c", "pass"], LEAN_EXCLUSIVE_SLOTS="01", FREE="0", MAXIMUM="").returncode == 0
    with subprocess.Popen([binary, python, "-c", "raise SystemExit(9)"],
                          env={**env, "FREE": "39999"}, stderr=subprocess.PIPE) as blocked:
        assert line(blocked.stderr) == b"lean-exclusive: waiting for free vnodes (free=39999 floor=40000)\n"
        blocked.send_signal(signal.SIGINT)
        assert blocked.wait(5) == 130
    with slot.open("a") as old:
        fcntl.flock(old, fcntl.LOCK_EX)
        with subprocess.Popen([binary, python, "-c", "print('entered')"], env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as waiter:
            assert line(waiter.stderr) == waiting
            fcntl.flock(old, fcntl.LOCK_UN)
            assert waiter.communicate(timeout=10) == (b"entered\n", b"") and waiter.returncode == 0
    # This background process intentionally inherits descriptors in order to
    # reproduce the lifetime of a persistent SDK build server.
    launch = """import os,signal,subprocess,sys
worker=subprocess.Popen([sys.executable,'-c','import signal; signal.pause()'],
    stdin=subprocess.DEVNULL,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,close_fds=False)
print(worker.pid, flush=True)
sys.stdin.buffer.read(1)
"""
    pid = None
    try:
        with subprocess.Popen([binary, python, "-c", launch], env=env, stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as direct:
            pid = int(line(direct.stdout))
            with slot.open("a") as legacy:
                try:
                    fcntl.flock(legacy, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    pass
                else:
                    raise AssertionError("direct process failed to hold the shared flock")
                assert direct.communicate(input=b"q", timeout=10) == (b"", b"")
                assert direct.returncode == 0
                os.kill(pid, 0)
                fcntl.flock(legacy, fcntl.LOCK_EX | fcntl.LOCK_NB)
                fcntl.flock(legacy, fcntl.LOCK_UN)
    finally:
        if pid:
            os.kill(pid, signal.SIGTERM)
    assert slot.stat().st_ino == initial_inode
    assert not (common / "stratalint-lean-build.lock").exists()
print("DIRECT_SLOT_CONTRACT_PASS")
