"""Observe the public cache request without consulting a tools installation or Release transport."""
import contextlib
from datetime import datetime, timezone
import fcntl
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time
import uuid


def diagnostic(event, error):
    if os.getenv("TRURETURING_MAINTENANCE_LOG_DIAGNOSTICS") == "1":
        try:
            print(f"MAINTENANCE_LOG_WARNING event={event} error_type={type(error).__name__}",
                  file=sys.stderr, flush=True)
        except OSError:
            pass


class Journal:
    def __init__(self):
        self.started = time.monotonic()
        root = Path.cwd()
        inherited = os.getenv("TRURETURING_MAINTENANCE_RUN_ID")
        parent = inherited or os.getenv("TRURETURING_MAINTENANCE_PARENT_RUN_ID")
        owner = os.getenv("TRURETURING_MAINTENANCE_OWNER_PID")
        parent_pid = os.getenv("TRURETURING_MAINTENANCE_PARENT_PID")
        try:
            owner = int(owner) if owner else None
            parent_pid = int(parent_pid) if parent_pid else None
        except ValueError:
            owner = parent_pid = None
        self.context = dict(schema=1, script="lean-cache-publish", repository=str(root),
                            pid=owner or os.getpid(), parent_pid=parent_pid if parent_pid is not None
                            else (os.getppid() if owner is None else None),
                            run_id=uuid.uuid4().hex, parent_run_id=parent)
        self.path = None
        try:
            configured = os.getenv("TRURETURING_MAINTENANCE_LOG_DIR")
            if configured:
                directory = Path(configured).expanduser().absolute()
            else:
                common = subprocess.run(["git", "-C", str(root), "rev-parse", "--path-format=absolute",
                                         "--git-common-dir"], capture_output=True, check=True, text=True)
                directory = Path(common.stdout.strip()) / "maintenance-logs"
                if not directory.is_absolute():
                    raise OSError("git common directory is unavailable")
            directory.mkdir(mode=0o700, parents=True, exist_ok=True)
            self.path = directory / "lean-cache-publish.jsonl"
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            diagnostic("initialize", error)

    def emit(self, event, **fields):
        if self.path is None:
            return
        try:
            row = dict(fields, **self.context, event=event,
                       time=datetime.now(timezone.utc).isoformat(timespec="milliseconds"))
            with self.path.open("a", encoding="utf-8") as stream:
                os.chmod(self.path, 0o600)
                fcntl.flock(stream, fcntl.LOCK_EX)
                stream.write(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n")
        except (OSError, TypeError, ValueError) as error:
            diagnostic(event, error)


@contextlib.contextmanager
def install_guard(root):
    config = Path(os.getenv("TRURETURING_REG_CONFIG_DIR") or root / ".config/mise/conf.d")
    if not ((root / "Meta/tools-release.json").is_file() or (config / "reg-workspace.toml").is_file()):
        yield
        return
    build = root / "build"
    cache = build / "tools-releases"
    for directory in (build, cache):
        if directory.is_symlink():
            raise ValueError(f"unexpected symbolic link at {directory}")
        directory.mkdir(exist_ok=True)
    with open(cache / "install.lock", "a", opener=lambda path, flags: os.open(path, flags | os.O_NOFOLLOW)) as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise OSError("tools installation guard is busy") from error
        yield


def string_bytes(value):
    # Transfer arbitrary decoded strings, including isolated JSON surrogates, as bytes.
    return list(value.encode("utf-8", "surrogatepass")) if isinstance(value, str) else []


def observe_packages(root):
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = manifest.get("packages") if isinstance(manifest, dict) else None
    if not isinstance(packages, list) or any(not isinstance(p, dict) for p in packages):
        return None
    return [dict(name=string_bytes(p.get("name")), revision=string_bytes(p.get("rev"))) for p in packages]


def policy(binary, root, reference, source):
    with subprocess.Popen([binary, "--public-preflight-policy", reference, source], text=True,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
        try:
            command = child.stdout.readline().rstrip("\n")
            if command == "read-manifest":
                print(json.dumps(observe_packages(root)), file=child.stdin, flush=True)
                command = child.stdout.readline().rstrip("\n")
            child.stdin.close()
            if child.wait() or not command:
                raise OSError(child.stderr.read().strip() or "public cache preflight closed")
            raise ValueError(command)
        finally:
            if not child.stdin.closed:
                child.stdin.close()


class ReleaseInterrupted(KeyboardInterrupt):
    def __init__(self, signum):
        self.code = 128 + signum
        super().__init__(signal.Signals(signum).name)


def interrupt(signum, frame):
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
    raise ReleaseInterrupted(signum)


def main(binary, directory, reference, source):
    journal = Journal()
    journal.emit("run_started", action="lean-cache-publish", operation=None)
    fields = dict(mode="production", action="publish", operation="publish")
    journal.emit("operation_started", **fields)
    for signum in (signal.SIGINT, signal.SIGTERM):
        signal.signal(signum, interrupt)
    try:
        root = Path(directory).resolve()
        with install_guard(root):
            policy(binary, root, reference, source)
    except (OSError, ValueError, ReleaseInterrupted) as error:
        interrupted = isinstance(error, ReleaseInterrupted)
        status = "interrupted" if interrupted else "failed"
        code = error.code if interrupted else 2
        kind = type(error).__name__
        category = "cancellation" if interrupted else "timeout" if isinstance(error, TimeoutError) else kind
        fields.update(status=status, outcome=status, reason_code=kind, error_type=category)
        journal.emit("operation_finished", **fields, transport="publish", phase="preflight")
        receipt = dict(status=status, reason=str(error))
        if interrupted:
            receipt["exit_code"] = code
        print("LEAN_CACHE_PUBLISH", json.dumps(receipt, separators=(",", ":")))
        journal.emit("run_finished", **fields, exit_code=code, stage="preflight",
                     duration_seconds=round(time.monotonic() - journal.started, 3))
        return code


sys.exit(main(*sys.argv[1:]))
