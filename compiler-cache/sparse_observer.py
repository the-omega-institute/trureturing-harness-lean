"""Read authenticated physical-volume metadata for the Rust verification selector."""
import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace

protocol = sys.stdout


def send(kind, **fields):
    print(json.dumps(dict(kind=kind, **fields), separators=(",", ":")), file=protocol, flush=True)


def receive():
    value = sys.stdin.readline()
    if not value:
        raise ValueError("verification selector stopped before completing the observation")
    return value.rstrip("\n")


@contextlib.contextmanager
def install_guard(root, host):
    guard = getattr(host, "tools_install_guard", None)
    if guard is not None:
        with guard(root):
            yield
        return
    # Older installers already lock this path exclusively when replacing the tools.
    import fcntl
    build = root / "build"
    cache = build / "tools-releases"
    if build.is_symlink() or cache.is_symlink():
        raise ValueError("unexpected symbolic link in the tools installation directory")
    with open(cache / "install.lock", "a", opener=lambda path, flags: os.open(path, flags | os.O_NOFOLLOW)) as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise OSError("tools installation guard is busy") from error
        yield


def observe(root, host):
    import lean_release_volume_remote as remote
    from lean_artifact_inventory import lake_configuration

    if os.environ.get("LEAN_CACHE_RELEASE_SPARSE_ONLY") != "1":
        raise ValueError("physical-volume verification requires a sparse Release lookup")
    args = SimpleNamespace(command="select-base", mode="verification", source_ref=os.environ["GITHUB_REF"],
                           source_commit=os.environ["GITHUB_SHA"], repository=root)
    with install_guard(root, host):
        deadline = host.operation_deadline()

        def request(path):
            return json.loads(host.gh(deadline, "api", path))

        workflow, events = host.rolling_source(args, deadline, request)
        partition = host.partition_path(root)
        key = host.release_key(root)
        scope = remote.namespace(partition, key, True, "ci-publisher", host,
                                 test_id=os.environ.get("LEAN_CACHE_VOLUME_TEST_ID") or None,
                                 source_ref=args.source_ref)
        send("source", scope=scope, commit=args.source_commit)
        prefix = host.prefix(partition, key, True, indexed="volumes")
        for item in host.release_tags(deadline):
            if item["isDraft"] is not False:
                continue
            tag = item["tagName"]
            if not tag.startswith(prefix) or not host.valid_publication_id(tag[len(prefix):]):
                continue
            metadata = host.existing_release(tag, deadline)
            if metadata is None or metadata["draft"]:
                continue
            with tempfile.TemporaryDirectory(prefix="lean-rolling-base-") as stage_name:
                stage = Path(stage_name)
                _, manifest, _ = host.snapshot_manifest(partition, tag, stage, deadline, cache_key=key,
                                                        verification=True, metadata=metadata)
                send("candidate", tag=tag, schema=manifest["schema"], scope=manifest["volume_scope"],
                     producer=manifest["producer_commit_sha"])
                command = receive()
                if command == "next":
                    continue
                if command != "inspect":
                    raise ValueError("invalid verification selector command")
                digest = host.archive_sha(stage / host.MANIFEST, deadline)
                verified = host.rolling_producer(manifest, args, workflow, events, request)
                send("observed", verified=verified, expected=manifest["lake_inputs_sha256"] if verified else "",
                     actual=lake_configuration(root) if verified else "", digest=digest)
                command = receive()
                if command == "finish":
                    return host.rolling_result(args, tag, manifest["producer_commit_sha"], digest, True)
                if command != "next":
                    raise ValueError("invalid verification selector command")
        send("end")
        if receive() != "miss":
            raise ValueError("verification selector did not complete the empty result")
        return host.rolling_result(args)


def main():
    root = Path.cwd().resolve()
    sys.path.insert(0, str(root / "tools/scripts/worktree"))
    import lean_cache_release as host

    host.CURRENT_OPERATION, host.CURRENT_MODE = "select-base", "verification"
    host.LOG = host.MaintenanceLog.from_environment() if host.MaintenanceLog else None
    if host.LOG is not None:
        host.LOG.emit("run_started", action=os.environ.get("TRURETURING_MAINTENANCE_SCRIPT"), operation=None)
        os.environ["TRURETURING_MAINTENANCE_RUN_ID"] = host.LOG.run_id
        host.LOG.emit("operation_started", operation="select-base", action="select-base", mode="verification")
    with contextlib.redirect_stdout(io.StringIO()) as receipt:
        try:
            code = observe(root, host)
        except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
            host.receipt("select-base", "failed", _error=error, reason="verification: " + str(error))
            code = 2
    if host.LOG is not None:
        fields = host.LOG_LAST
        host.LOG.finish(code, operation="select-base", action="select-base", mode="verification",
                        status=fields.get("status"), outcome=fields.get("outcome"), stage=fields.get("phase"),
                        error_type=fields.get("error_type"), reason_code=fields.get("reason_code"))
    send("result", code=code, receipt=receipt.getvalue())


with contextlib.redirect_stdout(sys.stderr):
    main()
