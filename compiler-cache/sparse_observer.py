"""Read authenticated Release metadata for the protected verification selectors."""
import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tarfile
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


def named_volume_tags(host, partition, key, deadline, verification):
    prefix = host.prefix(partition, key, verification, indexed="volumes")
    for item in host.release_tags(deadline):
        tag = item["tagName"]
        if item["isDraft"] is False and tag.startswith(prefix) and host.valid_publication_id(tag[len(prefix):]):
            yield partition, tag


def install(root, host, args, tag, partition, key, deadline, request, workflow, events):
    import lean_release_sparse as sparse
    from lean_artifact_inventory import lake_configuration

    verification = args.mode == "verification"
    source = next((part for indexed in (True, False) if (part := host.snapshot_partition(
        root, partition, tag, key, indexed=indexed, verification=verification))), None)
    metadata = host.existing_release(tag, deadline) if source else None
    if metadata is None or metadata["draft"]:
        return host.rolling_result(args)
    with tempfile.TemporaryDirectory(prefix="lean-rolling-base-") as temporary:
        stage = Path(temporary)
        snapshot = host.snapshot_manifest(source, tag, stage, deadline, cache_key=key,
                                          verification=verification, metadata=metadata)
        _, manifest, _ = snapshot
        producer = manifest["producer_commit_sha"]
        digest = host.archive_sha(stage / host.MANIFEST, deadline)
        send("manifest", producer=producer, digest=digest)
        command = receive()
        if command == "reject":
            raise ValueError("rolling base differs from the selected producer or manifest digest")
        if command != "inspect":
            raise ValueError("invalid selected manifest response")
        verified = host.rolling_producer(manifest, args, workflow, events, request)
        schema = manifest["schema"]
        indexed = schema in (host.INDEXED_SCHEMA, "lean-release-seed-v6")
        check_lake = indexed and verified
        send("install_inputs", schema=schema, verified=verified, native=source == partition,
             sparse=os.environ.get("LEAN_CACHE_RELEASE_SPARSE") == "1",
             expected=manifest["lake_inputs_sha256"] if check_lake else "",
             actual=lake_configuration(root) if check_lake else "")
        command = receive()
        if command == "miss":
            return host.rolling_result(args)
        with host.cache_guard(root):
            if command == "sparse":
                installed = sparse.install(host, root, stage, tag, manifest, digest, args.source_commit,
                                           args.source_ref, verification, deadline)
                send("sparse", installed=bool(installed))
                command = receive()
                if installed and command == "finish":
                    return host.rolling_result(args, tag, producer, digest, indexed)
            if command != "full":
                raise ValueError("invalid selected snapshot restore operation")
            restored = host.restore_snapshot(root, source, tag, stage, deadline,
                expected={"producer_commit_sha": producer}, verification_tag=verification,
                cache_key=key, validated_snapshot=snapshot)
            if not restored:
                raise ValueError("rolling base needs an empty private project build")
        return host.rolling_result(args, tag, producer, digest, indexed)


def observe(root, host, operation, mode):
    import lean_release_volume_remote as remote
    from lean_artifact_inventory import lake_configuration

    named = sys.argv[1] == "named"
    if operation == "select-base" and named != (os.environ.get("LEAN_CACHE_RELEASE_SPARSE_ONLY") == "1"):
        raise ValueError("verification selector does not match the requested sparse Release lookup")
    verification = mode == "verification"
    if mode == "production":
        ref = "refs/heads/dev"
        commit = subprocess.check_output(["git", "rev-parse", "--verify", "HEAD"], cwd=root, text=True).strip()
    else:
        ref, commit = os.environ["GITHUB_REF"], os.environ["GITHUB_SHA"]
    args = SimpleNamespace(command=operation, mode=mode, source_ref=ref,
                           source_commit=commit, repository=root)
    with install_guard(root, host):
        deadline = host.operation_deadline()

        def request(path):
            return json.loads(host.gh(deadline, "api", path))

        workflow, events = host.rolling_source(args, deadline, request)
        partition = host.partition_path(root)
        key = host.release_key(root)
        if operation == "install-base":
            return install(root, host, args, sys.argv[2], partition, key, deadline, request, workflow, events)
        if named:
            scope = remote.namespace(partition, key, verification, "ci-publisher", host,
                                     test_id=os.environ.get("LEAN_CACHE_VOLUME_TEST_ID") or None,
                                     source_ref=args.source_ref)
            candidates = named_volume_tags(host, partition, key, deadline, verification)
        else:
            scope = ""
            candidates = host.snapshot_candidates(root, partition, deadline, key, indexed=True,
                                                  fallback=True, rolling_mode=mode)
        send("source", scope=scope, commit=args.source_commit)
        for candidate_partition, tag in candidates:
            metadata = host.existing_release(tag, deadline)
            if metadata is None or metadata["draft"]:
                continue
            with tempfile.TemporaryDirectory(prefix="lean-rolling-base-") as stage_name:
                stage = Path(stage_name)
                _, manifest, _ = host.snapshot_manifest(candidate_partition, tag, stage, deadline, cache_key=key,
                                                        verification=verification, metadata=metadata)
                send("candidate", tag=tag, schema=manifest["schema"], scope=manifest.get("volume_scope", ""),
                     producer=manifest["producer_commit_sha"])
                command = receive()
                if command == "next":
                    continue
                if command != "inspect":
                    raise ValueError("invalid verification selector command")
                digest = host.archive_sha(stage / host.MANIFEST, deadline)
                verified = host.rolling_producer(manifest, args, workflow, events, request)
                indexed = manifest["schema"] in (host.INDEXED_SCHEMA, remote.SCHEMA)
                check_lake = indexed and verified
                send("observed", verified=verified, expected=manifest["lake_inputs_sha256"] if check_lake else "",
                     actual=lake_configuration(root) if check_lake else "", digest=digest)
                command = receive()
                if command == "finish":
                    return host.rolling_result(args, tag, manifest["producer_commit_sha"], digest, indexed)
                if command != "next":
                    raise ValueError("invalid verification selector command")
        send("end")
        if receive() != "miss":
            raise ValueError("verification selector did not complete the empty result")
        return host.rolling_result(args)


def main():
    root = Path.cwd().resolve()
    operation = "install-base" if sys.argv[1] == "install" else "select-base"
    base_count = 3 if operation == "install-base" else 2
    mode, scripts = (sys.argv[base_count:] or
                     ["verification", root / "tools/scripts/worktree"])
    scripts = Path(scripts)
    sys.path.insert(0, str(scripts.resolve()))
    import lean_cache_release as host

    host.CURRENT_OPERATION, host.CURRENT_MODE = operation, mode
    host.LOG = host.MaintenanceLog.from_environment() if host.MaintenanceLog else None
    if host.LOG is not None:
        host.LOG.emit("run_started", action=os.environ.get("TRURETURING_MAINTENANCE_SCRIPT"), operation=None)
        os.environ["TRURETURING_MAINTENANCE_RUN_ID"] = host.LOG.run_id
        host.LOG.emit("operation_started", operation=operation, action=operation, mode=mode)
    with contextlib.redirect_stdout(io.StringIO()) as receipt:
        try:
            code = observe(root, host, operation, mode)
        except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError, tarfile.TarError) as error:
            host.receipt(operation, "failed", _error=error,
                         reason=("verification: " if mode == "verification" else "") + str(error))
            code = 2
    if host.LOG is not None:
        fields = host.LOG_LAST
        host.LOG.finish(code, operation=operation, action=operation, mode=mode,
                        status=fields.get("status"), outcome=fields.get("outcome"), stage=fields.get("phase"),
                        error_type=fields.get("error_type"), reason_code=fields.get("reason_code"))
    send("result", code=code, receipt=receipt.getvalue())


def prepare():
    mode, scripts, executable = sys.argv[2:]
    root = Path.cwd().resolve()
    sys.path.insert(0, str(Path(scripts).resolve()))
    import lean_cache_release as host

    import lean_release_sparse as sparse

    def check_plan(workspace):
        marker = sparse.plan_path(workspace)
        configured = os.environ.get("LEAN_CACHE_SPARSE_PLAN")
        if configured and Path(configured) != marker:
            validate(marker, Path(configured), "", "", "")
        if marker.is_symlink():
            raise ValueError("sparse Release plan must be a regular file")
        if not marker.exists() and not configured:
            return None
        plan = json.loads(marker.read_bytes())
        schema = plan.get("schema")
        target = plan.get("target_commit")
        head = sparse.compiler.checkout(workspace) if schema == sparse.SCHEMA else ""
        validate(marker, "", schema, head, target)
        print("LEAN_CACHE_COMPILER_PLAN " + json.dumps({
            "target": head, "base": plan.get("base_commit"),
            "manifest_sha256": plan.get("base_manifest_sha256"),
        }, sort_keys=True), flush=True)
        return plan

    def validate(marker, configured, schema, head, target):
        result = subprocess.run(
            [executable, "check-sparse-marker", marker, configured,
             schema if isinstance(schema, str) else "",
             head, target if isinstance(target, str) else ""],
            stdout=subprocess.PIPE, text=True, check=False,
        )
        if result.returncode:
            raise ValueError(result.stdout.rstrip("\n") or "sparse Release marker validation failed")

    sparse.read_plan = check_plan

    # Keep the selected source's historical full build launcher for a coherent
    # retry. The marker, Git checks, range reads and rollback use the package.
    host.__file__ = str(root / "tools/scripts/worktree/lean_cache_release.py")
    sys.argv = ["prepare-sparse-base", "publish", "--repository", str(root),
                "--mode", mode, "--prepare-only"]
    if mode == "verification":
        sys.argv.extend(["--source-ref", os.environ["GITHUB_REF"],
                         "--source-commit", os.environ["GITHUB_SHA"]])
    if os.environ.get("LEAN_CACHE_INDEXED") == "1":
        sys.argv.append("--indexed")
    return host.main()


if sys.argv[1] == "prepare":
    raise SystemExit(prepare())
with contextlib.redirect_stdout(sys.stderr):
    main()
