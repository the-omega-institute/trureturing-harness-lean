"""Use pinned Lake and Release observations for a prepared custom production snapshot."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tarfile
import tempfile

binary, mode, directory, reference, source = sys.argv[1:]
scripts = Path(binary).resolve().parent.parent / "lib/publication/tools/scripts/worktree"
sys.path.insert(0, str(scripts))
import lean_cache_release as lake


@contextmanager
def transaction():
    command = "--candidate-v4-sequence" if mode == "candidate" else "--custom-v4-sequence"
    with subprocess.Popen([binary, command], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as child:
        def exchange(fact):
            print(json.dumps(fact), file=child.stdin, flush=True)
            answer = child.stdout.readline().rstrip("\n")
            if not answer:
                raise OSError(child.stderr.read().strip() or "v4 publication policy closed")
            return answer
        try:
            yield exchange
        finally:
            child.stdin.close()


def require(actual, expected):
    if actual != expected:
        raise ValueError("unexpected v4 publication command: " + actual)


def publish(root, partition, candidate, step):
    deadline = lake.operation_deadline()
    with tempfile.TemporaryDirectory(prefix="lean-release-") as tmp:
        stage = Path(tmp)
        with lake.cache_guard(root, shared=True):
            build = root / ".lake/build"
            if (root / ".lake").is_symlink() or not build.is_dir():
                raise ValueError("no private project build to publish")
            lake.check_native_products(build, partition)
            lake.validate_project_cache(root)
            if partition != lake.partition_path(root):
                raise ValueError("publication partition differs from the local tree")
            key = lake.release_key(root)
            identity = lake.publication_identity(root, deadline, candidate)
            require(step("source"), "inspect-release")
            tag = lake.prefix(partition, key, candidate is not None) + identity["publication_id"]
            existing = lake.existing_release(tag, deadline)
            if existing is not None:
                if existing["draft"]:
                    require(step("draft"), "refuse-draft")
                    lake.receipt("publish", "failed", _error=ValueError(),
                                 reason=f"exact release {tag} is an incomplete draft; refusing to modify it")
                elif candidate is not None:
                    require(step("existing"), "refuse-existing")
                    lake.receipt("publish", "failed", _error=ValueError(),
                                 reason=f"verification release {tag} already exists; refusing to replace it")
                else:
                    require(step("existing"), "validate-existing")
                    lake.snapshot_manifest(partition, tag, stage, deadline, expected=identity,
                                           metadata=existing, cache_key=key)
                    require(step("validated"), "exists")
                    lake.receipt("publish", "exists", tag=tag, release_target=existing.get("target_commitish"), **identity)
                return 1 if candidate is not None else 0
            require(step("missing"), "pack")
            with lake.MultipartArchiveOutput(stage, lake.ASSET, lake.CHUNK_BYTES, deadline) as out:
                with tarfile.open(stage / lake.ASSET, "w:gz", compresslevel=1, fileobj=out) as archive:
                    archive.add(build, arcname="build", filter=lake.published_tar_filter(root))
                contents = out.metadata()
        metadata = dict(schema="lean-release-seed-v4", partition=partition, cache_key=key, **identity, **contents)
        manifest = stage / lake.MANIFEST
        manifest.write_text(json.dumps(metadata, sort_keys=True) + "\n")
        lake.remaining(deadline)
        require(step("packed"), "create")
        lake.gh(deadline, "release", "create", tag, "--repo", lake.REPO, "--draft",
                "--title", "Lean cache " + partition, "--notes", "Lean compiler artifacts for incremental reuse.")
        require(step("created"), "upload")
        lake.gh(deadline, "release", "upload", tag, *(str(stage/p["name"]) for p in metadata["parts"]),
                str(manifest), "--repo", lake.REPO)
        require(step("uploaded"), "promote")
        lake.gh(deadline, "release", "edit", tag, "--repo", lake.REPO, "--draft=false", "--latest=false")
        if candidate is not None:
            require(step("promoted"), "recover")
            for name in {lake.ASSET, *(part["name"] for part in metadata["parts"])}:
                (stage / name).unlink(missing_ok=True)
            downloaded, target = stage / "downloaded", stage / "verified-target"
            downloaded.mkdir()
            target.mkdir()
            if not lake.restore_snapshot(target, partition, tag, downloaded, deadline, metadata, cache_key=key):
                raise ValueError("candidate snapshot was not installed in the empty target")
            require(step("installed"), "finish")
            pruned, error = 0, None
        else:
            require(step("promoted"), "read-back")
            current = lake.existing_release(tag, deadline)
            if current is None or current["draft"]:
                raise ValueError(f"new snapshot {tag} is not readable as published; pruned nothing")
            confirmed = stage / "confirmed"
            confirmed.mkdir()
            lake.snapshot_manifest(partition, tag, confirmed, deadline, expected=metadata,
                                   metadata=current, cache_key=key)
            require(step("confirmed"), "prune")
            pruned, error = lake.prune(partition, tag, deadline)
    lake.receipt("publish", "published", tag=tag, pruned=pruned, prune_error=error, **metadata)
    return 0


def main():
    if inherited := os.environ.pop("TRURETURING_MAINTENANCE_RUN_ID", None):
        os.environ["TRURETURING_MAINTENANCE_PARENT_RUN_ID"] = inherited
    os.environ.update(TRURETURING_MAINTENANCE_SCRIPT="lean-cache-publish",
                      TRURETURING_MAINTENANCE_REPOSITORY=str(Path.cwd()))
    lake.CURRENT_OPERATION, lake.CURRENT_MODE = "publish", mode
    lake.LOG = lake.MaintenanceLog.from_environment()
    lake.LOG.emit("run_started", action="lean-cache-publish", operation=None)
    os.environ["TRURETURING_MAINTENANCE_RUN_ID"] = lake.LOG.run_id
    lake.LOG.emit("operation_started", action="publish", operation="publish", mode=mode)
    for signum in (signal.SIGINT, signal.SIGTERM):
        signal.signal(signum, lake.interrupt_release)
    code = 2
    try:
        root = Path(directory).resolve()
        with lake.tools_install_guard(root):
            candidate = None
            if mode == "candidate":
                if reference:
                    raise ValueError("candidate mode requires an explicit local publication or exact fetch")
                lake.partition_path(root)
                candidate = lake.candidate_identity(root, source, lake.operation_deadline())
            elif reference or source:
                raise ValueError("explicit source parameters require verification mode")
            partition = lake.partition_path(root)
            if lake.REPO.lower() == "the-omega-institute/trureturing":
                raise ValueError("shared Lean cache publication requires Cache Release Publish")
            if os.getenv("LEAN_CACHE_SPARSE_PLAN") or os.path.lexists(root / lake.SPARSE_PLAN):
                raise ValueError("sparse preparation requires the general publisher")
            with transaction() as step:
                try:
                    code = publish(root, partition, candidate, step)
                except (OSError, EOFError, ValueError, TypeError, KeyError, subprocess.SubprocessError, tarfile.TarError) as error:
                    code = int(step("failed"))
                    lake.receipt("publish", "failed", _error=error, reason=str(error))
    except lake.ReleaseInterrupted as error:
        code = error.exit_code
        lake.receipt("publish", "interrupted", _phase=lake.CURRENT_PHASE, _error=error,
                     reason=str(error), exit_code=code)
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        lake.receipt("publish", "failed", _error=error, reason=str(error))
    finally:
        fields = lake.LOG_LAST
        lake.LOG.finish(code, operation="publish", action="publish", mode=mode, status=fields.get("status"),
                        outcome=fields.get("outcome"), stage=fields.get("phase"), error_type=fields.get("error_type"),
                        reason_code=fields.get("reason_code"))
    return code


sys.exit(main())
