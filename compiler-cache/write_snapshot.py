"""Lake and authenticated Release observations for the indexed verification writer."""
import contextlib
import hashlib
import json
import re
import tomllib
import os
from collections import namedtuple
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile

launcher = Path.cwd()
scripts = Path(sys.argv[1]).resolve().parent.parent / "lib/publication/tools/scripts/worktree"
sys.path.insert(0, str(scripts))
import lean_cache_release as host
import lean_release_index as index
import lean_release_sparse as sparse
import lean_release_volume_remote as remote


@contextlib.contextmanager
def transaction(binary):
    with subprocess.Popen([binary, "--verification-write-sequence"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as process:
        try:
            def exchange(observed, **fields):
                print(json.dumps(dict(observed=observed, **fields)), file=process.stdin, flush=True)
                command = process.stdout.readline().rstrip("\n")
                if not command:
                    raise ValueError(process.stderr.read().strip() or "verification writer closed")
                return command
            yield exchange
        finally:
            process.stdin.close()
            process.wait()


def require(actual, expected):
    if actual != expected:
        raise ValueError(f"expected verification writer command {expected}, received {actual!r}")


def draft_snapshot(stage, partition, identity, root, physical, plan, deadline):
    with host.cache_guard(root, shared=True):
        build = root / ".lake/build"
        if (root / ".lake").is_symlink() or not build.is_dir():
            raise ValueError("no private project build to publish")
        host.check_native_products(build, partition)
        if not plan:
            host.validate_project_cache(root)
        if partition != host.partition_path(root):
            raise ValueError("publication partition differs from the local tree")
        key = host.release_key(root)
        producer = host.publication_identity(root, deadline, identity)
        tag = host.prefix(partition, key, True, indexed="volumes" if physical else True) + producer["publication_id"]
        existing = host.existing_release(tag, deadline)
        if existing is not None:
            if existing["draft"]:
                raise ValueError(f"exact release {tag} is an incomplete draft; refusing to modify it")
            raise ValueError(f"verification release {tag} already exists; refusing to replace it")
        if physical:
            contents = remote.stage_publication(host, root, stage, partition, key, producer, True, deadline)
        else:
            contents = index.pack(root, stage, host.CHUNK_BYTES, deadline)
    metadata = dict(schema=remote.SCHEMA if physical else host.INDEXED_SCHEMA,
                    partition=partition, cache_key=key, **producer, **contents)
    (stage / host.MANIFEST).write_text(json.dumps(metadata, sort_keys=True) + "\n")
    host.remaining(deadline)
    return tag, metadata


def scoped_restore(root, tag, metadata, draft, deadline):
    with tempfile.TemporaryDirectory(prefix=".release-scoped-", dir=root / ".lake") as temporary:
        control = Path(temporary)
        transport = control / "download"
        transport.mkdir()
        modules, transferred = host.restore_scoped(
            root, metadata["partition"], tag, transport, deadline, cache_key=metadata["cache_key"],
            producer=metadata["producer_commit_sha"], targets=host.VERIFICATION_TARGETS, verification=True,
            destination_root=control, release_metadata=draft, require_complete=True) or (0, 0)
        build = control / ".lake/build"
        identical = all(host.archive_sha(path, deadline) == host.archive_sha(
            root / ".lake/build" / path.relative_to(build), deadline)
            for path in build.rglob("*") if path.is_file())
        return dict(modules=modules, bytes=transferred, identical=identical)


def restore_full(root, stage, tag, metadata, draft, deadline):
    lake, build = root / ".lake", root / ".lake/build"
    if lake.is_symlink() or build.is_symlink() or not build.is_dir():
        raise ValueError("native verification requires a private source build")
    with tempfile.TemporaryDirectory(prefix=".release-verify-", dir=lake) as temporary:
        target = Path(temporary)
        downloaded = stage / "downloaded"
        downloaded.mkdir()
        host.remaining(deadline)
        shutil.rmtree(build)
        installed = host.restore_snapshot(target, metadata["partition"], tag, downloaded, deadline, metadata,
                                          cache_key=metadata["cache_key"], release_metadata=draft)
        if installed:
            (target / ".lake/build").rename(build)
        return bool(installed)


def publish(binary, root, partition, identity, physical, plan):
    def progress(phase):
        if physical:
            host.publish_progress(phase, tag=tag)
    with tempfile.TemporaryDirectory(prefix="lean-release-") as temporary, transaction(binary) as exchange:
        stage = Path(temporary)
        deadline = host.operation_deadline()
        tag, metadata = draft_snapshot(stage, partition, identity, root, physical, plan, deadline)
        key = metadata["cache_key"]
        require(exchange("staged", tag=tag, bytes=metadata["archive_bytes"]), "upload-draft")
        progress("snapshot_draft")
        host.gh(deadline, "release", "create", tag, "--repo", host.REPO, "--draft", "--title",
                "Lean cache " + partition, "--notes", "Lean compiler artifacts for incremental reuse.")
        entries = [stage / part["name"] for part in [*metadata.get("parts", []), metadata["index"]]]
        host.gh(deadline, "release", "upload", tag, *map(str, entries), str(stage / host.MANIFEST), "--repo", host.REPO)
        progress("snapshot_verify_draft")
        locator = json.loads(host.gh(deadline, "release", "view", tag, "--repo", host.REPO, "--json",
                                     "databaseId,isDraft,tagName"))
        release_id = locator.get("databaseId")
        require(exchange("draft", id=release_id if type(release_id) is int and release_id > 0 else 0,
                         tag=locator.get("tagName") or "", draft=locator.get("isDraft") is True), "restore-scoped")
        draft = json.loads(host.gh(deadline, "api", f"repos/{host.REPO}/releases/{release_id}"))
        check = stage / "draft-confirmed"
        check.mkdir()
        host.snapshot_manifest(partition, tag, check, deadline, expected=metadata, verification=True,
                               metadata=draft, cache_key=key, expect_draft=True)
        progress("snapshot_verify_restore")
        for path in {stage / host.ASSET, *entries}:
            path.unlink(missing_ok=True)
        with host.cache_guard(root):
            require(exchange("scoped", **scoped_restore(root, tag, metadata, draft, deadline)), "restore-full")
            require(exchange("restored", installed=restore_full(root, stage, tag, metadata, draft, deadline)), "promote")
            deadline = host.operation_deadline()
            progress("snapshot_promote")
            host.gh(deadline, "release", "edit", tag, "--repo", host.REPO, "--draft=false", "--latest=false")
            progress("snapshot_readback")
            current = host.existing_release(tag, deadline)
            if current is None or current["draft"]:
                raise ValueError(f"new snapshot {tag} is not readable as published; pruned nothing")
            confirmed = stage / "confirmed"
            confirmed.mkdir()
            host.snapshot_manifest(partition, tag, confirmed, deadline, expected=metadata,
                                   verification=True, metadata=current, cache_key=key)
            previous = os.environ.get("LEAN_CACHE_VOLUME_RETIRE_TAG", "")
            action = exchange("published", tag=current["tag_name"], draft=current["draft"], confirmed=True,
                              physical=physical, previous=previous)
            if action == "retire":
                remote.retire_verification(host, partition, key, tag, metadata, previous, deadline)
            else:
                require(action, "finish")
        host.receipt("publish", "published", tag=tag, pruned=0, prune_error=None, **metadata)


def main(binary, repository, ref, source):
    root = Path(repository).resolve()
    host.CURRENT_OPERATION, host.CURRENT_MODE = "publish", "verification"
    if parent := os.environ.pop("TRURETURING_MAINTENANCE_RUN_ID", None):
        os.environ["TRURETURING_MAINTENANCE_PARENT_RUN_ID"] = parent
    os.environ.update(TRURETURING_MAINTENANCE_SCRIPT="lean-cache-publish",
                      TRURETURING_MAINTENANCE_REPOSITORY=str(launcher))
    host.LOG = host.MaintenanceLog.from_environment() if host.MaintenanceLog else None
    if host.LOG is not None:
        host.LOG.emit("run_started", action=os.environ.get("TRURETURING_MAINTENANCE_SCRIPT"), operation=None)
        os.environ["TRURETURING_MAINTENANCE_RUN_ID"] = host.LOG.run_id
        host.LOG.emit("operation_started", operation="publish", action="publish", mode="verification")
    for kind in (signal.SIGINT, signal.SIGTERM):
        signal.signal(kind, host.interrupt_release)
    code = 0
    try:
        with host.tools_install_guard(root):
            identity = host.verification_identity(root, ref, source, host.operation_deadline())
            partition = host.partition_path(root)
            physical = os.environ.get("LEAN_CACHE_RELEASE_VOLUMES") == "1"
            if os.environ.get("LEAN_CACHE_SPARSE_PLAN") or os.path.lexists(root / host.SPARSE_PLAN):
                plan = sparse.read_plan(root)
            else:
                plan = None
            if plan and (not physical or plan.get("restoring_full")):
                raise ValueError("a sparse project build requires completed volume Release preparation")
            try:
                publish(binary, root, partition, identity, physical, plan)
            except (OSError, EOFError, ValueError, TypeError, KeyError, subprocess.SubprocessError, tarfile.TarError) as error:
                code = 1
                host.receipt("publish", "failed", _error=error, reason=str(error))
    except host.ReleaseInterrupted as error:
        code = error.exit_code
        host.receipt("publish", "interrupted", _phase=host.CURRENT_PHASE, _error=error,
                     reason=str(error), exit_code=code)
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        code = 2
        host.receipt("publish", "failed", _error=error, reason="verification: " + str(error))
    finally:
        if host.LOG is not None:
            fields = host.LOG_LAST
            host.LOG.finish(code, operation="publish", action="publish", mode="verification", status=fields.get("status"),
                            outcome=fields.get("outcome"), stage=fields.get("phase"), error_type=fields.get("error_type"),
                            reason_code=fields.get("reason_code"))
    return code


def recheck_retirement(binary, current_tag, previous_tag, test_id):
    env = os.environ
    deadline = host.operation_deadline()
    root = Path(env["GITHUB_WORKSPACE"]).resolve()
    if env.get("GITHUB_EVENT_NAME") != "workflow_dispatch":
        raise ValueError("retirement recheck requires the protected verification dispatch")
    identity = host.verification_identity(root, env["GITHUB_REF"], env["GITHUB_SHA"], deadline)
    partition = host.partition_path(root)
    key = host.release_key(root)
    expected_tag = host.prefix(partition, key, True, indexed="volumes") + (
        f'ci-{identity["workflow_run_id"]}-{identity["workflow_run_attempt"]}')
    if current_tag != expected_tag:
        raise ValueError("successor tag differs from this verification publication")
    with tempfile.TemporaryDirectory(prefix="lean-volume-recheck-") as temp:
        _, manifest, _ = host.snapshot_manifest(partition, current_tag, Path(temp), deadline,
                                                expected=identity, verification=True, cache_key=key)
    bound = manifest.get("volume_predecessor")
    observed_test = manifest.get("volume_test_id")
    if not isinstance(observed_test, str) or not remote.valid_binding(bound, previous_tag):
        raise ValueError("successor has no valid binding for this predecessor")
    subprocess.run([binary, "--verification-retirement-policy", test_id, observed_test,
                    current_tag, previous_tag, bound["tag"]], check=True)
    remote.retire_verification(host, partition, key, current_tag, manifest, previous_tag, deadline)
    return 0


def issued_inputs(root, source, stage, deadline):
    from lean_cache import binary_platform

    profile = "Meta/report-worker-managed-lean/mise.toml"
    config = host.checked_run(["git", "-C", str(root), "show", f"{source}:{profile}"], deadline).stdout
    tool = tomllib.loads(config)["tools"]["http:trureturing-compiled-judge-runtime"]
    system, machine = binary_platform()
    platform = ("macos" if system == "darwin" else system) + "-" + machine
    pin = tool["platforms"][platform]
    repo = "the-omega-institute/trureturing-harness-lean"
    version = tool["version"]
    if not re.fullmatch(r"[0-9][a-z0-9.-]*", version):
        raise ValueError("invalid registered input package version")
    tag = "compiled-judge-runtime-v" + version
    arch = {"arm64": "aarch64", "x64": "x86_64"}[machine]
    name = f"trureturing-compiled-judge-runtime-{platform.split('-')[0]}-{arch}.tar.gz"
    if (pin["url"] != f"https://github.com/{repo}/releases/download/{tag}/{name}"
            or not re.fullmatch(r"sha256:[0-9a-f]{64}", pin["checksum"])):
        raise ValueError("registered input pin is not an exact component release asset")
    archive = stage / name
    host.gh(deadline, "release", "download", tag, "--repo", repo, "--pattern", name, "--dir", str(stage))
    if "sha256:" + host.archive_sha(archive, deadline) != pin["checksum"]:
        raise ValueError("registered input archive differs from its protected source pin")
    return archive


def indexed_blob(original, blob, state, blobs):
    if state != b"S" or os.path.lexists(original):
        return original.read_bytes()
    blobs.stdin.write(blob + b"\n")
    blobs.stdin.flush()
    header = blobs.stdout.readline().split()
    if len(header) != 3 or header[:2] != [blob, b"blob"]:
        raise ValueError(f"missing protected source blob {original}")
    data = blobs.stdout.read(int(header[2]))
    if blobs.stdout.read(1) != b"\n":
        raise ValueError(f"invalid protected source blob {original}")
    return data


def project_inputs(root, source, view, deadline):
    host.checked_run(["git", "-C", str(root), "diff-index", "--cached", "--quiet", source, "--"], deadline)
    declaration = json.loads((root / "lean-report-inputs.json").read_bytes(),
                             object_pairs_hook=host.report_selection.unique_object)
    groups = [declaration["producer_scopes"]["lean-report"], *(declaration[key] for key in
              ("report_modules", "config_inputs", "inspector_sources", "dependency_sources") if key in declaration)]
    registered = [host.report_selection.compile_glob(item["pattern"], "registered input")
                  for group in groups for item in group["include"]]
    # Read the clean checkout's index, including the sparse-checkout bit. Bind
    # each visible input to its indexed blob before using it in the private view.
    records = subprocess.check_output(["git", "-C", root, "ls-files", "-t", "--stage", "-z"])
    project_sources = []
    with subprocess.Popen(["git", "-C", root, "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as blobs:
        try:
            for record in records.split(b"\0"):
                if not record:
                    continue
                meta, raw_name = record.split(b"\t", 1)
                state, mode, blob, slot = meta.split()
                name = os.fsdecode(raw_name)
                path = Path(name)
                project = path.suffix == ".lean" and (path.parts[0] in ("D5", "Reg", "src") or name == "Trureturing.lean")
                if not project and name != "lean-report-inputs.json" and not any(p.fullmatch(name) for p in registered):
                    continue
                original = root / path
                if slot != b"0" or mode not in (b"100644", b"100755") or original.resolve() != original:
                    raise ValueError(f"invalid checked-out registered source {name}")
                data = indexed_blob(original, blob, state, blobs)
                if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest().encode() != blob:
                    raise ValueError(f"registered source differs from its protected checkout: {name}")
                target = view / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                if project:
                    project_sources.append(name)
        finally:
            blobs.stdin.close()
    return project_sources


def workflow_inputs(root, source, stage, archive, deadline):
    view = stage / "inputs"
    import lean_artifact_inventory as inventory

    view.mkdir()
    project_sources = project_inputs(root, source, view, deadline)
    binding = inventory.interface_binding(root)
    interface_config = Path(binding["config_dir"]) if binding else inventory.INTERFACE
    if binding:
        for relative in [*binding["sources"], *(interface_config / name for name in
                         ("lakefile.lean", "lakefile.toml", "lake-manifest.json") if (root / interface_config / name).is_file())]:
            name = Path(relative)
            original, destination = root / name, view / name
            if (name.is_absolute() or ".." in name.parts or original.resolve() != original
                    or destination.resolve() != destination or not original.is_file()):
                raise ValueError(f"invalid registered interface member {name}")
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original, destination)
    inspector_sources = []
    with tarfile.open(archive, "r:gz") as released:
        for member in released:
            path = Path(member.name)
            if path.parts[:1] != ("tools",):
                continue
            if (not member.isfile() or path.as_posix() != member.name or ".." in path.parts
                    or any(part in (".git", ".lake") for part in path.parts)):
                raise ValueError(f"invalid issued source {member.name}")
            if (path.suffix == ".lean" and path.name != "lakefile.lean" and
                    (path.is_relative_to(inventory.INSPECTOR) or (not binding and path.is_relative_to(inventory.INTERFACE)))):
                inspector_sources.append(member.name)
            target = view / path
            if target.resolve() != target:
                raise ValueError(f"issued source traverses a link: {path}")
            with released.extractfile(member) as data:
                if target.exists():
                    if not target.is_file() or target.read_bytes() != data.read():
                        raise ValueError(f"issued source conflicts with the protected checkout: {path}")
                else:
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with target.open("xb") as output:
                        shutil.copyfileobj(data, output)
    inputs = RegisteredInputs(binding, interface_config, inspector_sources, project_sources)
    return view, inputs


RegisteredInputs = namedtuple("RegisteredInputs", "binding interface_config inspector_sources project_sources")


def restore_workflow(binary, repository, tag, *targets):
    root = Path(repository).resolve(strict=True)
    env = os.environ
    if (env.get("GITHUB_ACTIONS") != "true" or env.get("GITHUB_EVENT_NAME") != "workflow_dispatch"
            or env.get("GITHUB_WORKFLOW_SHA") != env.get("GITHUB_SHA")
            or root != Path(env["GITHUB_WORKSPACE"]).resolve(strict=True)):
        raise ValueError("workflow recovery requires the protected verification checkout")
    deadline = host.operation_deadline()
    identity = host.verification_identity(root, env["GITHUB_REF"], env["GITHUB_SHA"], deadline)
    host.CURRENT_OPERATION, host.CURRENT_MODE = "fetch", "verification"
    suffix = f'ci-{identity["workflow_run_id"]}-{identity["workflow_run_attempt"]}'
    with host.cache_guard(root), tempfile.TemporaryDirectory(prefix="lean-workflow-recovery-") as temporary:
        if (root / ".lake").is_symlink() or os.path.lexists(root / ".lake/build"):
            raise ValueError("workflow recovery requires a clean private project build")
        stage = Path(temporary).resolve()
        source = identity["producer_commit_sha"]
        archive = issued_inputs(root, source, stage, deadline)
        view, inputs = workflow_inputs(root, source, stage, archive, deadline)
        key = host.release_key(view)
        partition = host.partition_path(root)
        expected_tags = [host.prefix(partition, key, True, indexed=kind) + suffix for kind in (True, "volumes")]
        subprocess.run([binary, "--workflow-verification-tag", tag, *expected_tags], check=True)
        snapshot = host.snapshot_manifest(partition, tag, stage, deadline, expected=identity,
                                          verification=True, cache_key=key)
        if targets:
            result = host.restore_scoped(view, partition, tag, stage, deadline, cache_key=key,
                                         producer=identity["producer_commit_sha"], targets=targets,
                                         verification=True, destination_root=root, require_complete=True,
                                         validated_snapshot=snapshot, registered_inputs=inputs)
            if not result or not all(result):
                raise ValueError("workflow recovery did not install the requested modules")
        else:
            from lean_artifact_inventory import lake_configuration
            if lake_configuration(view, inputs) != snapshot[1]["lake_inputs_sha256"]:
                raise ValueError("Lake workspace configuration differs from the verification publication")
            if not host.restore_snapshot(root, partition, tag, stage, deadline, expected=identity,
                                         cache_key=key, validated_snapshot=snapshot):
                raise ValueError("workflow recovery did not install the published build")
    return 0


def restore_indexed(repository, tag, producer, *targets):
    if os.environ.get("GITHUB_ACTIONS") == "true":
        raise ValueError("indexed verification recovery requires the independent consumer context")
    sys.argv = ["trureturing-compiler-publication", "fetch", "--mode=candidate",
                f"--repository={repository}", f"--tag={tag}", f"--source-commit={producer}",
                *(f"--target={target}" for target in targets)]
    return host.main()


binary, operation, *args = sys.argv[1:]
if operation == "publish":
    sys.exit(main(binary, *args))
try:
    if operation == "workflow-restore":
        sys.exit(restore_workflow(binary, *args))
    if operation == "restore":
        sys.exit(restore_indexed(*args))
    if operation == "recheck":
        sys.exit(recheck_retirement(binary, *args))
    raise ValueError("unknown indexed verification operation")
except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
    print(f"indexed verification {operation}: {error}", file=sys.stderr)
    sys.exit(1)
