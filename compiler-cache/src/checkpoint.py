"""Locked Lake observations and the historical checkpoint archive codec."""
import argparse
import contextlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tomllib
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from collections import defaultdict

protocol = sys.stdout
scripts = Path(sys.argv[1]).resolve().parent.parent / "lib/checkpoint/tools/scripts/worktree"
sys.path.insert(0, str(scripts))
import lean_actions_shards as shards
import lean_artifact_inventory as inventory
from lean_actions import receipt, write_small_record, native_archive_paths
from lean_cache_release import cache_guard, tools_install_guard
from lean_cache_release_io import archive_sha, check_native_products


def observe(**fields):
    print(json.dumps(fields), file=protocol, flush=True)


class Logs:
    def write(self, message):
        if message:
            observe(log=message)
        return len(message)

    def flush(self):
        protocol.flush()


def receive(command):
    line = sys.stdin.readline()
    if not line:
        raise ValueError("checkpoint authorization closed")
    message = json.loads(line)
    if message["command"] != command:
        raise ValueError("unexpected checkpoint command")
    return message


def workspace_modules(root):
    modules = inventory.workspace_modules(root)
    profile = root / "Meta/lean-build-workspace"
    if (root / "Meta/tools-release.json").is_file() or not (profile / "mise.toml").is_file():
        return modules
    # The independently installed workspace owns the tool sources ignored by
    # the host Git index. Resolve that component through its live pin and bind
    # every registered source to its actual installed bytes under the install lock.
    tool = "http:trureturing-compiled-judge-runtime"
    command = ["mise", "-C", str(profile)]
    environment = os.environ | {"MISE_OVERRIDE_CONFIG_FILENAMES": "mise.toml",
                                "MISE_CEILING_PATHS": str(profile.parent)}
    subprocess.run(command + ["install", tool], env=environment, check=True, stdout=sys.stderr)
    executable = Path(subprocess.check_output(
        command + ["which", "trureturing-compiled-judge-runtime", "--tool", tool],
        env=environment, text=True).strip()).resolve()
    package = executable.parent
    reg = tomllib.loads((root / inventory.REG_INSPECTOR / "lakefile.toml").read_text())
    globs = {pattern for library in reg.get("lean_lib", [])
             for pattern in [*inventory.library_globs(library),
                             *(name + ".*" for name in inventory.library_roots(library))]}
    globs.update(exe.get("root", exe["name"]) for exe in reg.get("lean_exe", []))
    interface = inventory.interface_binding(root)
    for text in (package / "runtime-files.txt").read_text().splitlines():
        source = Path(text)
        if source.suffix != ".lean" or source.name == "lakefile.lean":
            continue
        if source.is_relative_to(inventory.INSPECTOR):
            name = ".".join(source.relative_to(inventory.INSPECTOR).with_suffix("").parts)
            owner = inventory.REG_INSPECTOR if any(inventory.matches_module_glob(name, glob)
                                                   for glob in globs) else inventory.INSPECTOR
        elif interface is None and source.is_relative_to(inventory.INTERFACE):
            name = ".".join(source.relative_to(inventory.INTERFACE).with_suffix("").parts)
            owner = inventory.INTERFACE
        else:
            continue
        actual, expected = root / source, package / source
        if actual.is_symlink() or not actual.is_file() or archive_sha(actual, None) != archive_sha(expected, None):
            raise ValueError("installed checkpoint source differs from the workspace pin: " + text)
        if owner == inventory.INSPECTOR:
            module = inventory.Module("leanInspector", source, Path("lean-inspector/producer"))
        else:
            config = tomllib.loads((root / owner / "lakefile.toml").read_text())
            build = Path(os.path.normpath(owner / config.get("buildDir", ".lake/build")))
            module = inventory.Module(config["name"], source, build.relative_to(inventory.PROJECT_BUILD))
        if name in modules and modules[name] != module:
            raise ValueError("ambiguous checkpoint module ownership: " + name)
        modules[name] = module
    return dict(sorted(modules.items(), key=lambda row: row[1].source.as_posix()))


def prepare(root, identity, previous, anchor):
    # Same resume-only layout, membership, registered paths and archive codec as
    # the historical Actions wire. Include the separately installed workspace.
    with cache_guard(root, shared=True):
        modules = workspace_modules(root)
        graph = inventory.project_imports(root, modules)
        artifacts = inventory.build_inventory(root, modules)
        layout = shards.retained_layout(root, anchor, modules, graph, previous)
        sources = shards.tracked_sources(root, modules)
        registrations = native_archive_paths(root, ["project"])["project"]
        owners = {name: key for key, group in layout.items() for shard in group for name in shard}
        groups = defaultdict(list)
        for artifact in artifacts.artifacts:
            if shards._tracked(artifact.path, registrations):
                groups[owners.get(artifact.module, shards.EXTRAS)].append(artifact.path.as_posix())
        build = root / inventory.PROJECT_BUILD
        fingerprints, entries, written = {}, {}, set()
        written_bytes = 0
        for key, paths in sorted(groups.items()):
            fingerprints[key] = shards.digest([(name, (build / name).stat().st_mode & 0o777,
                                                 archive_sha(build / name, None))
                                                for name in sorted(paths)])
            payload = shards.write_payload(root, build, paths)
            entries[key] = payload
            if payload not in written:
                written.add(payload)
                written_bytes += (root / shards.transport_payload(payload)).stat().st_size
    receipt("shards", "snapshot", complete=False, entries=len(entries),
            packed=len(written), bytes=written_bytes)
    return {"binding": identity, "owner": shards.current_owner(root), "state": "resume",
            "layout": layout, "sources": sources, "entries": entries, "fingerprints": fingerprints,
            "required": {}}


def pack(root, args, identity, previous):
    record = prepare(root, identity, previous, args.anchor)
    verified = {
        key: archive_sha(root / shards.transport_payload(digest), None)
        for key, digest in record["entries"].items()
    }
    observe(record=record, verified=verified)
    receive("commit")
    payloads = args.artifact_directory / "payload"
    payloads.mkdir(parents=True)
    for digest in sorted(set(record["entries"].values())):
        payload = root / shards.transport_payload(digest)
        shutil.move(payload, payloads / payload.name)
    write_small_record(args.artifact_directory / "index.json", record)


def restore(root, args, selected):
    if not selected:
        observe(verified={})
        receive("commit")
        return
    registrations = native_archive_paths(root, ["project"])["project"]
    lake = root / ".lake"
    if lake.is_symlink():
        raise ValueError("Actions shards require a private build")
    lake.mkdir(parents=True, exist_ok=True)
    with cache_guard(root), tempfile.TemporaryDirectory(prefix=".shards-", dir=lake) as temporary:
        stage = Path(temporary)
        unpacked, target = stage / "unpacked", lake / "build"
        if target.is_symlink() or (target.exists() and not target.is_dir()):
            raise ValueError("Actions shards require a private build directory")

        def unpack(item):
            key, digest = item
            payload = args.artifact_directory / "payload" / (digest + ".tar.gz")
            if not payload.is_file():
                return key, None, set()
            actual = archive_sha(payload, None)
            if actual != digest:
                return key, actual, set()
            paths = set()
            shards.extract_payload(payload, unpacked, registrations, paths)
            return key, actual, paths

        started = time.monotonic()
        verified, paths = {}, set()
        with ThreadPoolExecutor(max_workers=min(4, max(1, len(selected)))) as workers:
            for key, actual, extracted in workers.map(unpack, sorted(selected.items())):
                if actual is not None:
                    verified[key] = actual
                paths.update(extracted)
        extracted_seconds = time.monotonic() - started
        if unpacked.is_dir() and verified == selected:
            check_native_products(unpacked)
        observe(verified=verified)
        receive("commit")
        started = time.monotonic()
        shards.install_continuation(target, unpacked, paths, stage / "base")
        receipt("shards", "restore", complete=False, restored=len(set(selected.values())),
                missing=0, requested=len(selected), extract_seconds=round(extracted_seconds, 3),
                install_seconds=round(time.monotonic() - started, 3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("checkpoint-pack", "checkpoint-restore"))
    parser.add_argument("--repository", type=Path, default=Path.cwd())
    parser.add_argument("--state", choices=("resume",), required=True)
    parser.add_argument("--artifact-directory", required=True, type=Path)
    parser.add_argument("--anchor")
    parser.add_argument("--index", type=Path)
    parser.add_argument("--previous-run")
    parser.add_argument("--previous-attempt", type=int)
    args = parser.parse_args(sys.argv[2:])
    packing = args.operation == "checkpoint-pack"
    if packing and (not args.anchor or not re.fullmatch(r"[0-9a-f]{40}", args.anchor)):
        parser.error("checkpoint packing requires a fixed dev history anchor")
    prior_path = args.index if packing else args.artifact_directory / "index.json"
    if prior_path is not None and args.previous_attempt is None:
        parser.error("prior checkpoint requires its producing attempt")
    root = args.repository.resolve()
    with tools_install_guard(root):
        identity = shards.binding(root, "resume")
        owner = shards.current_owner(root)
        previous_run = args.previous_run if args.previous_run is not None else owner["run"]
        previous = None
        if prior_path is not None:
            previous_binding = identity | {"verification": identity["verification"] | {"run": previous_run}}
            previous = shards.read_index(prior_path, previous_binding, "resume")
        observe(binding=identity, owner=owner, previous=previous, has_previous=prior_path is not None,
                previous_run=previous_run, previous_attempt=str(args.previous_attempt))
        selected = receive("stage")["entries"]
        if packing:
            pack(root, args, identity, previous)
        else:
            restore(root, args, selected)
        observe(committed=True)


with contextlib.redirect_stdout(Logs()):
    main()
