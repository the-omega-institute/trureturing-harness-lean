"""Read the packaged Lake observations and write the admitted preparation in its historical format."""
from contextlib import redirect_stdout
import fcntl
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import sys
import tarfile
from tempfile import TemporaryDirectory

binary, repository, directory, *options = sys.argv[1:]
root = Path(repository)
destination = Path(directory)
sys.path.insert(0, str(Path(binary).resolve().parent.parent / "lib/checkpoint/tools/scripts/worktree"))
import lean_actions as actions
import lean_actions_shards as shards
from lean_artifact_inventory import retired_report_path

protocol = sys.stdout


def observe(**fields):
    print(json.dumps(fields), file=protocol, flush=True)


def instruction():
    line = sys.stdin.readline()
    if not line:
        raise EOFError()
    return json.loads(line)


class Logs:
    def write(self, text):
        if text:
            observe(log=text)
        return len(text)

    def flush(self):
        protocol.flush()


def native_members(layers):
    roots = {p.relative_to(root) for patterns in actions.native_archive_paths(root, layers).values()
             for pattern in patterns for p in root.glob(pattern)}
    return sorted(p for p in roots if roots.isdisjoint(p.parents))


def keep_member(member):
    parts = PurePosixPath(member.name).parts
    if len(parts) >= 4 and parts[:2] == (".lake", "build"):
        if retired_report_path(PurePosixPath(*parts[2:4])):
            return None
    return member


def publish(stage):
    # The Action uploads this directory after the command exits. Serialize competing
    # packers and roll back its owned members if a replacement fails.
    backup = stage / ".previous"
    backup.mkdir()
    destination.mkdir(exist_ok=True)
    if destination.is_symlink():
        raise ValueError("preparation destination must be a directory")
    installed = []
    replaced = []
    try:
        for name in ("shards", "project.json", "native.tar.gz", "preparation.json"):
            incoming, current = stage / name, destination / name
            if current.exists() or current.is_symlink():
                current.rename(backup / name)
                replaced.append(name)
            if incoming.exists():
                incoming.rename(current)
                installed.append(name)
    except BaseException:
        for name in reversed(installed):
            (destination / name).rename(stage / name)
        for name in reversed(replaced):
            (backup / name).rename(destination / name)
        raise


def write_preparation():
    observe(current_work=actions.project_work(root) is not None, packages=(root / ".lake/packages").is_dir(),
            build=(root / ".lake/build").is_dir())
    context = instruction()["context"]
    binding = shards.binding(root, "complete") if options else None
    previous = shards.read_index(Path(options[1]), binding, "complete") if len(options) == 2 else None
    observe(owner_ref=previous["owner"]["ref"] if previous else None)
    if instruction() != {"pack": True}:
        raise ValueError("preparation packing was not authorized")
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".pack-preparation-", dir=destination.parent) as tmp:
        stage = Path(tmp).resolve()
        layers = actions.LAYERS
        material = {}
        if options:
            # Each invocation owns this process and its content-addressed scratch
            # directory. Two producers can generate the same digest concurrently.
            shards.STAGE = stage / "generation"
            index = shards.prepare(root, binding, "complete", previous, options[0], preparation=True)
            payloads = stage / "shards"
            payloads.mkdir()
            for digest in sorted(set(index["entries"].values())):
                payload = root / shards.transport_payload(digest)
                shutil.move(payload, payloads / payload.name)
            (stage / "project.json").write_text(json.dumps(index, separators=(",", ":")) + "\n")
            files = list(payloads.iterdir())
            material = dict(referenced=0, bundled=len(files), bundled_bytes=sum(p.stat().st_size for p in files))
            layers = ("dependency",)
        with tarfile.open(stage / "native.tar.gz", "w:gz", compresslevel=1) as archive:
            for path in native_members(layers):
                archive.add(root / path, arcname=str(path), filter=keep_member)
        actions.write_small_record(stage / "preparation.json", context | {
            "partition": actions.partition_path(root), "elan_key": actions.elan_key(root)})
        parent = os.open(destination.parent, os.O_RDONLY)
        try:
            fcntl.flock(parent, fcntl.LOCK_EX)
            publish(stage)
        finally:
            os.close(parent)
        observe(material=material)


try:
    with redirect_stdout(Logs()):
        write_preparation()
except EOFError:
    sys.exit(2)
except Exception as error:
    observe(error=str(error))
    sys.exit(2)
