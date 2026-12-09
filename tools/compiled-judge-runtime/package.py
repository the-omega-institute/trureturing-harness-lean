#!/usr/bin/env python3
"""Package the original compiled-judge inputs and managed cache reader."""

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tarfile
import tempfile


SOURCE = "https://github.com/the-omega-institute/trureturing-tools.git"
REVISION = "46ede580147cee8cf0cf0f717e274ee7b7e017a7"
BUILD_REVISION = "beac0d256a8e748a1ec0ea8e37c4840190463162"
PREPARE_REVISION = "50ebb299a24d9f9b46ba2c280def6783ae619cb4"
PREPARE_ROOT = Path("tools/lean-inspector")
PREPARE_DRIVERS = {"build_inputs.py": "cache_prepare_inputs.py", "native.py": "cache_prepare_native.py"}
LAUNCHER = Path("tools/scripts/worktree/lean-cache-run.sh")
BUILD_LAUNCHER = LAUNCHER.with_name("lean-cache-public-build.sh")
RUNTIME_FILES = Path(__file__).with_name("runtime-files.txt")
FROZEN_INPUTS = Path(__file__).with_name("frozen-inputs.txt")
ARCHIVE_INPUTS = Path(__file__).with_name("archive-inputs.txt")
LAYER_FILES = Path(__file__).with_name("layer-workspace-files.txt")
LAYER_VERIFY = Path(__file__).with_name("verify-compile-layer.py")
RUNTIME = "trureturing-compiled-judge-runtime"
BASE_ARCHIVES = {
    "trureturing-compiled-judge-runtime-linux-aarch64.tar.gz": "897eebbd08fd7aa822b539e7b954f8ef756e098b670fad88106f892b5af3938d",
    "trureturing-compiled-judge-runtime-linux-x86_64.tar.gz": "09ee7faa929f1ee574ae06f891a693490fea2484506546f26bf00be7c8e9e846",
    "trureturing-compiled-judge-runtime-macos-aarch64.tar.gz": "bc2a3db3666c6f70941d395f0a387d71ba608208e9d6909da91714136652bb91",
}
SNAPSHOT_READER = Path("tools/StrataLint.Engine/Runtime/GitRepositorySnapshotReader.cs")
SNAPSHOT_REVISION = "514938980c256ae0c0fb55f46736f8b506033c50"
SNAPSHOT_SHA256 = "babfccff10f5d611f41c45d49b709368df849cbd5130875425797acc6416cb63"
MANAGED_COUNT = 39
SOURCE_COUNT = 181
MANAGED_PROJECT = "tools/StrataLint.Lean/StrataLint.Lean.csproj"
MANAGED_INPUTS = (
    ".editorconfig",
    "Directory.Build.props",
    "Directory.Packages.props",
    "global.json",
    "tools/Architecture/BannedSymbols.txt",
    "tools/Architecture/BannedSymbols.Determinism.txt",
    "tools/Architecture/BannedSymbols.Guid.txt",
    "tools/StrataLint.Engine",
    "tools/StrataLint.Engineering",
    "tools/StrataLint.Lean",
    "tools/StrataLint.Runtime",
    "tools/Trureturing.Truth",
)


def extract(source, destination, paths, revision=REVISION):
    git = ["git", "-C", source]
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1")
    for variable in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"):
        env.pop(variable, None)
    tree = subprocess.check_output(
        [*git, "--literal-pathspecs", "ls-tree", "-rz", "--full-tree", revision, "--", *paths],
        env=env,
    )
    entries = []
    for record in tree.split(b"\0")[:-1]:
        info, name = record.split(b"\t", 1)
        mode, kind, oid = info.split()
        path = Path(os.fsdecode(name))
        if (kind != b"blob" or mode not in {b"100644", b"100755"} or path.is_absolute()
                or ".." in path.parts or ".git" in path.parts
                or not any(path == Path(selected) or Path(selected) in path.parents for selected in paths)):
            raise ValueError(f"invalid source entry at {revision}: {path}")
        entries.append((path, mode, oid))
    if len({path for path, _, _ in entries}) != len(entries):
        raise ValueError(f"duplicate source entry at {revision}")
    blobs = subprocess.check_output(
        [*git, "cat-file", "--batch"], env=env,
        input=b"".join(oid + b"\n" for _, _, oid in entries),
    )
    offset = 0
    for path, mode, oid in entries:
        end = blobs.index(b"\n", offset)
        header = blobs[offset:end].split()
        if len(header) != 3 or header[:2] != [oid, b"blob"]:
            raise ValueError(f"missing Git blob for {path} at {revision}")
        offset = end + 1
        end = offset + int(header[2])
        if blobs[end:end + 1] != b"\n":
            raise ValueError(f"truncated Git blob for {path} at {revision}")
        target = destination / path
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as stream:
            stream.write(blobs[offset:end])
        target.chmod(int(mode, 8) & 0o777)
        offset = end + 1
    if offset != len(blobs):
        raise ValueError("unexpected data after the last Git blob")
    for path in paths:
        if not (destination / path).exists():
            raise ValueError(f"missing source input at {revision}: {path}")


def publish(root, payload):
    global_json = root / "global.json"
    config = json.loads(global_json.read_text())
    version = config["sdk"]["version"]
    config["sdk"]["rollForward"] = "disable"
    global_json.write_text(json.dumps(config) + "\n")
    sdk = subprocess.check_output(["dotnet", "--version"], cwd=root, text=True).strip()
    if sdk != version:
        raise ValueError(f"expected .NET SDK {version}, selected {sdk}")
    subprocess.run(
        [
            "dotnet", "publish", MANAGED_PROJECT, "--configuration", "Release",
            "--self-contained", "false", "-p:UseAppHost=false", "-p:RestoreLockedMode=true",
            "-p:ContinuousIntegrationBuild=true",
            f"-p:PathMap={root}=/trureturing-tools", "--output", payload / "managed",
        ],
        cwd=root,
        env=dict(os.environ, MSBUILDDISABLENODEREUSE="1"),
        check=True,
    )
    for debug_info in (payload / "managed").rglob("*.pdb"):
        debug_info.unlink()
    for name in ("StrataLint.Lean.dll", "StrataLint.Lean.deps.json", "StrataLint.Lean.runtimeconfig.json"):
        if not (payload / "managed" / name).is_file():
            raise ValueError(f"dotnet publish is missing {name}")
    files = [path for path in (payload / "managed").rglob("*") if path.is_file()]
    if len(files) != MANAGED_COUNT:
        raise ValueError(f"expected {MANAGED_COUNT} published managed files, found {len(files)}")
    return version


def package(payload, output):
    with output.open("wb") as stream, gzip.GzipFile(filename="", mode="wb", fileobj=stream, mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w") as archive:
            for path in sorted(payload.rglob("*")):
                if stat.S_ISDIR(path.lstat().st_mode):
                    continue
                entry = archive.gettarinfo(path, path.relative_to(payload).as_posix())
                if not entry.isfile():
                    raise ValueError(f"expected a regular package file: {path}")
                entry.uid = entry.gid = entry.mtime = 0
                entry.uname = entry.gname = ""
                entry.mode = 0o755 if entry.mode & 0o111 else 0o644
                with path.open("rb") as contents:
                    archive.addfile(entry, contents)


def populate_base(archive, payload):
    with archive.open("rb") as contents:
        digest = hashlib.file_digest(contents, "sha256").hexdigest()
        if BASE_ARCHIVES.get(archive.name) != digest:
            raise ValueError(f"base archive differs from the published beta.1.pr.205 asset: {archive}")
        contents.seek(0)
        with tarfile.open(fileobj=contents, mode="r:gz") as source:
            if any(not member.isfile() for member in source.getmembers()):
                raise ValueError("expected only regular files in the base runtime archive")
            payload.mkdir()
            source.extractall(payload, filter="data")
    return json.loads((payload / "provenance.json").read_bytes())


def populate_from_source(tools_git, stage, payload, files):
    extract(tools_git, payload, files)
    launcher_source = stage / "launcher"
    extract(tools_git, launcher_source, [LAUNCHER], revision=BUILD_REVISION)
    (launcher_source / LAUNCHER).rename(payload / BUILD_LAUNCHER)
    prepare_source = stage / "prepare"
    extract(tools_git, prepare_source, [PREPARE_ROOT / name for name in PREPARE_DRIVERS],
            revision=PREPARE_REVISION)
    for source, name in PREPARE_DRIVERS.items():
        (prepare_source / PREPARE_ROOT / source).rename(payload / PREPARE_ROOT / name)
    return {
        "source": SOURCE, "revision": REVISION, "managed_project": MANAGED_PROJECT,
        "build_launcher": {"revision": BUILD_REVISION, "source_path": str(LAUNCHER),
                           "installed_path": str(BUILD_LAUNCHER)},
        "cache_regeneration": {"revision": PREPARE_REVISION, "directory": str(PREPARE_ROOT),
                               "drivers": PREPARE_DRIVERS},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tools_git", type=Path, help="local Git repository containing the pinned tools commit")
    parser.add_argument("runtime_binary", type=Path, help="built native runtime executable for this platform")
    parser.add_argument("output", type=Path, help="new .tar.gz path with an existing parent directory")
    parser.add_argument("--base-archive", type=Path, help="reuse the pinned beta.1.pr.205 payload for this platform")
    parser.add_argument("--snapshot-reader", required=True, type=Path,
                        help="published Scribe source for the managed Git snapshot reader")
    args = parser.parse_args()
    output = args.output.absolute()
    try:
        runtime_files = RUNTIME_FILES.read_text().splitlines()
        if (len(runtime_files) != SOURCE_COUNT or len(set(runtime_files)) != SOURCE_COUNT
                or not all(name == "LICENSE" or name.startswith("tools/") for name in runtime_files)
                or "LICENSE" not in runtime_files):
            raise ValueError("invalid runtime source manifest")
        frozen_files = FROZEN_INPUTS.read_text().splitlines()
        if (not frozen_files or frozen_files != sorted(set(frozen_files))
                or set(frozen_files).intersection(runtime_files)
                or not all(name.startswith("tools/") for name in frozen_files)):
            raise ValueError("invalid frozen report source manifest")
        archive_files = ARCHIVE_INPUTS.read_text().splitlines()
        if (not archive_files or archive_files != sorted(set(archive_files))
                or set(archive_files).intersection(runtime_files + frozen_files)
                or not all(name.startswith("tools/scripts/") for name in archive_files)):
            raise ValueError("invalid archive reader source manifest")
        layer_files = LAYER_FILES.read_text().splitlines()
        if (not layer_files or layer_files != sorted(set(layer_files))
                or set(layer_files).intersection(runtime_files + frozen_files + archive_files)
                or not all(name.startswith("tools/lean-inspector/") and name.endswith(".lean")
                           for name in layer_files)):
            raise ValueError("invalid compiler workspace source manifest")
        executable = args.runtime_binary.resolve(strict=True)
        if not executable.is_file() or not executable.stat().st_mode & 0o111:
            raise ValueError(f"expected a native executable at {executable}")
        if os.path.lexists(output):
            raise FileExistsError(f"output already exists: {output}")
        with tempfile.TemporaryDirectory(prefix=".compiled-judge-", dir=output.parent) as temporary:
            stage = Path(temporary).resolve()
            payload = stage / "payload"
            if args.base_archive:
                provenance = populate_base(args.base_archive, payload)
                if (payload / RUNTIME_FILES.name).read_bytes() != RUNTIME_FILES.read_bytes():
                    raise ValueError("base runtime source manifest differs from the requested source manifest")
            else:
                provenance = populate_from_source(args.tools_git.resolve(), stage, payload,
                                                  runtime_files + frozen_files + archive_files)
            snapshot = args.snapshot_reader.read_bytes()
            if hashlib.sha256(snapshot).hexdigest() != SNAPSHOT_SHA256:
                raise ValueError("Scribe snapshot reader does not match the pinned source digest")
            managed_source = stage / "source"
            extract(args.tools_git.resolve(), managed_source, MANAGED_INPUTS)
            for directory in (managed_source, payload):
                (directory / SNAPSHOT_READER).write_bytes(snapshot)
            provenance["dotnet_sdk"] = publish(managed_source, payload)
            provenance["snapshot_reader"] = {
                "repository": "https://github.com/the-omega-institute/trureturing-harness-scribe",
                "revision": SNAPSHOT_REVISION, "path": str(SNAPSHOT_READER), "sha256": SNAPSHOT_SHA256,
            }
            extract(args.tools_git.resolve(), payload, layer_files)
            for source in (RUNTIME_FILES, LAYER_FILES, LAYER_VERIFY):
                shutil.copyfile(source, payload / source.name)
            shutil.copyfile(executable, payload / RUNTIME).chmod(0o755)
            (payload / "provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")
            archive = stage / "runtime.tar.gz"
            package(payload, archive)
            os.link(archive, output)
    except subprocess.CalledProcessError as error:
        parser.exit(1, f"compiled judge runtime: {error.cmd[0]} exited {error.returncode}\n")
    except (OSError, ValueError, tarfile.TarError) as error:
        parser.exit(1, f"compiled judge runtime: {error}\n")


if __name__ == "__main__":
    main()
