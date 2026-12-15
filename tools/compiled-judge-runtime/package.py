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
import sys
import tarfile
import tempfile


SOURCE = "https://github.com/the-omega-institute/trureturing-tools.git"
REVISION = "46ede580147cee8cf0cf0f717e274ee7b7e017a7"
PROJECT_REVISION = "62c4f467972186c7d5b60180ba14fcbda95fd32d"
CURRENT_PROJECT_REVISION = "3c784afc0b01a3878f4dbefd99b0d274046e3612"
CATALOG_BASE = {
    "linux-aarch64": "0cb85fd7917ccee544e9235f1d8d2496791837a1211d56fd44aa5a19cd2212e7",
    "linux-x86_64": "88a94ae7a4134f28bc04e6c69d4862c5a550d84febcfb5e9eb21d119d98efa5c",
    "macos-aarch64": "455b6f2ec05ba1ef2e3331c3c81cbd7db0a9d3826ef9886759c1d79920dee9cb",
}
RUNTIME_FILES = Path(__file__).with_name("runtime-files.txt")
RUNTIME = "trureturing-compiled-judge-runtime"
MANAGED_COUNT = 42
PUBLISHED_PRODUCER = {
    "linux-aarch64": "8218dcad319c10098f3a51401afb15fdfecc0b4d0da0f7086d136621528e7a90",
    "linux-x86_64": "5211a3d2669c1c73ed3ab8363ab11aa83c19b1b12975ec9c72bcd91e31079165",
    "macos-aarch64": "5a3471d4c98c4ec5a65e806030784f7b093a7b7096fd308d6164b7e427b6cc9f",
}
SOURCE_COUNT = 181
MANAGED_PROJECT = "tools/StrataLint.Lean/StrataLint.Lean.csproj"
ANALYZER_INPUTS = (
    "tools/Architecture/BannedSymbols.txt",
    "tools/Architecture/BannedSymbols.Determinism.txt",
    "tools/Architecture/BannedSymbols.Guid.txt",
)
MANAGED_INPUTS = (
    ".editorconfig",
    "Directory.Build.props",
    "Directory.Packages.props",
    "global.json",
    *ANALYZER_INPUTS,
    "tools/StrataLint.Engine",
    "tools/StrataLint.Engineering",
    "tools/StrataLint.Lean",
    "tools/StrataLint.Runtime",
    "tools/Trureturing.Truth",
)


def pinned_git_environment():
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1")
    for variable in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"):
        env.pop(variable, None)
    return env


def extract(source, destination, paths, revision=REVISION):
    git = ["git", "-C", source]
    env = pinned_git_environment()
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


def retain_planning_sources(source, scratch, payload):
    roots = ("tools/lean-inspector", "tools/lean-inspector-interface")
    extract(source, scratch, roots)
    paths = sorted(
        file.relative_to(scratch).as_posix() for file in scratch.rglob("*.lean")
        if ".lake" not in file.relative_to(scratch).parts
    )
    for path in paths:
        target = payload / path
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(scratch / path, target)
    (payload / "inspector-planning-files.txt").write_text(
        "".join(path + "\n" for path in paths), encoding="utf-8"
    )


def record_engineering_projects(source, revision, scratch, output):
    listing = subprocess.check_output(
        ["git", "-C", source, "ls-tree", "-rz", "--name-only", "--full-tree", revision, "--", "tools"],
        env=pinned_git_environment(),
    )
    paths = sorted(os.fsdecode(path) for path in listing.split(b"\0") if path.endswith(b".csproj"))
    if not paths:
        raise ValueError(f"no engineering projects at {revision}")
    extract(source, scratch, paths, revision)
    with output.open("w", encoding="utf-8", newline="\n") as record:
        for path in paths:
            original = scratch / path
            mode = "100755" if original.stat().st_mode & 0o111 else "100644"
            digest = hashlib.sha256(original.read_bytes()).hexdigest()
            record.write(f"{mode}\t{digest}\t{path}\n")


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
    symbols = {payload / "managed" / name for name in ("StrataLint.Lean.pdb", "StrataLint.Engine.pdb", "Trureturing.Truth.pdb")}
    for debug_info in (payload / "managed").rglob("*.pdb"):
        if debug_info not in symbols:
            debug_info.unlink()
    for name in ("StrataLint.Lean.dll", "StrataLint.Lean.pdb", "StrataLint.Engine.pdb", "Trureturing.Truth.pdb", "StrataLint.Lean.deps.json", "StrataLint.Lean.runtimeconfig.json"):
        if not (payload / "managed" / name).is_file():
            raise ValueError(f"dotnet publish is missing {name}")
    files = [path for path in (payload / "managed").rglob("*") if path.is_file()]
    if len(files) != MANAGED_COUNT:
        raise ValueError(f"expected {MANAGED_COUNT} published managed files, found {len(files)}")
    for project, names in (
        ("StrataLint.Lean", ("packages.lock.json",)),
        ("StrataLint.Engine", ("StrataLint.Engine.csproj", "packages.lock.json")),
        ("Trureturing.Truth", ("Trureturing.Truth.csproj", "packages.lock.json")),
    ):
        root_path = Path("tools") / project
        inputs = payload / "build-inputs" / root_path
        inputs.mkdir(parents=True)
        for name in names:
            shutil.copy2(root / root_path / name, inputs / name)
    for name in ANALYZER_INPUTS:
        destination = payload / "build-inputs" / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(root / name, destination)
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


def retain_published_producer(archive, platform, payload):
    with archive.open("rb") as contents:
        if hashlib.file_digest(contents, "sha256").hexdigest() != PUBLISHED_PRODUCER[platform]:
            raise ValueError(f"unexpected published {platform} producer archive")
        contents.seek(0)
        with tarfile.open(fileobj=contents, mode="r:gz") as source:
            for entry in source:
                if entry.name == "provenance.json" or entry.name.startswith(("managed/", "build-inputs/")):
                    source.extract(entry, payload, filter="data")


def refresh_catalog(arguments):
    parser = argparse.ArgumentParser(description="Refresh only the engineering inventories in a published runtime.")
    parser.add_argument("platform", choices=CATALOG_BASE)
    parser.add_argument("previous", type=Path)
    parser.add_argument("projects", type=Path)
    parser.add_argument("original", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args(arguments)
    with tempfile.TemporaryDirectory(prefix=".catalog-", dir=args.output.parent) as temporary:
        stage = Path(temporary)
        payload = stage / "payload"
        with args.previous.open("rb") as contents:
            if hashlib.file_digest(contents, "sha256").hexdigest() != CATALOG_BASE[args.platform]:
                parser.error(f"unexpected {args.platform} catalog base")
            contents.seek(0)
            with tarfile.open(fileobj=contents, mode="r:gz") as archive:
                archive.extractall(payload, filter="data")
        catalog = payload / "engineering-project-files.txt"
        catalog.replace(payload / "pre-worktree-retirement-engineering-project-files.txt")
        record_engineering_projects(args.original.resolve(), REVISION, stage / "original",
                                    payload / "original-engineering-project-files.txt")
        record_engineering_projects(args.projects.resolve(), CURRENT_PROJECT_REVISION, stage / "projects", catalog)
        archive_path = stage / "runtime.tar.gz"
        package(payload, archive_path)
        os.link(archive_path, args.output)


def main():
    if sys.argv[1:2] == ["refresh-catalog"]:
        return refresh_catalog(sys.argv[2:])
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tools_git", type=Path, help="local Git repository containing the pinned tools commit")
    parser.add_argument("runtime_binary", type=Path, help="built native runtime executable for this platform")
    parser.add_argument("output", type=Path, help="new .tar.gz path with an existing parent directory")
    parser.add_argument("--project-tools-git", type=Path, help="repository containing the separately pinned engineering projects")
    parser.add_argument("--published-producer", type=Path, help="compiled runtime archive from release .10.pr.168")
    parser.add_argument("--platform", choices=PUBLISHED_PRODUCER, help="platform of the published producer")
    args = parser.parse_args()
    if (args.published_producer is None) != (args.platform is None):
        parser.error("--published-producer and --platform must be used together")
    output = args.output.absolute()
    try:
        runtime_files = RUNTIME_FILES.read_text().splitlines()
        if (len(runtime_files) != SOURCE_COUNT or len(set(runtime_files)) != SOURCE_COUNT
                or not all(name == "LICENSE" or name.startswith("tools/") for name in runtime_files)
                or "LICENSE" not in runtime_files):
            raise ValueError("invalid runtime source manifest")
        executable = args.runtime_binary.resolve(strict=True)
        if not executable.is_file() or not executable.stat().st_mode & 0o111:
            raise ValueError(f"expected a native executable at {executable}")
        if os.path.lexists(output):
            raise FileExistsError(f"output already exists: {output}")
        with tempfile.TemporaryDirectory(prefix=".compiled-judge-", dir=output.parent) as temporary:
            stage = Path(temporary).resolve()
            payload = stage / "payload"
            managed_source = stage / "source"
            extract(args.tools_git.resolve(), payload, runtime_files)
            retain_planning_sources(args.tools_git.resolve(), stage / "planning", payload)
            catalog = payload / "engineering-project-files.txt"
            record_engineering_projects(args.tools_git.resolve(), REVISION, stage / "projects", catalog)
            if args.project_tools_git is not None:
                catalog.rename(payload / "historical-engineering-project-files.txt")
                record_engineering_projects(args.project_tools_git.resolve(), PROJECT_REVISION,
                                            stage / "current-projects", catalog)
            if args.published_producer is None:
                extract(args.tools_git.resolve(), managed_source, MANAGED_INPUTS)
                sdk = publish(managed_source, payload)
                provenance = {"source": SOURCE, "revision": REVISION, "managed_project": MANAGED_PROJECT, "dotnet_sdk": sdk}
                (payload / "provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")
            else:
                retain_published_producer(args.published_producer, args.platform, payload)
            shutil.copyfile(RUNTIME_FILES, payload / RUNTIME_FILES.name)
            shutil.copyfile(executable, payload / RUNTIME).chmod(0o755)
            archive = stage / "runtime.tar.gz"
            package(payload, archive)
            os.link(archive, output)
    except subprocess.CalledProcessError as error:
        parser.exit(1, f"compiled judge runtime: {error.cmd[0]} exited {error.returncode}\n")
    except (OSError, ValueError, tarfile.TarError) as error:
        parser.exit(1, f"compiled judge runtime: {error}\n")


if __name__ == "__main__":
    main()
