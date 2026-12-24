#!/usr/bin/env python3
"""Package the original compiled-judge inputs and managed cache reader."""

import argparse
import base64
from contextlib import ExitStack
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
REPORT_REVISION = "e47d7b50eb43b4f01b37c3882c1a86aee9cdecf4"
REPORT_INPUTS = (
    "tools/scripts/worktree/lean_generation_facets.py",
    "tools/scripts/worktree/lean_module_remote.py",
)
PREPARE_ROOT = Path("tools/lean-inspector")
PREPARE_DRIVERS = {"build_inputs.py": "cache_prepare_inputs.py", "native.py": "cache_prepare_native.py"}
LAUNCHER = Path("tools/scripts/worktree/lean-cache-run.sh")
BUILD_LAUNCHER = LAUNCHER.with_name("lean-cache-public-build.sh")
RUNTIME_FILES = Path(__file__).with_name("runtime-files.txt")
FROZEN_INPUTS = Path(__file__).with_name("frozen-inputs.txt")
ARCHIVE_INPUTS = Path(__file__).with_name("archive-inputs.txt")
RECOVERY_SOURCES = Path(__file__).with_name("recovery-sources.txt")
RUNTIME = "trureturing-compiled-judge-runtime"
MANAGED_COUNT = 39
SOURCE_COUNT = 181
MANAGED_PROJECT = "tools/StrataLint.Lean/StrataLint.Lean.csproj"
YAML_DOTNET_OLD = "16.3.0"
YAML_DOTNET_NEW = "18.1.2"
YAML_DOTNET_OLD_HASH = "SgMOdxbz8X65z8hraIs6hOEdnkH6hESTAIUa7viEngHOYaH+6q5XJmwr1+yb9vJpNQ19hCQY69xbFsLtXpobQA=="
YAML_DOTNET_NEW_HASH = "tICOyA2dfHxfaz1zYUQuos988sMUk/EMjmZ+BR97Y0I6vdjwSdAsIiZM5ev8abxYc+8Sbej1mYCYT2J3sjJ98w=="
YAML_DOTNET_ARCHIVE_SHA512 = "lR1zX7HbKlNMyjGXZ83oNhqdIBh7GsGw7TZi0O6SSmUty/AESi+xWmUeTKryX03ZWA+mlwm0+aPs/nc46/JURQ=="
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


def patch_yaml_dotnet(root):
    """Apply the audited YamlDotNet security fix to the frozen managed inputs.

    The Tools source and its archive digest remain fixed.  Only the package
    version and lock-file content hash are changed in the private managed
    source before the locked publish.  An incomplete or already-patched input
    is rejected instead of silently producing a mixed package.
    """
    paths = (
        root / "Directory.Packages.props",
        root / "tools/StrataLint.Engine/packages.lock.json",
        root / "tools/StrataLint.Lean/packages.lock.json",
    )
    replacements = []
    for index, path in enumerate(paths):
        text = path.read_text()
        if YAML_DOTNET_OLD not in text or (index and YAML_DOTNET_OLD_HASH not in text):
            raise ValueError(f"managed input is missing the pinned YamlDotNet {YAML_DOTNET_OLD}: {path}")
        if YAML_DOTNET_NEW in text or YAML_DOTNET_NEW_HASH in text:
            raise ValueError(f"mixed YamlDotNet inputs: {path}")
        text = text.replace(YAML_DOTNET_OLD_HASH, YAML_DOTNET_NEW_HASH)
        text = text.replace(YAML_DOTNET_OLD, YAML_DOTNET_NEW)
        if YAML_DOTNET_OLD in text or YAML_DOTNET_OLD_HASH in text:
            raise ValueError(f"failed to replace the pinned YamlDotNet input: {path}")
        replacements.append((path, text))

    # Keep the originals until all three replacements in the private source succeed.
    with tempfile.TemporaryDirectory(dir=root) as temporary, ExitStack() as rollback:
        staged = Path(temporary) / "updated"
        for index, (path, text) in enumerate(replacements):
            original = Path(temporary) / str(index)
            os.link(path, original)
            staged.write_text(text)
            shutil.copymode(path, staged)
            os.replace(staged, path)
            rollback.callback(os.replace, original, path)
        rollback.pop_all()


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
    # A runner can retain a package with a different bytes/hash pair in its
    # global NuGet cache after a package is republished.  Locked restore must
    # validate the package downloaded for this source, so use fresh package
    # and HTTP caches for each archive build instead of accepting stale bytes.
    with tempfile.TemporaryDirectory(prefix=".compiled-judge-nuget-", dir=root.parent) as cache:
        cache_root = Path(cache)
        subprocess.run(
            [
                "dotnet", "publish", MANAGED_PROJECT, "--configuration", "Release",
                "--self-contained", "false", "-p:UseAppHost=false", "-p:RestoreLockedMode=true",
                "-p:ContinuousIntegrationBuild=true",
                f"-p:PathMap={root}=/trureturing-tools", "--output", payload / "managed",
            ],
            cwd=root,
            env=dict(os.environ, MSBUILDDISABLENODEREUSE="1",
                     NUGET_PACKAGES=str(cache_root / "packages"),
                     NUGET_HTTP_CACHE_PATH=str(cache_root / "http-cache")),
            check=True,
        )
        archive = cache_root / "packages" / "yamldotnet" / YAML_DOTNET_NEW.lower() \
            / f"yamldotnet.{YAML_DOTNET_NEW}.nupkg"
        if not archive.is_file():
            raise ValueError(f"locked publish did not download {archive}")
        archive_hash = base64.b64encode(hashlib.sha512(archive.read_bytes()).digest()).decode()
        if archive_hash != YAML_DOTNET_ARCHIVE_SHA512:
            raise ValueError(f"unexpected YamlDotNet {YAML_DOTNET_NEW} archive hash: {archive_hash}")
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tools_git", type=Path, help="local Git repository containing the pinned tools commit")
    parser.add_argument("runtime_binary", type=Path, help="built native runtime executable for this platform")
    parser.add_argument("output", type=Path, help="new .tar.gz path with an existing parent directory")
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
        recovery_sources = RECOVERY_SOURCES.read_text().splitlines()
        if (not recovery_sources or recovery_sources != sorted(set(recovery_sources))
                or set(recovery_sources).intersection(runtime_files + frozen_files + archive_files)
                or not all(name.startswith("tools/lean-inspector/") and name.endswith(".lean")
                           for name in recovery_sources)):
            raise ValueError("invalid compiler recovery source manifest")
        executable = args.runtime_binary.resolve(strict=True)
        if not executable.is_file() or not executable.stat().st_mode & 0o111:
            raise ValueError(f"expected a native executable at {executable}")
        if os.path.lexists(output):
            raise FileExistsError(f"output already exists: {output}")
        with tempfile.TemporaryDirectory(prefix=".compiled-judge-", dir=output.parent) as temporary:
            stage = Path(temporary).resolve()
            payload = stage / "payload"
            managed_source = stage / "source"
            source_files = runtime_files + frozen_files + archive_files + recovery_sources
            extract(args.tools_git.resolve(), payload, [name for name in source_files if name not in REPORT_INPUTS])
            extract(args.tools_git.resolve(), payload, REPORT_INPUTS, revision=REPORT_REVISION)
            extract(args.tools_git.resolve(), managed_source, MANAGED_INPUTS)
            launcher_source = stage / "launcher"
            extract(args.tools_git.resolve(), launcher_source, [LAUNCHER], revision=BUILD_REVISION)
            (launcher_source / LAUNCHER).rename(payload / BUILD_LAUNCHER)
            prepare_source = stage / "prepare"
            extract(args.tools_git.resolve(), prepare_source, [PREPARE_ROOT / name for name in PREPARE_DRIVERS],
                    revision=PREPARE_REVISION)
            for source, name in PREPARE_DRIVERS.items():
                (prepare_source / PREPARE_ROOT / source).rename(payload / PREPARE_ROOT / name)
            patch_yaml_dotnet(managed_source)
            sdk = publish(managed_source, payload)
            provenance = {"source": SOURCE, "revision": REVISION, "managed_project": MANAGED_PROJECT,
                          "dotnet_sdk": sdk, "yaml_dotnet": {"from": YAML_DOTNET_OLD,
                                                               "to": YAML_DOTNET_NEW,
                                                               "content_hash": YAML_DOTNET_NEW_HASH,
                                                               "archive_sha512": YAML_DOTNET_ARCHIVE_SHA512,
                                                               "scope": ["Directory.Packages.props",
                                                                         "tools/StrataLint.Engine/packages.lock.json",
                                                                         "tools/StrataLint.Lean/packages.lock.json"]}}
            provenance["report_reader"] = {"revision": REPORT_REVISION, "files": REPORT_INPUTS}
            provenance["build_launcher"] = {"revision": BUILD_REVISION, "source_path": str(LAUNCHER),
                                            "installed_path": str(BUILD_LAUNCHER)}
            provenance["cache_regeneration"] = {"revision": PREPARE_REVISION, "directory": str(PREPARE_ROOT),
                                                "drivers": PREPARE_DRIVERS}
            shutil.copyfile(RUNTIME_FILES, payload / RUNTIME_FILES.name)
            shutil.copyfile(RECOVERY_SOURCES, payload / RECOVERY_SOURCES.name)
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
