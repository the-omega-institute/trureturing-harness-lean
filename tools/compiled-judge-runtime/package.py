#!/usr/bin/env python3
"""Package the compiled judge runtime or the standalone compiler supervisor."""

import argparse
import gzip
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
REPORT_FACETS = Path("tools/scripts/worktree/lean_generation_facets.py")
REPORT_READERS = Path("pr-report-readers")
PREPARE_ROOT = Path("tools/lean-inspector")
PREPARE_DRIVERS = {"build_inputs.py": "cache_prepare_inputs.py", "native.py": "cache_prepare_native.py"}
LAUNCHER = Path("tools/scripts/worktree/lean-cache-run.sh")
BUILD_LAUNCHER = LAUNCHER.with_name("lean-cache-public-build.sh")
RUNTIME_FILES = Path(__file__).with_name("runtime-files.txt")
FROZEN_INPUTS = Path(__file__).with_name("frozen-inputs.txt")
ARCHIVE_INPUTS = Path(__file__).with_name("archive-inputs.txt")
RUNTIME = "trureturing-compiled-judge-runtime"
SUPERVISOR = "trureturing-report-supervisor"
SUPERVISOR_SCRIPT = Path("tools/scripts/report/report-supervisor.sh")
MAINTENANCE_LIB = Path("tools/scripts/lib/maintenance-log-lib.sh")
SUPERVISOR_FILES = (
    "LICENSE", SUPERVISOR_SCRIPT, Path("tools/scripts/lib/resource-observation-lib.sh"),
    MAINTENANCE_LIB, Path("tools/scripts/maintenance_log.py"),
)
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


def replace_once(path, replacements):
    source = path.read_bytes()
    for old, new in replacements:
        if source.count(old) != 1:
            raise ValueError(f"expected exactly one support lookup in {path}: {old!r}")
        source = source.replace(old, new, 1)
    path.write_bytes(source)


def supervisor_payload(tools_git, executable, payload):
    extract(tools_git, payload, SUPERVISOR_FILES)
    script = payload / SUPERVISOR_SCRIPT
    source = script.read_bytes()
    parser_start, parser_end = b'\nROLE=""\n', b'\nREPOSITORY_ROOT='
    if source.count(parser_start) != 1 or source.count(parser_end) != 1:
        raise ValueError("expected one argument parser in the pinned supervisor")
    start = source.index(parser_start)
    end = source.index(parser_end, start)
    # The standalone native entry validates the public CLI. The no-slot
    # backend receives three private positional operands before the worker.
    replace_once(script, (
        (source[start:end], b'\nREPOSITORY_ROOT="$1"\nNATIVE_SUPERVISOR="$2"\nROLE="$3"\n'
         b'shift 3\nLEAN_SLOT=0\n'),
        (b'REPOSITORY_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd -P)"',
         b'SUPPORT_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd -P)"'),
        (b'$REPOSITORY_ROOT/tools/scripts/lib/resource-observation-lib.sh',
         b'$SUPPORT_ROOT/tools/scripts/lib/resource-observation-lib.sh'),
        (b'if [[ -f "$REPOSITORY_ROOT/tools/scripts/lib/maintenance-log-lib.sh" ]]; then\n'
         b'  source "$REPOSITORY_ROOT/tools/scripts/lib/maintenance-log-lib.sh"',
         b'if [[ -f "$SUPPORT_ROOT/tools/scripts/lib/maintenance-log-lib.sh" ]]; then\n'
         b'  source "$SUPPORT_ROOT/tools/scripts/lib/maintenance-log-lib.sh"'),
        (b'if [[ "$BUILD_TIMED_OUT" == "1" ]]; then rc=124; fi\nexit "$rc"\n',
         b'rc="$("$NATIVE_SUPERVISOR" --worker-status "$BUILD_TIMED_OUT" "$rc")"\nexit "$rc"\n'),
    ))
    replace_once(payload / MAINTENANCE_LIB, (
        (b'$repository/tools/scripts/maintenance_log.py', b'$SUPPORT_ROOT/tools/scripts/maintenance_log.py'),
    ))
    shutil.copyfile(executable, payload / SUPERVISOR).chmod(0o755)
    provenance = {
        "source": SOURCE, "revision": REVISION, "component": SUPERVISOR,
        "support_root_adjustments": [str(SUPERVISOR_SCRIPT), str(MAINTENANCE_LIB)],
    }
    (payload / "provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tools_git", type=Path, help="local Git repository containing the pinned tools commit")
    parser.add_argument("runtime_binary", type=Path, help="built native runtime executable for this platform")
    parser.add_argument("output", type=Path, help="new .tar.gz path with an existing parent directory")
    parser.add_argument("--compiler-supervisor", action="store_true", help="package only compiler supervision support")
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
        executable = args.runtime_binary.resolve(strict=True)
        if not executable.is_file() or not executable.stat().st_mode & 0o111:
            raise ValueError(f"expected a native executable at {executable}")
        if os.path.lexists(output):
            raise FileExistsError(f"output already exists: {output}")
        with tempfile.TemporaryDirectory(prefix=".compiled-judge-", dir=output.parent) as temporary:
            stage = Path(temporary).resolve()
            payload = stage / "payload"
            archive = stage / "runtime.tar.gz"
            if args.compiler_supervisor:
                supervisor_payload(args.tools_git.resolve(), executable, payload)
                package(payload, archive)
                os.link(archive, output)
                return
            managed_source = stage / "source"
            extract(args.tools_git.resolve(), payload, runtime_files + frozen_files + archive_files)
            extract(args.tools_git.resolve(), managed_source, MANAGED_INPUTS)
            launcher_source = stage / "launcher"
            extract(args.tools_git.resolve(), launcher_source, [LAUNCHER], revision=BUILD_REVISION)
            (launcher_source / LAUNCHER).rename(payload / BUILD_LAUNCHER)
            prepare_source = stage / "prepare"
            extract(args.tools_git.resolve(), prepare_source, [PREPARE_ROOT / name for name in PREPARE_DRIVERS],
                    revision=PREPARE_REVISION)
            for source, name in PREPARE_DRIVERS.items():
                (prepare_source / PREPARE_ROOT / source).rename(payload / PREPARE_ROOT / name)
            report_source = stage / "report"
            extract(args.tools_git.resolve(), report_source, [REPORT_FACETS], revision=REPORT_REVISION)
            readers = payload / REPORT_READERS
            readers.mkdir()
            (report_source / REPORT_FACETS).rename(readers / REPORT_FACETS.name)
            shutil.copyfile(Path(__file__).with_name("restore_pr_reports.py"), readers / "restore_pr_reports.py")
            sdk = publish(managed_source, payload)
            provenance = {"source": SOURCE, "revision": REVISION, "managed_project": MANAGED_PROJECT, "dotnet_sdk": sdk}
            provenance["build_launcher"] = {"revision": BUILD_REVISION, "source_path": str(LAUNCHER),
                                            "installed_path": str(BUILD_LAUNCHER)}
            provenance["cache_regeneration"] = {"revision": PREPARE_REVISION, "directory": str(PREPARE_ROOT),
                                                "drivers": PREPARE_DRIVERS}
            provenance["pr_report_reader"] = {"revision": REPORT_REVISION, "source_path": str(REPORT_FACETS),
                                              "installed_path": str(REPORT_READERS / REPORT_FACETS.name)}
            shutil.copyfile(RUNTIME_FILES, payload / RUNTIME_FILES.name)
            shutil.copyfile(executable, payload / RUNTIME).chmod(0o755)
            (payload / "provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")
            package(payload, archive)
            os.link(archive, output)
    except subprocess.CalledProcessError as error:
        parser.exit(1, f"compiled judge runtime: {error.cmd[0]} exited {error.returncode}\n")
    except (OSError, ValueError, tarfile.TarError) as error:
        parser.exit(1, f"compiled judge runtime: {error}\n")


if __name__ == "__main__":
    main()
