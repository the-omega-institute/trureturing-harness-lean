"""Package the refresh driver, native state reader and scoped Lean producer."""
import argparse
import gzip
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

PROJECT = "tools/StrataLint.Lean/StrataLint.Lean.csproj"
MANAGED_FILES = (
    "Pidgin.dll",
    "StrataLint.Lean.deps.json",
    "StrataLint.Engine.dll",
    "StrataLint.Engineering.dll",
    "StrataLint.Lean.dll",
    "StrataLint.Lean.runtimeconfig.json",
    "StrataLint.Runtime.dll",
    "Tomlyn.dll",
    "Trureturing.Truth.dll",
)


def add(archive, name, data, mode):
    entry = tarfile.TarInfo(name)
    entry.size = len(data)
    entry.mode = mode
    archive.addfile(entry, io.BytesIO(data))


def write_bundle(bundle, driver, managed, reader):
    with bundle.open("wb") as raw, gzip.GzipFile(fileobj=raw, filename="", mode="wb", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w") as archive:
            add(archive, "trureturing-frozen-refresh", driver.read_bytes(), 0o755)
            add(archive, "libexec/trureturing-lean-deposit", reader.read_bytes(), 0o755)
            for name in MANAGED_FILES:
                add(archive, "managed/" + name, (managed / name).read_bytes(), 0o644)


def package(tools, revision, driver, output, reader):
    with tempfile.TemporaryDirectory(dir=output.parent) as temporary:
        stage = Path(temporary)
        source = stage / "source"
        source.mkdir()
        with (stage / "source.tar").open("w+b") as stream:
            subprocess.run(["git", "-C", tools, "archive", "--format=tar", revision], stdout=stream, check=True)
            stream.seek(0)
            with tarfile.open(fileobj=stream) as archive:
                archive.extractall(source, filter="data")
        sdk = json.loads((source / "global.json").read_bytes())["sdk"]["version"]
        actual = subprocess.check_output(["dotnet", "--version"], cwd=source, text=True).strip()
        if actual != sdk:
            raise ValueError(f"expected .NET SDK {sdk}, found {actual}")
        managed = stage / "published"
        subprocess.run(
            ["dotnet", "publish", PROJECT, "-c", "Release", "--self-contained", "false", "-p:UseAppHost=false",
             "-p:RestoreLockedMode=true", f"-p:PathMap={source}=/trureturing-tools", "--output", managed],
            env=dict(os.environ, MSBUILDDISABLENODEREUSE="1", UseSharedCompilation="false"),
            cwd=source, check=True,
        )
        bundle = stage / "frozen-refresh.tar.gz"
        write_bundle(bundle, driver, managed, reader)
        os.link(bundle, output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tools_git", type=Path)
    parser.add_argument("revision")
    parser.add_argument("driver", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--reader", type=Path, required=True)
    args = parser.parse_args()
    package(args.tools_git.resolve(), args.revision, args.driver, args.output.resolve(), args.reader)
