"""Pack the native deposit command and its measured .NET dependencies."""
import argparse
import gzip
import io
from pathlib import Path
import tarfile

MANAGED_FILES = (
    "Pidgin.dll",
    "StrataLint.Configuration.dll",
    "StrataLint.Engine.dll",
    "StrataLint.Engineering.dll",
    "StrataLint.Lean.dll",
    "StrataLint.Lean.runtimeconfig.json",
    "StrataLint.Runtime.dll",
    "StrataLint.deps.json",
    "StrataLint.dll",
    "StrataLint.runtimeconfig.json",
    "Tomlyn.dll",
    "Trureturing.Truth.dll",
    "YamlDotNet.dll",
)


def package(driver, managed, output):
    entries = [("trureturing-lean-deposit", driver, 0o755)]
    entries.extend(("managed/" + name, managed / name, 0o644) for name in MANAGED_FILES)
    files = [(name, path.read_bytes(), mode) for name, path, mode in entries]
    with output.open("wb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w") as archive:
            for name, data, mode in files:
                member = tarfile.TarInfo(name)
                member.size = len(data)
                member.mode = mode
                archive.addfile(member, io.BytesIO(data))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("managed", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    package(args.driver, args.managed, args.output)
