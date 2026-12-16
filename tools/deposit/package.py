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


LEDGER_WRITER = Path("tools/StrataLint.Cli/Commands/Ledger/DagLedgerAlignWriter.cs")


def package(driver, managed, output, verifier, checker, source_root=None, repin_managed=None):
    entries = [("trureturing-lean-deposit", driver, 0o755),
               ("trureturing-ci-check", checker, 0o755),
               ("trureturing-scoped-report", verifier, 0o755)]
    entries.extend(("managed/" + name, managed / name, 0o644) for name in MANAGED_FILES)
    if repin_managed is not None:
        entries.extend(("repin-managed/" + name, repin_managed / name, 0o644) for name in MANAGED_FILES)
    if source_root is not None:
        entries.append(("sources/" + LEDGER_WRITER.as_posix(), source_root / LEDGER_WRITER, 0o644))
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
    parser.add_argument("--verifier", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--source-root", type=Path, help="source checkout used to compile the ledger")
    parser.add_argument("--repin-managed", type=Path, help="published managed writer for owner re-pins")
    args = parser.parse_args()
    package(args.driver, args.managed, args.output, args.verifier, args.checker, args.source_root, args.repin_managed)
