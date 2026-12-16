"""Pack the native deposit commands and the FILEMAP producer source."""
import argparse
import gzip
import io
from pathlib import Path
import tarfile

LEDGER_WRITER = Path("tools/StrataLint.Cli/Commands/Ledger/DagLedgerAlignWriter.cs")


def package(driver, output, verifier, checker, source_root=None):
    entries = [("trureturing-lean-deposit", driver, 0o755),
               ("trureturing-ci-check", checker, 0o755),
               ("trureturing-scoped-report", verifier, 0o755)]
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
    parser.add_argument("output", type=Path)
    parser.add_argument("--verifier", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--source-root", type=Path, help="FILEMAP producer source checkout")
    args = parser.parse_args()
    package(args.driver, args.output, args.verifier, args.checker, args.source_root)
