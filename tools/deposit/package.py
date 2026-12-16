"""Pack the native deposit commands."""
import argparse
import gzip
import io
from pathlib import Path
import tarfile

def package(driver, output, verifier, checker):
    entries = [("trureturing-lean-deposit", driver, 0o755),
               ("trureturing-ci-check", checker, 0o755),
               ("trureturing-scoped-report", verifier, 0o755)]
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
    args = parser.parse_args()
    package(args.driver, args.output, args.verifier, args.checker)
