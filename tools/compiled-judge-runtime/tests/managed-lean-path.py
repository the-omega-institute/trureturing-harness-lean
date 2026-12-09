"""Exercise the installed runtime and its legacy package selection."""

import argparse
import errno
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


DLL = "StrataLint.Lean.dll"
MANAGED = (DLL, "StrataLint.Lean.deps.json", "StrataLint.Lean.runtimeconfig.json")


def run(program, arguments, cwd, status, *, stdout=b"", error=None):
    result = subprocess.run([program, *arguments], cwd=cwd, capture_output=True, check=False)
    if (result.returncode != status or result.stdout != stdout
            or (error.encode() not in result.stderr if error else result.stderr)):
        raise AssertionError(f"{program} {arguments}: {result!r}")
    print(f"{program.name} {list(map(str, arguments))!r}: {status}")


def path_output(runtime):
    return os.fsencode(runtime.parent / "managed" / DLL) + b"\n"


def exercise_utility_reader(root, candidate, previous):
    subprocess.run(["git", "init", "-q", root], check=True)
    (root / "D5").mkdir()
    (root / "D5/Fixture.lean").write_text("def fixture : Nat := 1\n")
    digest = "a" * 64
    pin = root / "Meta/tools-release.json"
    pin.write_text('{"sha256":"' + digest + '"}\n')
    args = ["lean-utility-input", "--with-scope", "--targets", "D5.Fixture"]
    dotnet = Path(shutil.which("dotnet"))
    selected = candidate.parent / "managed" / DLL
    run(dotnet, [selected, *args], root, 0, stdout=b"[]\n[]\n")
    run(dotnet, [previous.parent / "managed" / DLL, *args], root, 2, error=digest + ".tar.gz")
    run(dotnet, [selected, *args], root, 0, stdout=b"[]\n[]\n")
    run(dotnet, [selected, *args[:-1], "D5.Absent"], root, 2, error="target does not exist")
    (root / "D5/from-tools").symlink_to("../tools/referent")
    run(dotnet, [selected, *args], root, 2, error=digest + ".tar.gz")
    (root / "D5/from-tools").unlink()
    pin.unlink()
    run(dotnet, [selected, *args], root, 0, stdout=b"[]\n[]\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("previous", nargs="+", type=Path)
    args = parser.parse_args()
    candidate = args.candidate.resolve(strict=True)
    with tempfile.TemporaryDirectory(dir=candidate.parent.parent) as temp:
        root = Path(temp).resolve()
        paired = root / "paired checkout"
        (paired / "Meta").mkdir(parents=True)
        pin = paired / "Meta/tools-release.json"
        pin.write_text("invalid host issuer intentionally outside selector scope\n")
        run(candidate, ["managed-lean-path"], paired, 0, stdout=path_output(candidate))
        if set(paired.rglob("*")) != {pin.parent, pin}:
            raise AssertionError("selector changed the host checkout")
        for version in args.previous:
            previous = version.resolve(strict=True)
            run(previous, ["managed-lean-path"], paired, 2, error="Usage:")
            run(candidate, ["managed-lean-path", "--runtime", previous], paired, 0,
                stdout=path_output(previous))

        exercise_utility_reader(paired, candidate, args.previous[0].resolve(strict=True))

        for malformed in (
            ["--runtime"], ["--runtime", ""], ["--runtime", "relative"],
            ["--unknown", candidate], ["--runtime", candidate, "extra"],
        ):
            run(candidate, ["managed-lean-path", *malformed], root, 2, error="Usage:")
        run(candidate, ["--host-root", root, "managed-lean-path"], root, 2, error="Usage:")
        for invalid in (root, root / "missing", pin):
            run(candidate, ["managed-lean-path", "--runtime", invalid], root, 1,
                error=str(invalid))

        installation = root / "test package"
        managed = installation / "managed"
        managed.mkdir(parents=True)
        executable = installation / candidate.name
        shutil.copy2(candidate, executable)
        for name in MANAGED:
            shutil.copy2(candidate.parent / "managed" / name, managed / name)
        run(executable, ["managed-lean-path"], root, 0, stdout=path_output(executable))
        for name in MANAGED:
            path = managed / name
            parked = path.with_suffix(".parked")
            path.rename(parked)
            run(executable, ["managed-lean-path"], root, 1, error=name)
            run(candidate, ["managed-lean-path", "--runtime", executable], root, 1, error=name)
            path.symlink_to(parked)
            run(executable, ["managed-lean-path"], root, 1, error=name)
            path.unlink()
            parked.rename(path)
        managed.rename(installation / "moved")
        managed.symlink_to("moved")
        run(executable, ["managed-lean-path"], root, 1, error="expected a directory")
        managed.unlink()
        (installation / "moved").rename(managed)
        for part in (b"unsafe\npath", b"unsafe\rpath", b"invalid-utf8-\xff"):
            unsafe = root / os.fsdecode(part)
            try:
                installation.rename(unsafe)
            except OSError as error:
                if part.endswith(b"\xff") and error.errno == errno.EILSEQ:
                    print("filesystem rejected the non-UTF-8 directory name")
                    continue
                raise
            run(unsafe / executable.name, ["managed-lean-path"], root, 1, error="without line breaks")
            unsafe.rename(installation)


if __name__ == "__main__":
    main()
