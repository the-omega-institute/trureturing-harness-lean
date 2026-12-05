"""Check the installed compiler stage against the historical build handoff."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile

MODULE = "D5Checks.CompareLocalDecls"
TARGETS = ("Reg.LayerFixture", "D5.LayerFixtureRight", "D5.LayerFixtureLeft")
LEGACY = "tools/scripts/worktree/lean_compile_layers.py"
OLEANS = ".lake/build/lib/lean/D5Checks/CompareLocalDecls.olean"


def inspect(path):
    with tarfile.open(path) as archive:
        names = archive.getnames()
        assert names[-1] == "compile-layer.json"
        index = json.load(archive.extractfile(names[-1]))
        assert set(index["files"]) == set(names[:-1])
        for name, expected in index["files"].items():
            assert hashlib.file_digest(archive.extractfile(name), "sha256").hexdigest() == expected, name
        return names, index


def replay(root, executable, *, historical, retired=False):
    base = root / "build/layer-fixture"
    env = os.environ | {
        "MISE_TRUSTED_CONFIG_PATHS": str(root),
        "STRATALINT_ACCEPT_COLD_BUILD": "1",
    }
    legacy = root / LEGACY

    def invoke(mode, stage, targets, code=0, marker=None):
        directory = base / mode
        directory.mkdir(parents=True, exist_ok=True)
        args = ["--stage", stage, "--artifacts", directory, *targets]
        command = {
            "original": [sys.executable, "-B", legacy, "build"],
            "current": [executable, "--host-root", root, "build-compile-layer"],
        }[mode]
        result = subprocess.run([*command, *args], cwd=root, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(result.stdout, end="", flush=True)
        assert result.returncode == code, (mode, stage, targets, result.returncode)
        if marker:
            assert marker in result.stdout, (mode, marker)
        return directory / f"{stage}.tar.gz"

    def compare(baseline, candidate):
        assert inspect(candidate) == inspect(baseline), (baseline, candidate)
        assert baseline.read_bytes() == candidate.read_bytes(), (baseline, candidate)
        print(hashlib.file_digest(candidate.open("rb"), "sha256").hexdigest(), candidate.name, flush=True)

    options = [
        ("common", ("--target", MODULE)), ("0", ("--target", MODULE)),
        ("common", ("--target", *TARGETS)), ("0", ()),
    ]
    if historical:
        config = root / ".config/mise/conf.d"
        tool = "http:trureturing-interface-inventory"
        scoped = env | {"MISE_OVERRIDE_CONFIG_FILENAMES": "reg-interface.toml",
                        "MISE_CEILING_PATHS": str(config.parent)}
        mise = ["mise", "-C", config]
        subprocess.run([*mise, "install", tool], cwd=root, env=scoped, check=True)
        for name, binary in (("TRURETURING_REG_MANIFEST", "trureturing-reg-manifest"),
                             ("TRURETURING_INTERFACE_INVENTORY", "trureturing-interface-inventory")):
            path = subprocess.check_output([*mise, "which", binary, "--tool", tool], cwd=root,
                                           env=scoped, text=True).strip()
            assert Path(path).is_absolute() and os.access(path, os.X_OK), path
            env[name] = path
        baselines = [invoke("original", stage, targets) for stage, targets in options[:2]]
        # Use distinct directories because the next call reuses each stage name.
        saved = base / "saved"
        saved.mkdir(exist_ok=True)
        for index, path in enumerate(baselines):
            (saved / f"{index}.tar.gz").write_bytes(path.read_bytes())
        host_launcher = root / "tools/scripts/worktree/lean-cache-run.sh"
        legacy.write_text("raise SystemExit('POISONED_HOST_BUILD')\n")
        host_launcher.write_text("exit 97\n")
        pin = json.loads((root / "Meta/tools-release.json").read_text())["sha256"]
        (root / "build/tools-releases" / (pin + ".tar.gz")).unlink()
        for index, (stage, targets) in enumerate(options[:2]):
            compare(saved / f"{index}.tar.gz", invoke("current", stage, targets))
        assert "POISONED_HOST_BUILD" in legacy.read_text() and host_launcher.read_text() == "exit 97\n"
        return

    # Remove a genuine Lake module output to demonstrate that the command
    # compiles it and then packages the produced frame.
    olean = root / OLEANS
    olean.unlink(missing_ok=True)
    invoke("current", "common", ("--target", MODULE))
    assert not olean.exists()
    built = invoke("current", "0", ("--target", MODULE))
    assert olean.is_file() and olean.stat().st_size > 0
    assert "lib/lean/D5Checks/CompareLocalDecls.olean" in inspect(built)[1]["files"]
    digest = built.read_bytes()
    invoke("current", "0", ("--target", MODULE))
    assert built.read_bytes() == digest
    invoke("current", "0", ("--target",), 2, "--target requires")
    invoke("current", "0", ("--target", MODULE + ".Missing"), 1, "unknown Lean modules")
    assert built.read_bytes() == digest
    source = root / "src/D5Checks/CompareLocalDecls.lean"
    original = source.read_bytes()
    try:
        source.write_bytes(original + b"\n")
        invoke("current", "0", ("--target", MODULE), 1, "compile inputs differ")
        assert built.read_bytes() == digest
    finally:
        source.write_bytes(original)
    if retired:
        for stage, targets in options[2:]:
            inspect(invoke("current", stage, targets))
    print("real Lake output, archive repeat, refusal, and target argv checked", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", type=Path)
    parser.add_argument("executable", type=Path)
    route = parser.add_mutually_exclusive_group()
    route.add_argument("--historical", action="store_true")
    route.add_argument("--retired", action="store_true")
    args = parser.parse_args()
    replay(args.host.resolve(), args.executable.resolve(), historical=args.historical, retired=args.retired)


if __name__ == "__main__":
    main()
