"""Exercise the native setup command against isolated elan homes."""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

binary = Path(sys.argv[1]).resolve()
installer = Path(sys.argv[2]).resolve()
pin = "leanprover/lean4:v4.35.0"

def execute(argv, env, cwd, code=0):
    result = subprocess.run(argv, env=env, cwd=cwd, text=True, capture_output=True)
    assert result.returncode == code, (argv, result.returncode, result.stdout, result.stderr)
    return result

with tempfile.TemporaryDirectory() as folder:
    root = Path(folder)
    elan_dir = root / "elan"
    env = os.environ | {"ELAN_HOME": str(elan_dir), "PATH": str(installer.parent) + os.pathsep + os.environ["PATH"]}
    project = root / "project"
    project.mkdir()
    config = project / "lean-toolchain"
    path_file = root / "github-path"
    setup = [binary, config, "--github-path", path_file]

    execute(setup, env, project, 1)
    config.write_bytes(b"\r\n")
    execute(setup, env, project, 1)
    assert not elan_dir.exists() and not path_file.exists()

    config.write_bytes(pin.encode() + b"\r\n")
    cold = execute(setup, env, project)
    assert "Lean version 4.35.0" in cold.stdout
    assert path_file.read_text() == str(elan_dir / "bin") + "\n"
    elan = elan_dir / "bin" / "elan"
    assert "elan 4.5.0" in execute([elan, "--version"], env, project).stdout
    assert "4.35.0" in execute([elan_dir / "bin" / "lean", "--version"], env, root).stdout

    warm = execute(setup, env, project)
    assert "Lean version 4.35.0" in warm.stdout and "already installed" in warm.stderr
    assert path_file.read_text() == (str(elan_dir / "bin") + "\n") * 2
    execute([binary, config, "--attempts", "1"], env, project)
    for args in ([], [config, "--attempts", "0"], [config, "--attempts", "+2"],
                 [config, "--attempts", "01"], [config, "--github-path"], [config, "--other", "x"]):
        execute([binary, *args], env, project, 64)

    config.write_text("--help\n")
    execute([binary, config, "--attempts", "1"], env, project, 1)
    assert "4.35.0" in execute([elan_dir / "bin" / "lean", "--version"], env, root).stdout

with tempfile.TemporaryDirectory() as folder:
    root = Path(folder)
    bin_dir = root / "elan" / "bin"
    bin_dir.mkdir(parents=True)
    log = root / "calls"
    env = os.environ | {"ELAN_HOME": str(bin_dir.parent), "CALLS": str(log), "MARKER": str(root / "failed")}
    config = root / "pin"
    config.write_text("test-pin\n")
    tool = bin_dir / "elan"
    tool.write_text(f"#!{sys.executable}\n" + """
import json, os, sys
from pathlib import Path
with Path(os.environ["CALLS"]).open("a") as out:
    out.write(json.dumps(sys.argv[1:]) + "\\n")
marker = Path(os.environ["MARKER"])
if sys.argv[1] == "toolchain" and not marker.exists():
    marker.touch()
    sys.exit(17)
""")
    tool.chmod(0o755)
    lake = bin_dir / "lake"
    lake.write_text("#!/bin/sh\nexit 42\n")
    lake.chmod(0o755)
    execute([binary, config, "--attempts", "1"], env, root, 1)
    assert [json.loads(row) for row in log.read_text().splitlines()] == [["toolchain", "install", "--", "test-pin"]]
    (root / "failed").unlink()
    log.unlink()
    execute([binary, config, "--attempts", "2"], env, root, 42)
    assert [json.loads(row) for row in log.read_text().splitlines()] == [
        ["toolchain", "install", "--", "test-pin"], ["toolchain", "install", "--", "test-pin"], ["default", "--", "test-pin"]
    ]
