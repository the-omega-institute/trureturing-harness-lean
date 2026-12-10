"""Exercise the installed checkpoint selector and the exact arguments passed to its chosen child."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

binary = Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as temporary:
    parent = Path(temporary).resolve()
    host = parent / "host with spaces"
    profile = host / "Meta/compile-layer-build"
    profile.mkdir(parents=True)
    pin = profile / "mise.toml"
    issuer = host / "Meta/tools-release.json"
    record = parent / "child.json"
    tools = parent / "bin"
    tools.mkdir()
    for name in ("mise", "python3"):
        child = tools / name
        child.write_text(
            "#!" + sys.executable + "\n"
            "import json, os, sys\n"
            "with open(os.environ['CHILD_RECORD'], 'w') as out:\n"
            "    json.dump([sys.argv, os.getcwd(), os.environ.get('MISE_TRUSTED_CONFIG_PATHS'), "
            "os.environ.get('MISE_CEILING_PATHS'), os.environ.get('MISE_OVERRIDE_CONFIG_FILENAMES')], out)\n"
            "sys.exit(int(os.environ['CHILD_EXIT']))\n"
        )
        child.chmod(0o755)

    env = os.environ | {"PATH": str(tools), "CHILD_RECORD": str(record)}
    args = ["--stage", "3", "--artifacts", str(parent / "output path"), "--target", "D5.Second", "D5.First"]

    def run(options, expected, child_status=0):
        record.unlink(missing_ok=True)
        result = subprocess.run([binary, "--host-root", host, "checkpoint-stage-build", *options],
                                cwd=parent, env=env | {"CHILD_EXIT": str(child_status)}, capture_output=True)
        assert result.returncode == expected, (result.returncode, result.stderr)
        return json.loads(record.read_text()) if record.exists() else None

    def pinned():
        argv, cwd, trusted, ceiling, filenames = run(args, 23, 23)
        assert cwd == str(host) and (trusted, ceiling, filenames) == (str(profile), str(host / "Meta"), "mise.toml")
        assert argv == [str(tools / "mise"), "-C", str(profile), "exec", "http:trureturing-compiled-judge-runtime",
                        "--", "trureturing-compiled-judge-runtime", "--host-root", str(host), "build-compile-layer", *args]

    assert run(args, 1) is None
    issuer.write_text("{}")
    old = run(args, 17, 17)
    assert old[:2] == [[str(tools / "python3"), "tools/scripts/worktree/lean_compile_layers.py", "build", *args], str(host)]
    pin.write_text("")
    pinned()
    pin.unlink()
    assert run(args, 17, 17) == old
    pin.symlink_to(issuer)
    assert run(args, 1) is None
    pin.unlink()
    pin.write_text("")
    pinned()
    issuer.unlink()
    pinned()
    assert run(["--stage", "4", "--artifacts", "out"], 2) is None
