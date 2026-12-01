"""Exercise the released worker environment command on scheduled compiler units."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

exe = Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    plan = root / "plan.json"
    assignment = root / "assignment.json"
    targets = root / "targets.txt"
    units = {
        "host": {"module": "D5.Z", "kind": "build", "backend": "hosted"},
        "same": {"module": "D5.Z", "kind": "build", "backend": "strict"},
        "audit": {"module": "Reg.A", "kind": "audit"},
        "reference": {"module": "Trureturing", "kind": "build", "backend": "reference"},
        "outside": {"module": "D55.Modified", "kind": "build", "backend": "hosted"},
    }
    plan.write_text(json.dumps({"compiler_dag": {"units": units}}))

    def run(keys, seconds="37"):
        assignment.write_text(json.dumps(keys))
        return subprocess.run([exe, "worker-environment", plan, assignment, seconds, targets],
                              cwd=root, capture_output=True)

    def check(keys, modules, cache):
        process = run(keys)
        process.check_returncode()
        expected = f"seconds=37\ninstall-release={str(bool(keys)).lower()}\nuse-omega-cache={str(cache).lower()}\n"
        if modules:
            expected += f"targets-file={targets}\n"
        assert process.stdout == expected.encode()
        assert targets.read_bytes() == "".join(f"{module}\n" for module in modules).encode()

    check([], [], False)
    check(["outside"], [], False)
    check(["host"], ["D5.Z"], False)
    check(["same"], ["D5.Z"], True)
    check(["reference"], ["Trureturing"], True)
    check(["audit"], ["Reg.A"], True)
    check(list(reversed(units)), ["D5.Z", "Reg.A", "Trureturing"], True)
    before = targets.read_bytes()
    for keys, seconds in [(["host", "absent"], "37"), (["host"], "invalid")]:
        failure = run(keys, seconds)
        assert failure.returncode == 1 and not failure.stdout and targets.read_bytes() == before

    marker = root / "compiler-version"
    version = b"lean-modules-" + b"0123456789abcdef" * 2 + b"01234567"
    for contents, accepted in [
        (None, False), (version + b"\n", True), (b" \t" + version + b"\t \nignored", True),
        (version, False), (version + b"\r\n", False), (version.upper() + b"\n", False),
        (version[:-1] + b"g\n", False), (version[:-1] + b"\n", False), (version + b"0\n", False),
        (b"other-prefix-" + version[13:] + b"\n", False), (b"\n" + version + b"\n", False),
        (version[:8] + b"\0" + version[8:] + b"\n", True),
    ]:
        if contents is not None:
            marker.write_bytes(contents)
        actual = subprocess.check_output([exe, "compiler-version", marker])
        assert actual == (b"compiler-version=" + version + b"\n" if accepted else b""), contents
        if sys.platform == "linux":
            original = subprocess.check_output([
                "bash", "-c",
                'if [[ -f "$1" ]] && read -r v < "$1" && [[ "$v" =~ ^lean-modules-[0-9a-f]{40}$ ]]; '
                'then echo "compiler-version=$v"; fi', "worker", marker,
            ])
            assert actual == original, contents
    assert subprocess.check_output([exe, "compiler-version", root]) == b""
    assert subprocess.run([exe, "compiler-version"], capture_output=True).returncode == 2
