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
