"""Exercise the released Chrono planner and the native admission CLI using their public formats."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

COMPONENT = Path(__file__).resolve().parents[1]
ADMISSION_ARCHIVES = ["original archive", "modified archive", ""]


def exercise(chrono, admission, stage):
    registration = stage / ".chrono-harness"
    registration.mkdir()
    for name in ("cache.json", "registry.json"):
        shutil.copyfile(COMPONENT / name, registration / name)
    module = "D5.Example"
    archive = stage / "shard.tar.gz"
    original, modified, empty = (s.encode() for s in ADMISSION_ARCHIVES)
    archive.write_bytes(original)
    (stage / "source.lean").write_text("example : True := by trivial\n")
    (stage / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
    input_key = "12" * 32
    environment = ["leanprover/lean4:v4.35.0", ["mathlib/linux-arm64"], ""]
    publication = dict(schema="lean-module-shards-v1", kind="compiler", version="fixture",
                       source="ab" * 20, mathlib="mathlib")
    request = dict(module=module, environment=environment, compiler_input=input_key)
    descriptor = dict(artifact_kind="compiler", members=["D5.Other", module], bytes=archive.stat().st_size,
                      sha256=hashlib.sha256(archive.read_bytes()).hexdigest())
    index = dict(publication, targets={module: dict(key=input_key, shard="part")}, shards={"part": descriptor})
    plan = dict(publication, compiler_dag=dict(environment=environment))

    planner = [chrono, "plan", "--host-root", stage, "--config",
               ".chrono-harness/cache.json", "--consumer", "lean.restore"]

    def check(expected, *, req=request, idx=index, published=plan):
        observation = subprocess.check_output(planner)
        paths = [stage / name for name in ("request.json", "index.json", "compiler-plan.json", "observations.json")]
        for path, value in zip(paths, (req, idx, published)):
            path.write_text(json.dumps(value))
        paths[-1].write_bytes(observation)
        result = subprocess.run([admission, *paths], capture_output=True)
        assert result.returncode == expected, (expected, result.returncode, result.stderr)
    check(0)
    check(2, req=dict(request, module="D5.Other"))
    check(2, req=dict(request, compiler_input="34" * 32))
    check(2, req=dict(request, environment=["another Lean", *environment[1:]]))
    check(2, published=dict(plan, version="another publication"))
    for members in ([module, module], ["D5.Other"]):
        changed = deepcopy(index)
        changed["shards"]["part"]["members"] = members
        check(2, idx=changed)
    archive.write_bytes(modified)
    check(2)
    archive.write_bytes(empty)
    check(2)
    from route import exercise_route
    exercise_route(Path(admission).resolve().with_name("trureturing-lean-cache-fetch"))
    from leaf import exercise_leaf
    exercise_leaf(admission)
    from install import exercise_install
    exercise_install(chrono, admission, stage, planner, request, index, plan)
    archive.unlink()
    result = subprocess.run(planner, capture_output=True)
    assert result.returncode == 2 and b"E_CACHE_INPUT" in result.stderr, result


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(*sys.argv[1:], Path(directory).resolve())
