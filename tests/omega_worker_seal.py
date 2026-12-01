"""Exercise the released command with a retried Omega plan and exact worker result bytes."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

exe = Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    plan = root / "plan.json"
    worker = "0-补"
    unit = dict(key="compiler-unit-f", asset="compiled.tar.gz", fingerprint="f" * 64,
                artifact_kind="compiler", members=["D5.One", "D5.Two"])
    plan.write_text(json.dumps({"compiler_dag": {"units": {"unit": unit}}}))
    attempt = 3
    origin = dict(attempt=1, plan=hashlib.sha256(plan.read_bytes()).hexdigest(),
                  repository="example/lean", run=47, sha="a" * 40)
    (root / "origin.json").write_text(json.dumps(origin))
    env = os.environ | dict(GITHUB_RUN_ATTEMPT=str(attempt), GITHUB_RUN_ID="47", GITHUB_SHA=origin["sha"],
                            GITHUB_REPOSITORY=origin["repository"], OMEGA_PLAN_ARTIFACT="omega-consumer-plan-1")
    out = root / "receipt.json"
    result = root / "result.json"
    row = unit | dict(bytes=10**20, sha256="3b" * 32, version="v2")
    def run(rows, keys, success, scope=env):
        result.write_text(json.dumps(rows, indent=2) + "\n")
        (root / "workers.json").write_text(json.dumps({worker: {"keys": keys}}))
        before = out.read_bytes() if out.exists() else None
        p = subprocess.run([exe, "seal", plan, worker, result], env=scope, capture_output=True)
        if success:
            assert p.returncode == 0, p.stderr
            receipt = origin | dict(plan_attempt=origin["attempt"], attempt=attempt, batch=worker,
                                    result=hashlib.sha256(result.read_bytes()).hexdigest())
            assert out.read_bytes() == (json.dumps(receipt, sort_keys=True, separators=(",", ":")) + "\n").encode()
        else:
            assert p.returncode == 1 and p.stderr and not p.stdout, (p.returncode, p.stderr)
            assert (out.read_bytes() if out.exists() else None) == before

    assert subprocess.run([exe, "seal"], capture_output=True).returncode == 2
    run({}, ["unit"], False)
    run({}, [], True)
    run({"unit": row}, ["unit"], True)
    run({"unit": row}, [], False)
    run({"unit": row}, ["missing"], False)
    run({"unit": row, "other": row}, ["unit", "other"], False)
    for field, invalid in [("asset", "other"), ("fingerprint", ""), ("members", ["D5.Two", "D5.One"]),
                           ("artifact_kind", "audit"), ("key", "other"), ("version", ""),
                           ("sha256", "3B" * 32), ("sha256", "0" * 63), ("sha256", "g" * 64),
                           ("bytes", 0), ("bytes", -1), ("bytes", 1.5), ("bytes", True), ("bytes", "1")]:
        run({"unit": row | {field: invalid}}, ["unit"], False)
    run({"unit": row}, ["unit"], False, env | {"GITHUB_RUN_ID": "48"})
    run({"unit": row}, ["unit"], False, env | {"OMEGA_PLAN_ARTIFACT": "omega-consumer-plan-2"})
