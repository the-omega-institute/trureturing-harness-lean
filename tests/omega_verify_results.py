"""Use the native receipt writer and collector with the installed worker partition checker."""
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
    parts = root / "parts"
    parts.mkdir()
    env = os.environ | dict(GITHUB_REPOSITORY="example/lean", GITHUB_RUN_ID="44", GITHUB_SHA="a" * 40,
                            GITHUB_RUN_ATTEMPT="3", OMEGA_PLAN_ARTIFACT="omega-consumer-plan-2")
    def invoke(args, code, attempt="3"):
        result = subprocess.run([exe, *args], env=env | {"GITHUB_RUN_ATTEMPT": attempt}, capture_output=True)
        assert result.returncode == code, (args, result.returncode, result.stderr)
        assert not result.stdout
        if code:
            assert result.stderr

    def collect(code):
        invoke(["verify-results", plan, parts], code)

    def set_plan(units, groups):
        plan.write_text(json.dumps({"compiler_dag": {"units": units}}))
        origin = dict(repository=env["GITHUB_REPOSITORY"], sha=env["GITHUB_SHA"], run=44, attempt=2,
                      plan=hashlib.sha256(plan.read_bytes()).hexdigest())
        (root / "origin.json").write_text(json.dumps(origin))
        (root / "workers.json").write_text(json.dumps({key: {"keys": values} for key, values in groups.items()}))

    def seal(batch, rows, attempt="3"):
        folder = parts / batch
        folder.mkdir(exist_ok=True)
        result = folder / "result.json"
        result.write_text(json.dumps(rows, indent=2) + "\n")
        invoke(["seal", plan, batch, result], 0, attempt)

    invoke(["verify-results"], 2)
    set_plan({}, {})
    collect(0)
    set_plan({}, {"empty": []})
    collect(1)
    seal("empty", {})
    collect(0)
    unit = dict(key="unit", asset="unit.zst", fingerprint="f" * 64, artifact_kind="compiler", members=["D5.One"])
    row = unit | dict(bytes=19, sha256="e" * 64, version="v1")
    set_plan({"unit": unit}, {"empty": [], "worker": ["unit"]})
    seal("empty", {})
    seal("worker", {"unit": row}, "2")
    collect(0)
    record = parts / "worker/receipt.json"
    original = record.read_bytes()
    for key, value in [("attempt", 1), ("attempt", 4), ("attempt", True), ("plan_attempt", 1),
                       ("run", 45), ("batch", "empty"), ("plan", "0" * 64), ("result", "0" * 64)]:
        record.write_text(json.dumps(json.loads(original) | {key: value}))
        collect(1)
    record.write_bytes(original)
    result = parts / "worker/result.json"
    result.write_bytes(result.read_bytes() + b" ")
    collect(1)
    # Even a matching digest cannot admit a row that disagrees with its planned compiler fields.
    result.write_text(json.dumps({"unit": row | {"asset": "wrong"}}))
    record.write_text(json.dumps(json.loads(original) | {"result": hashlib.sha256(result.read_bytes()).hexdigest()}))
    collect(1)
    seal("worker", {"unit": row})
    (parts / "extra").mkdir()
    collect(1)
    (parts / "extra").rmdir()
    set_plan({"unit": unit}, {"empty": ["unit"], "worker": ["unit"]})
    seal("empty", {"unit": row})
    collect(1)
    set_plan({"unit": unit, "unassigned": unit}, {"empty": [], "worker": ["unit"]})
    seal("empty", {})
    seal("worker", {"unit": row})
    collect(1)

    def prerequisites(batch, code, expected=None):
        result = subprocess.run([exe, "prerequisite-results", plan, batch, parts], env=env, capture_output=True)
        assert result.returncode == code, (batch, result.stderr)
        if code:
            assert not result.stdout and result.stderr
        else:
            assert json.loads(result.stdout) == expected

    # An input directory for a worker contains only its producers, unlike the final collection.
    set_plan({"unit": unit}, {"worker": ["unit"], "consumer": []})
    workers = {"worker": {"keys": ["unit"], "inputs": []}, "consumer": {"keys": [], "inputs": ["worker"]}}
    (root / "workers.json").write_text(json.dumps(workers))
    (parts / "empty").rename(root / "unused")
    row["bytes"] = 10 ** 40
    row["compiler-field"] = ["preserved", 7]
    seal("worker", {"unit": row}, "2")
    prerequisites("consumer", 0, {"unit": row})
    prerequisites("worker", 1)
    prerequisites("unknown", 1)
    (parts / "worker").rename(root / "withheld")
    prerequisites("consumer", 1)
    parts.rmdir()
    prerequisites("worker", 0, {})
    parts.mkdir()
    (root / "withheld").rename(parts / "worker")
    original = record.read_bytes()
    record.write_text(json.dumps(json.loads(original) | {"attempt": 1}))
    prerequisites("consumer", 1)
    record.write_bytes(original)
    workers["consumer"]["inputs"].append("sibling")
    workers["sibling"] = {"keys": ["unit"], "inputs": []}
    (root / "workers.json").write_text(json.dumps(workers))
    seal("sibling", {"unit": row})
    prerequisites("consumer", 1)
    collect(1)
