"""Exercise the Omega receipt writer against a real timer and allocator."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

binary = Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as name:
    root = Path(name)
    plan = root / "plan.json"
    plan.write_bytes(b'{"compiler_dag":{"units":{}}}\n')
    origin_file = root / "origin.json"
    origin = dict(repository="example/host", sha="a" * 40, run=641, attempt=1,
                  plan=hashlib.sha256(plan.read_bytes()).hexdigest())
    origin_file.write_text(json.dumps(origin))
    timer = root / "timer"
    timer.write_text("6.5")
    limit = root / "limit"
    limit.write_text("6")
    destination = root / "usage.json"
    env = os.environ | dict(GITHUB_REPOSITORY=origin["repository"], GITHUB_SHA=origin["sha"],
                            GITHUB_RUN_ID="641", GITHUB_RUN_ATTEMPT="2",
                            OMEGA_PLAN_ARTIFACT="omega-consumer-plan-1")
    def invoke(settings, good, batch="0-1"):
        result = subprocess.run([binary, "charge", plan, batch, timer, limit, destination],
                                env=settings, capture_output=True)
        assert result.returncode == (0 if good else 2), result.stderr.decode()
        assert not result.stdout

    for current in (1, 2):
        invoke(env | {"GITHUB_RUN_ATTEMPT": str(current)}, True)
        receipt = dict(origin, attempt=current, plan_attempt=1, batch="0-1", limit=6, remaining=6)
        assert destination.read_bytes() == (json.dumps(receipt, sort_keys=True, separators=(",", ":")) + "\n").encode()

    for batch in ["audité-🕐", "job-\x7f", 'job-"\\']:
        invoke(env, True, batch)
        receipt = dict(origin, attempt=2, plan_attempt=1, batch=batch, limit=6, remaining=6)
        assert destination.read_bytes() == (json.dumps(receipt, sort_keys=True, separators=(",", ":")) + "\n").encode()

    original = destination.read_bytes()
    for key, bad in [("repository", "other/host"), ("sha", "c" * 40), ("plan", "0" * 64),
                     ("run", 642), ("attempt", 0), ("attempt", 3), ("extra", True)]:
        origin_file.write_text(json.dumps(origin | {key: bad}))
        invoke(env, False)
        assert destination.read_bytes() == original
    origin_file.write_text(json.dumps(origin))
    invoke(env | {"OMEGA_PLAN_ARTIFACT": "omega-consumer-plan-2"}, False)
    assert destination.read_bytes() == original
    timer.write_text("7")
    invoke(env, False)
    assert destination.read_bytes() == original
    timer.write_text("8999.75")
    limit.write_text("9000")
    invoke(env, True)
    assert json.loads(destination.read_bytes()) == dict(
        origin, attempt=2, plan_attempt=1, batch="0-1", limit=9000, remaining=8999)
    destination.unlink()

    # Simulate an independently versioned component failing its output contract.
    shim = root / "chrono-ci"
    shim.write_text("#!/bin/sh\nprintf '%s' \"$OMEGA_TEST_CHARGE\"\n")
    shim.chmod(0o755)
    for output in ['{"remaining":7,"limit":6}', '{"remaining":0,"limit":0}',
                   '{"remaining":0,"limit":9001}', '{"remaining":0}', '{}{}',
                   '{"remaining":5,"remaining":0,"limit":6}']:
        invoke(env | {"PATH": str(root) + os.pathsep + env["PATH"], "OMEGA_TEST_CHARGE": output}, False)
        assert not destination.exists()
