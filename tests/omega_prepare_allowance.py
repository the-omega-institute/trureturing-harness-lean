"""Run the stage replay with the released weighted allocator on PATH."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

binary = Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as temp:
    root = Path(temp)
    usage = root / "usage"
    workers = {
        "A": {"wave": 0, "seconds": 2}, "B": {"wave": 0, "seconds": 4},
        "T": {"wave": 0, "seconds": 3, "deferred": True},
        "X": {"wave": 1, "seconds": 3}, "Y": {"wave": 1, "seconds": 2, "audit_stage": 1},
    }
    plan = root / "plan.json"
    plan.write_text("{}\n")
    (root / "workers.json").write_text(json.dumps(workers))
    origin = dict(repository="example/host", sha="a"*40, run=641, attempt=1,
                  plan=hashlib.sha256(plan.read_bytes()).hexdigest())
    (root / "origin.json").write_text(json.dumps(origin))
    env = os.environ | dict(GITHUB_SHA=origin["sha"], GITHUB_REPOSITORY=origin["repository"],
                            GITHUB_RUN_ID="641", GITHUB_RUN_ATTEMPT="2",
                            OMEGA_PLAN_ARTIFACT="omega-consumer-plan-1")
    def expect(batch, allowance, settings=env, diagnostic=None):
        result = subprocess.run([binary,"prepare-allowance",plan,batch,usage],env=settings,capture_output=True)
        if allowance is None:
            assert result.returncode==2 and not result.stdout, (result.returncode,result.stdout,result.stderr)
            if diagnostic:
                assert diagnostic in result.stderr.decode(),result.stderr
        else:
            assert result.returncode==0 and result.stdout==f"{allowance}\n".encode(),result.stderr

    def charge(batch, limit, left, **changes):
        folder=usage/batch
        folder.mkdir(exist_ok=True,parents=True)
        receipt=dict(origin, attempt=2, plan_attempt=1, batch=batch, limit=limit, remaining=left)
        (folder/"usage.json").write_text(json.dumps(receipt|changes))

    expect("A",3); expect("B",6)
    expect("T",None)
    charge("A",3,1); charge("B",6,2)
    expect("T",8)
    charge("T",8,3)
    expect("X",1)
    charge("X",1,1)
    expect("Y",3)
    def final_balance(expected):
        result = subprocess.run(
            [binary, "final-balance", plan, usage], env=env, capture_output=True
        )
        if expected is None:
            assert result.returncode == 2 and not result.stdout, result
        else:
            assert result.returncode == 0 and result.stdout == f"{expected}\n".encode(), result

    final_balance(None)  # The last worker has yet to submit its charge.
    charge("Y", 3, 0)
    final_balance(0)
    charge("Y", 3, 2)
    final_balance(2)
    charge("Y", 3, 2, run=642)
    final_balance(None)
    charge("Y", 4, 2)
    final_balance(None)
    (usage / "Y" / "usage.json").unlink()
    for change in [dict(attempt=3), dict(attempt=0), dict(run=642), dict(sha="b"*40),
                   dict(plan="0"*64), dict(plan_attempt=2), dict(extra=True), dict(remaining=7)]:
        charge("B",6,2,**change)
        expect("Y",None)
    charge("B",6,2)
    expect("Y",None,env|{"OMEGA_PLAN_ARTIFACT":"omega-consumer-plan-2"})
    charge("foreign",1,1);expect("Y",None)
    (usage/"foreign/usage.json").unlink()
    (usage/"X/usage.json").unlink()
    (usage/"unrelated.txt").write_text("ignored by the usage-directory layout")
    charge("T",8,1)
    expect("X",None, diagnostic="exhausted")  # One second cannot supply both reserved positive shares.
    (usage/"T/usage.json").unlink()
    expect("Y",None)

    usage = root / "full-usage"
    (root / "workers.json").write_text(json.dumps({"A": {"wave": 0, "seconds": 9000}}))
    expect("A", 9000)
    charge("A", 9000, 8500)
    final_balance(8500)
    (root / "workers.json").write_text(json.dumps({"A": {"wave": 0, "seconds": 9001}}))
    expect("A", None, diagnostic="invalid Omega plan compute allowance")
