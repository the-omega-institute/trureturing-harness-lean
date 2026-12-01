"""Exercise the installed first-wave planner against the checkout, run and Lean inputs."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

executable = Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    subprocess.run(["git", "init", "-q"], cwd=root, check=True)
    subprocess.run(["git", "-c", "user.name=CI", "-c", "user.email=ci@example.invalid",
                    "commit", "-q", "--allow-empty", "-m", "plan source"], cwd=root, check=True)
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    environment = os.environ | dict(GITHUB_REPOSITORY="org/repo", GITHUB_SHA=head,
                                    GITHUB_RUN_ID="12", GITHUB_RUN_ATTEMPT="2",
                                    OMEGA_PLAN_ARTIFACT="omega-consumer-plan-1")
    plan = root / "plan.json"
    assignments = root / "workers.json"
    origin_file = root / "origin.json"
    batches = {"later": {"wave": 1}, "0-2": {"wave": 0, "deferred": True},
               "0-1": {"wave": 0, "keys": ["skip", "product"]}, "0-0": {"wave": 0, "keys": ["skip"]}}
    assignments.write_text(json.dumps(batches))
    product = {"module": "Reg.X_y.Z9'", "kind": "compile", "backend": "product", "source": "Reg/X_y/Z9'.lean"}
    def bind(unit, sha=head):
        units = {"product": unit, "skip": {"module": "D5.A", "kind": "audit"}}
        plan.write_text(json.dumps({"compiler_dag": {"units": units}}))
        origin_file.write_text(json.dumps(dict(repository="org/repo", sha=sha, run=12, attempt=1,
                                               plan=hashlib.sha256(plan.read_bytes()).hexdigest())))
    def run(code=0, **overrides):
        proc = subprocess.run([executable, "split-current-products", plan], cwd=root,
                              env=environment | overrides, capture_output=True)
        assert proc.returncode == code, (proc.returncode, proc.stderr)
        if code:
            assert not proc.stdout
        return proc.stdout

    bind(product)
    expected = (b'wave0-independent={"peers":{"include":[{"batch":"0-0"}]},"tail":""}\n'
                b'wave0-products={"peers":{"include":[{"batch":"0-1"}]},"tail":""}\n'
                b'wave0-tail={"peers":{"include":[]},"tail":"0-2"}\n')
    assert run() == expected
    run(1, OMEGA_PLAN_ARTIFACT="omega-consumer-plan-2")
    bind(product, sha="0" * 40)
    run(1, GITHUB_SHA="0" * 40)
    for changes in (dict(module="D5.9bad", source="D5/9bad.lean"), dict(source="Reg/elsewhere.lean")):
        bind(product | changes)
        run(1)
    for changes in (dict(facet="ir"), dict(backend="strict"), dict(module="OmegaMath.X")):
        bind(product | changes)
        rows = run().decode().splitlines()
        assert rows[1] == "wave0-products=" and '"0-1"' in rows[0]
    bind(product)
    assignments.write_text(json.dumps({"0-0": {"wave": 0, "keys": ["product", "absent"]}}))
    run(1)
    assignments.write_text("{}")
    assert run() == b"wave0-independent=\nwave0-products=\nwave0-tail=\n"
