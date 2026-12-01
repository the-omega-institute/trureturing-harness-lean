"""Exercise the native plan-to-profile entry and its refusal behavior."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

exe = Path(sys.argv[1]).resolve()


def audit(module, owners, *, basis=(), backends=("hosted",), basis_only=False):
    return dict(kind="audit", module=module, basis=basis, owners=owners,
                comparisons=backends, basis_only=basis_only)


with tempfile.TemporaryDirectory() as folder:
    plan = Path(folder) / "plan.json"
    hosted = [f"Owner{i}" for i in range(82)]
    basis = [f"Basis{i}" for i in range(32)]
    paired = [f"Paired{i}" for i in range(27)]
    units = {
        "compile": {"kind": "compile"},
        "hosted": audit("Hosted", hosted + hosted, basis=basis),
        "paired": audit("Paired", paired, backends=["strict", "hosted"]),
        "base": audit("Core", [], basis_only=True),
        "same": audit("Other", ["Owner"], basis=["Core"]),
        "order1": audit("A", ["Owner"], basis=["A", "B"]),
        "order2": audit("B", ["Owner"], basis=["B", "A"]),
    }
    plan.write_text(json.dumps({"compiler_dag": {"units": units}}))

    def run(keys):
        return subprocess.run([exe, plan], input=json.dumps(keys), text=True, capture_output=True)

    batches = [[], ["compile"], ["hosted"], ["paired"], ["hosted", "paired"],
               ["base", "same"], ["order1", "order2"]]
    result = run(batches)
    assert result.returncode == 0, result.stderr
    actual = [(row["load"], row["audit_stage"]) for row in json.loads(result.stdout)]
    assert actual == [(0, 0), (0, 0), (228, 1), (81, 0), (282, 2), (4, 0), (9, 0)], actual
    rejected = run([["base"], ["missing"]])
    assert rejected.returncode == 2 and not rejected.stdout and "unknown unit missing" in rejected.stderr, rejected
