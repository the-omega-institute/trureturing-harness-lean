"""Exercise the native plan-to-profile entry and its refusal behavior."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

exe = Path(sys.argv[1]).resolve()


def audit(module, owners, *, basis=(), backends=("hosted",), basis_only=False):
    return dict(kind="audit", backend="both", module=module, basis=basis, owners=owners,
                comparisons=backends, basis_only=basis_only)


with tempfile.TemporaryDirectory() as folder:
    plan = Path(folder) / "plan.json"
    hosted = [f"Owner{i}" for i in range(82)]
    basis = [f"Basis{i}" for i in range(32)]
    paired = [f"Paired{i}" for i in range(27)]
    units = {
        "reg": audit("Reg.Example", [f"R{i}" for i in range(65)], backends=["strict","hosted"]),
        "d5": audit("D5.Example", [f"D{i}" for i in range(65)], backends=["strict","hosted"]),
        "single": audit("Single", [f"S{i}" for i in range(45)], backends=["strict","hosted"]),
        "border": audit("Border", [f"T{i}" for i in range(89)], basis=["X"]),
        "p15": audit("P15", [f"P{i}" for i in range(15)], backends=["strict","hosted"]),
        "p16": audit("P16", [f"P{i}" for i in range(16)], backends=["strict","hosted"]),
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
    cases = run([["reg","d5"], ["single"], ["border","p15"], ["border","p16"]])
    assert cases.returncode == 0, cases.stderr
    rows = json.loads(cases.stdout)
    assert [row["audit_stage"] for row in rows] == [2,1,1,2], rows
    assert [row["tail_weight"] for row in rows] == [392,0,0,0], rows
    rejected = run([["base"], ["missing"]])
    assert rejected.returncode == 2 and not rejected.stdout and "unknown unit missing" in rejected.stderr, rejected
