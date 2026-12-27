"""Exercise the native plan-to-profile entry and its refusal behavior."""
import json
import os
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
        "empty": {"kind":"audit", "module":"D5.Link", "backend":"product"},
        "incomplete": {"kind":"audit", "module":"D5.Bad", "backend":"product", "comparisons":["hosted"]},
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
    empty = run([["compile", "empty"]])
    assert empty.returncode == 0 and json.loads(empty.stdout) == [{"load":0, "audit_stage":0, "tail_weight":0}], empty
    missing_owners = run([["incomplete"]])
    assert missing_owners.returncode == 2 and not missing_owners.stdout and "missing owners" in missing_owners.stderr, missing_owners
    rejected = run([["base"], ["missing"]])
    assert rejected.returncode == 2 and not rejected.stdout and "unknown unit missing" in rejected.stderr, rejected

    def allocate(waves, remaining):
        return subprocess.run([exe, "allocate", plan, str(remaining)], input=json.dumps(waves),
                              text=True, capture_output=True)

    # The pinned allocator computes costs; the adapter retains the Omega identity and key order.
    waves = [[["compile"]], [], [["hosted"], ["paired"]]]
    scheduled = allocate(waves, 601.5)
    assert scheduled.returncode == 0, scheduled.stderr
    assignments = json.loads(scheduled.stdout)
    assert list(assignments) == ["0-0", "2-0", "2-1"], assignments
    assert assignments == {
        "0-0": {"wave": 0, "keys": ["compile"], "seconds": 3},
        "2-0": {"wave": 2, "keys": ["hosted"], "seconds": 439, "audit_stage": 1},
        "2-1": {"wave": 2, "keys": ["paired"], "seconds": 159},
    }, assignments
    # A strict-only batch has no hosted cost. It takes its share after every independent peer
    # has returned its unused time, so the large hosted batch moves ahead of it.
    strict = [f"strict{i}" for i in range(121)]
    units.update({key: audit(f"D5.S{i}", [f"Q{i}"], backends=["strict"]) | {"deps": []}
                  for i, key in enumerate(strict)})
    for key in ("compile", "hosted", "paired", "reg", "d5", "single", "border", "p16"):
        units[key]["deps"] = []
    plan.write_text(json.dumps({"compiler_dag": {"units": units}}))
    peers = [["reg", "d5"], ["border", "p16"], ["hosted"], ["paired"]]

    def phases(groups):
        reply = allocate([[], [], groups], 600)
        assert reply.returncode == 0, reply.stderr
        rows = json.loads(reply.stdout)
        assert [row["keys"] for row in rows.values()] == groups, rows
        assert sum(row["seconds"] for row in rows.values()) == 600, rows
        return [3 if row.get("deferred") else row.get("audit_stage", 0) for row in rows.values()]

    assert phases(peers) == [3, 2, 1, 0], phases(peers)
    pair = [strict[:61], strict[61:]]
    assert phases(peers + pair) == [3, 1, 1, 0, 2, 2], phases(peers + pair)
    # Shorter strict batches leave the hosted order alone, and so does a same-wave dependency.
    short = [strict[:59], strict[59:117]]
    assert phases(peers + short) == [3, 2, 1, 0, 2, 0], phases(peers + short)
    units["p16"]["deps"] = ["hosted"]
    plan.write_text(json.dumps({"compiler_dag": {"units": units}}))
    # "reg" and "d5" hold the tail. "hosted" now feeds a peer, so it keeps stage one.
    big = [["reg", "d5"], ["border", "p16"], ["hosted"]] + pair
    assert phases(big) == [3, 2, 1, 2, 2], phases(big)

    empty = allocate([[], [], []], 0.5)
    assert empty.returncode == 0 and json.loads(empty.stdout) == {}, empty
    for rejected in (allocate(waves, 0.5), allocate(waves, 7201), allocate([], -0.0),
                     allocate([], "NaN"), allocate([[], [], [["missing"]]], 600)):
        assert rejected.returncode == 2 and not rejected.stdout, rejected

    # The allocator's stdout is a process boundary. Reject a complete, invalid reply
    # before emitting any of the plan, even when the allocator itself exits successfully.
    bad_scheduler = Path(folder) / "chrono-ci"
    bad_scheduler.write_text("#!/bin/sh\ncat >/dev/null\nprintf '%s' \"$ALLOCATOR_REPLY\"\n")
    bad_scheduler.chmod(0o755)
    one = '{"seconds":1,"stage":0,"deferred":false}'
    tail = '{"seconds":1,"stage":0,"deferred":true}'
    malformed = [
        '{"0-0":%s,"0-0":%s,"0-1":%s}' % (one, one, one),
        '{"0-0":%s}' % one,
        '{"0-0":%s,"0-1":%s,"other":%s}' % (one, one, one),
        '{"0-0":%s,"0-1":%s}' % (tail, tail),
        '{"0-0":%s,"0-1":%s}' % (one, one.replace('"seconds":1','"seconds":0')),
        '{"0-0":%s,"0-1":%s}' % (one, one.replace('"seconds":1','"seconds":3')),
        '{"0-0":%s,"0-1":%s}' % (one, one.replace('"stage":0','"stage":1')),
    ]
    for reply, budget in [(value, 2) for value in malformed] + [('{"0-0":%s,"0-1":%s}' % (one,one), 3)]:
        result = subprocess.run([exe, "allocate", plan, str(budget)], input='[[["compile"],["empty"]]]',
                                text=True, capture_output=True,
                                env=os.environ | {"PATH":folder+os.pathsep+os.environ["PATH"], "ALLOCATOR_REPLY":reply})
        assert result.returncode == 2 and not result.stdout, (reply, result)
