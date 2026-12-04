"""Compare the public planner rows with Python's established JSON and hash format."""
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import unittest

BINARY = Path(sys.argv.pop(1)).resolve()
TOOLCHAIN = "leanprover/lean4:v4.35.0"
MODULE = "D5.Δ𐀀"
SOURCE = "D5/Δ𐀀.lean"
HASH = hashlib.sha256(b"source input").hexdigest()


def run(toolchain, rows, *extra):
    return subprocess.run([BINARY, "plan-unit-rows", *extra], capture_output=True,
                          input=json.dumps({"toolchain": toolchain, "units": rows}).encode())


def expected(toolchain, source, digest, identity):
    frame = ["lean-compiler-unit-v3", toolchain, [[source, digest]], identity]
    key = hashlib.sha256(json.dumps(frame, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    asset = f"compiler-unit-{key}.tar.gz"
    return dict(key=asset, asset=asset, fingerprint=key, members=[identity[2]], artifact_kind="compiler")


class UnitRows(unittest.TestCase):
    def test_matches_complete_rows_and_order(self):
        context = ["audit", "both", MODULE, "hash", {"z": [1, True], "a": "Σ", "tiny": 1e-07}]
        rows = [[SOURCE, HASH, context],
                ["Reg/Pure.lean", HASH, ["compile", "strict", "Reg.Pure", None, {}]]]
        for toolchain in (TOOLCHAIN, TOOLCHAIN + "-2"):
            result = run(toolchain, rows)
            self.assertEqual(result.returncode, 0, result.stderr)
            want = [expected(toolchain, *row) for row in rows]
            self.assertEqual(json.loads(result.stdout), want)
            self.assertEqual(list(json.loads(result.stdout)[0]), list(want[0]))
        reordered = copy.deepcopy(rows)
        reordered[0][2][-1] = dict(reversed(list(context[-1].items())))
        self.assertEqual(run(TOOLCHAIN, rows).stdout, run(TOOLCHAIN, reordered).stdout)
        self.assertEqual(json.loads(run(TOOLCHAIN, []).stdout), [])

    def test_invalid_late_unit_emits_no_partial_plan(self):
        item = [SOURCE, HASH, ["compile", "product", MODULE, None, {}]]
        for bad in ([SOURCE, "x" * 64, item[2]], [SOURCE, HASH, []],
                    [SOURCE, HASH, ["compile", "product", None, None, {}]]):
            result = run(TOOLCHAIN, [item, bad])
            self.assertEqual(result.returncode, 1)
            self.assertEqual(result.stdout, b"")
        self.assertEqual(run(TOOLCHAIN, [], "unknown").returncode, 2)


if __name__ == "__main__":
    unittest.main()
