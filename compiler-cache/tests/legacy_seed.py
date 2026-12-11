"""Compare the pre-runtime and runtime-bound legacy address formats and reject incomplete inventories."""
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


# Shared with the native seed layout decision test.
SEED_LAYOUT_CASES = '[[[["D5.A","Reg.Ω"]],true],[[["0"],["1"],["2"],["3"],["4"],["5"],["6"],["7"],["8"]],false],[[["A","B","C","D","E"]],false]]'


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def record(groups, binding):
    layout = {digest(groups): groups}
    return {
        "state": "complete", "binding": binding,
        "owner": {"commit": "a" * 40, "ref": "refs/heads/dev", "run": "23", "attempt": "4"},
        "layout": layout, "entries": {digest(groups): "b" * 64},
        "required": {digest(groups): ["lib/lean/A.olean"]},
        "sources": {name: "c" * 64 for shard in groups for name in shard},
        "fingerprints": {digest(groups): "d" * 64},
    }


def exercise(command):
    with tempfile.TemporaryDirectory() as directory:
        file = Path(directory, "index.json")

        def run(data, key=None):
            file.write_bytes(data if isinstance(data, bytes) else json.dumps(data).encode())
            proc = subprocess.run([*command, file], capture_output=True)
            assert proc.returncode == (0 if key else 1), (proc.args, proc.stdout, proc.stderr)
            assert proc.stdout == ((key + "\n").encode() if key else b"")

        layouts = json.loads(SEED_LAYOUT_CASES)
        base = record(layouts[0][0], {})
        run(base, "lean-shard-index-v1-" + digest({}) + "-snapshot-23-4")
        domain = {"schema": "lean-actions-shards-v1", "mathlib": "a" * 40,
                  "os": "linux", "arch": "arm64", "runtime": "b" * 64}
        v2 = copy.deepcopy(base)
        v2["binding"] = {**domain, "config": "c" * 64, "execution": "d" * 64}
        before = {k: v for k, v in v2["binding"].items() if k != "runtime"}
        run(v2, "lean-shard-index-v2-" + digest(domain) + "-snapshot-" + digest(before) + "-23-4")

        group, = base["layout"]
        for field, value in [
            ("required", {}), ("required", {"report": ["R"]}),
            ("required", {group: ["../lib"]}), ("required", {group: ["lib/a", "lib/a"]}),
            ("owner", dict(base["owner"], run="01")), ("owner", dict(base["owner"], ref="refs/pull/2/merge")),
            ("owner", dict(base["owner"], attempt="0")), ("state", "resume"),
            ("sources", {}), ("fingerprints", {}), ("entries", {group: "B" * 64}),
            ("layout", {group: [["A"]]}), ("binding", {"runtime": "r"}),
        ]:
            run(base | {field: value})
        with_extras = copy.deepcopy(base)
        with_extras["entries"]["extras"] = "e" * 64
        with_extras["fingerprints"]["extras"] = "f" * 64
        run(with_extras, "lean-shard-index-v1-" + digest({}) + "-snapshot-23-4")
        run(with_extras | {"required": {"extras": ["staged"]}})
        run(record([["A"], ["A"]], {}))
        for layout, accepted in layouts[1:]:
            assert not accepted
            run(record(layout, {}))
        run(b'{"owner":{},"owner":{}}')
        run(json.dumps(base).replace('"binding": {}', '"binding": {"x":1,"x":2}').encode())
        run(b' ' * (32 * 1024 * 1024 + 1))


if __name__ == "__main__":
    exercise(sys.argv[1:])
