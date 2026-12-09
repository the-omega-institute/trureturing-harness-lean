"""Produce a small index in the original Actions wire format for the Rust package test."""
import json
from pathlib import Path
import sys

package, root, destination = map(Path, sys.argv[1:])
sys.path.insert(0, str(package / "lib/checkpoint/tools/scripts/worktree"))
from lean_actions_shards import binding, current_owner, digest

group = [["D5.Example"]]
key = digest(group)
record = {
    "binding": binding(root, "complete"),
    "owner": current_owner(root),
    "state": "complete",
    "layout": {key: group},
    "entries": {key: "b" * 64, "extras": "c" * 64, "report": "d" * 64},
    "sources": {"D5.Example": "e" * 64},
    "fingerprints": {key: "f" * 64, "extras": "1" * 64, "report": "2" * 64},
    "required": {key: ["lib/lean/D5/Example.olean"]},
}
destination.write_text(json.dumps(record), encoding="utf-8")
