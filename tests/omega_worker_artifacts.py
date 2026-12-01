"""Exercise Actions output against the installed Chrono dependency query."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

exe = Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    path = root / "workers.json"
    plan = root / "plan.json"
    path.write_text(json.dumps({
        "future": {"wave": 1, "inputs": ["selected"]},
        "z": {"wave": 0, "inputs": []},
        "selected": {"wave": 0, "deferred": True, "audit_stage": 1, "inputs": ["z", "a"]},
        "a": {"wave": 0, "audit_stage": 2, "inputs": ["z"]},
    }))
    def run(batch):
        return subprocess.run([exe, "worker-artifact-inputs", plan, batch],
                              cwd=root, capture_output=True, text=True)
    for batch, expected in (
        ("selected", ["suffix={z,a}", "usage-suffix={z,a}", "usage-needed=true", "receipts-needed=true"]),
        ("z", ["suffix=", "usage-suffix=", "usage-needed=true", "receipts-needed=true"]),
        ("future", ["suffix=selected", "usage-suffix={z,selected,a}", "usage-needed=false", "receipts-needed=false"]),
    ):
        result = run(batch)
        assert result.returncode == 0 and result.stdout.splitlines() == expected, result
    missing = run("unknown")
    assert missing.returncode == 1 and not missing.stdout, missing
    path.write_text("{}garbage")
    malformed = run("z")
    assert malformed.returncode == 1 and not malformed.stdout, malformed
