"""Compare the installed CLI's transaction and receipts against a historical producer."""
import json
from pathlib import Path
import shutil
import subprocess
import sys

package, root = map(Path, sys.argv[1:])
scripts = package / "lib/checkpoint/tools/scripts/worktree"
sys.path.insert(0, str(scripts))
import lean_actions_shards as shards

group = [["D5.Example"]]
key = shards.digest(group)
relative = "lib/lean/D5/Example.olean"
source = root / "input" / relative
source.parent.mkdir(parents=True)
source.write_bytes(b"compiled-module")
wanted = shards.write_payload(root, root / "input", [relative])
unknown = "0" * 64
index = root / "index.json"
remote = root / shards.transport_payload(wanted)
archive = remote.read_bytes()
build = root / ".lake/build"
marker = root / shards.RESUME_RECORD
binding = shards.binding(root, "complete")
owner = shards.current_owner(root)
record = {"state": "complete", "binding": binding, "owner": owner, "layout": {key: group},
          "entries": {key: wanted}, "fingerprints": {key: "d" * 64}, "sources": {"D5.Example": "e" * 64},
          "required": {key: [relative]}}
old = ["python3", "-B", str(scripts / "lean_actions_shards.py"), "install", "--state"]
new = [str(package / "bin/trureturing-compiler-cache"), "actions-shard-install", str(root)]


def invoke(argv, state, args, expected, artifact, destination, retained=None):
    result = subprocess.run(argv + [state, "--index", str(index), *args],
                            cwd=root, capture_output=True)
    assert result.returncode == expected, (result.stdout, result.stderr)
    installed = destination / relative
    assert (installed.read_bytes() if installed.exists() else None) == artifact
    if retained is not None:
        assert (destination / "retained").read_bytes() == retained
    if expected:
        return None
    return json.loads(result.stdout.splitlines()[-1])


for case in ("complete", "missing-required", "partial", "incomplete", "required-path",
             "existing", "preparation", "bad-preparation", "empty", "resume", "resume-missing"):
    outputs = []
    for command in (old, new):
        state = "resume" if case.startswith("resume") else "complete"
        args, exit_code, artifact, retained = [], 0, source.read_bytes(), None
        data = record | {"state": state, "binding": shards.binding(root, state)}
        if state == "resume":
            data["required"] = {}
        destination = build
        if case in {"missing-required", "partial"}:
            data |= {"entries": record["entries"] | {"extras": unknown},
                     "fingerprints": record["fingerprints"] | {"extras": "f" * 64}}
            if case == "missing-required":
                args.append("--require-complete")
                artifact = None
        if case in {"incomplete", "resume-missing"}:
            remote.write_bytes(b"incomplete")
            artifact = None
        if case == "required-path":
            data["required"] = {key: [relative, "lib/other.olean"]}
            exit_code, artifact = 1, None
        if case in {"existing", "resume"}:
            build.mkdir(parents=True)
            retained = b"local compiler data"
            (build / "retained").write_bytes(retained)
            if case == "existing":
                exit_code, artifact = 1, None
            else:
                (build / relative).parent.mkdir(parents=True)
                (build / relative).write_bytes(b"previous")
        if "preparation" in case:
            preparation = root / "preparation"
            (preparation / "native").mkdir(parents=True)
            (preparation / "shards").mkdir()
            remote.unlink()
            (preparation / "shards" / remote.name).write_bytes(archive if case == "preparation" else b"broken")
            args += ["--preparation", str(preparation), "--require-complete"]
            destination = preparation / "native/.lake/build"
            if case == "bad-preparation":
                exit_code, artifact = 1, None
        if case == "empty":
            (root / "empty").write_bytes(b"")
            args += ["--targets-file", str(root / "empty")]
            artifact = None
        if state == "resume":
            marker.parent.mkdir(parents=True, exist_ok=True)
            marker.write_text("stale")
        index.write_text(json.dumps(data))
        outputs.append(invoke(command, state, args, exit_code, artifact, destination, retained))
        if state == "resume":
            if case == "resume":
                assert json.loads(marker.read_bytes()) == {"binding": data["binding"], "owner": owner}
            else:
                assert not marker.exists()
        if build.exists():
            shutil.rmtree(build)
        if "preparation" in case:
            shutil.rmtree(root / "preparation")
        remote.write_bytes(archive)
    assert outputs[0] == outputs[1], (case, outputs)
