"""Run the Omega collector with current, repeated and previous-attempt worker records."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    cli = Path(sys.argv[1]).resolve()
    identity = dict(repository_id=7, run_id=5, attempt=2, sha="b" * 40, branch="dev")
    name = "1" * 64 + ".json"
    peer = "2" * 64 + ".json"
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        parts = root / "parts"
        output = root / "output"
        env = os.environ | dict(GITHUB_REPOSITORY_ID="7", GITHUB_RUN_ID="5", GITHUB_RUN_ATTEMPT="2",
                                GITHUB_SHA=identity["sha"], GITHUB_REF_NAME="dev", GITHUB_REF_TYPE="branch",
                                GITHUB_REF_PROTECTED="true", GITHUB_EVENT_NAME="push", GITHUB_OUTPUT=str(output))

        def part(worker, producer, files):
            path = parts / worker / "audit"
            path.mkdir(parents=True, exist_ok=True)
            (path / "producer.json").write_text(json.dumps(producer))
            for key, content in files.items():
                (path / key).write_bytes(content)

        def run(expected):
            proc = subprocess.run([cli, "collect-audit-upload", parts], env=env, capture_output=True)
            assert proc.returncode == expected, proc
            return output.read_text().splitlines() if output.exists() else []

        assert run(0) == []
        part("old", identity | {"attempt": 1}, {peer: b"old"})
        assert run(0) == []
        part("a", identity, {name: b"first", peer: b"keeper"})
        part("b", identity, {name: b"other"})
        part("c", identity, {name: b"first"})
        line, = run(0)
        assert line.startswith("path=")
        stage = Path(line[5:])
        assert stage.parent == root and {f.name for f in stage.iterdir()} == {"producer.json", peer}
        assert (stage / peer).read_bytes() == b"keeper"
        assert json.loads((stage / "producer.json").read_bytes()) == identity
        for other in [identity | {"attempt": 3}, identity | {"run_id": 1}, identity | {"sha": "a" * 40}]:
            part("old", other, {})
            assert run(1) == [line]
        assert list(root.glob("upload-*")) == [stage]


if __name__ == "__main__":
    main()
