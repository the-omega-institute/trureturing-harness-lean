"""Exercise fresh worker uploads with the pinned native Cache provider."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    binary = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        produced = root / "produced"
        produced.mkdir()
        output = root / "action-output"
        env = os.environ | {
            "OMEGA_AUDIT_CACHE": str(root), "GITHUB_OUTPUT": str(output),
            "GITHUB_EVENT_NAME": "push", "GITHUB_REF_PROTECTED": "true",
            "GITHUB_REF_TYPE": "branch", "GITHUB_REF_NAME": "integration-检验",
            "GITHUB_SHA": "a" * 40, "GITHUB_REPOSITORY_ID": "11",
            "GITHUB_RUN_ID": "23", "GITHUB_RUN_ATTEMPT": "2",
        }

        def run(expected, **overrides):
            result = subprocess.run([binary, "prepare-audit-upload"], env=env | overrides,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            assert result.returncode == expected, result
            assert not result.stdout, result

        run(0)
        assert not output.exists()
        data = b'{"record":2}'
        overlay = "compiler-" + hashlib.sha256(data).hexdigest() + ".json"
        (root / overlay).write_bytes(data)
        name = "0" * 64 + ".json"
        (produced / name).write_bytes(b"fresh")
        (root / "restored").mkdir()
        (root / "restored" / ("f" * 64 + ".json")).write_bytes(b"old")
        for key, value in [("GITHUB_EVENT_NAME", "pull_request"),
                           ("GITHUB_REF_PROTECTED", "false"), ("GITHUB_REF_TYPE", "tag"),
                           ("GITHUB_REF_NAME", "feature/test")]:
            run(0, **{key: value})
            assert not output.exists()
        output.write_text("earlier=record\n")
        run(0)
        previous, path = output.read_text().splitlines()
        assert previous == "earlier=record" and path.startswith("path=")
        stage = Path(path.removeprefix("path="))
        assert {p.name for p in stage.iterdir()} == {name, overlay, "producer.json"}
        assert (stage / name).read_bytes() == b"fresh" and (stage / overlay).read_bytes() == data
        expected = dict(repository_id=11, run_id=23, attempt=2, sha="a" * 40, branch="integration-检验")
        assert (stage / "producer.json").read_bytes() == json.dumps(expected).encode()
        saved = output.read_bytes()
        (root / overlay).write_bytes(b"wrong address")
        run(1)
        (root / overlay).unlink()
        (produced / "unexpected.json").touch()
        run(1)
        (produced / "unexpected.json").unlink()
        (produced / name).unlink()
        (produced / name).symlink_to(output)
        run(1)
        assert output.read_bytes() == saved and list(root.glob("upload-*")) == [stage]


if __name__ == "__main__":
    main()
