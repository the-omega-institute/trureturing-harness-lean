"""Restore retained records from verified action archives through the published CI and Cache components."""
import hashlib
import io
import json
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile


def main():
    cli = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        fixtures = root / "responses"
        fixtures.mkdir()
        def write(path, content):
            filename = hashlib.sha256(path.encode()).hexdigest()
            (fixtures / filename).write_bytes(content if isinstance(content, bytes) else json.dumps(content).encode())
        gh = root / "gh"
        gh.write_text("#!" + sys.executable + '\nimport os,sys,hashlib,pathlib\n'
                      'assert sys.argv[1]=="api"\nname=hashlib.sha256(sys.argv[2].encode()).hexdigest()\n'
                      'sys.stdout.buffer.write((pathlib.Path(os.environ["ACTION_FIXTURES"])/name).read_bytes())\n')
        gh.chmod(0o755)
        prefix = "repos/example/project/"
        sha = "f" * 40
        write(prefix + "branches/dev", {"name":"dev","protected":True,"commit":{"sha":sha}})
        shared, other = "1" * 64 + ".json", "2" * 64 + ".json"
        overlay = b"current compiler index"
        overlay_name = "compiler-" + hashlib.sha256(overlay).hexdigest() + ".json"
        artifacts = []
        # The unique "other" record occurs after twelve fresher publications.
        batches = [(number, {shared:b"first"}) for number in range(18, 3, -1)]
        batches.extend([(3, {shared:b"first", overlay_name:overlay}),
                        (2, {shared:b"other", other:b"keep"}),
                        (1, {shared:b"first"})])
        for number, contents in batches:
            producer = dict(repository_id=15, run_id=number, attempt=1, sha=sha, branch="dev")
            output = io.BytesIO()
            with zipfile.ZipFile(output, "w", zipfile.ZIP_DEFLATED) as archive:
                archive.writestr("producer.json", json.dumps(producer))
                for name, body in contents.items():
                    archive.writestr(name,body)
            data = output.getvalue()
            source = dict(id=number, repository_id=15, head_repository_id=15, head_sha=sha, head_branch="dev")
            artifacts.append(dict(id=100+number, digest="sha256:"+hashlib.sha256(data).hexdigest(),
                                  name="omega-audit-results-v1", expired=False, size_in_bytes=len(data),
                                  workflow_run=source))
            run = dict(id=number, repository={"id":15}, head_repository={"id":15}, head_sha=sha,
                       head_branch="dev", event="push", path=".github/workflows/ci-current.yml",
                       status="completed", conclusion="success", run_attempt=1)
            write(prefix+f"actions/runs/{number}",run)
            job = dict(name="omega-consumer",run_id=number,run_attempt=1,head_sha=sha,
                       status="completed",conclusion="success",
                       steps=[{"name":"Upload fresh Omega audit records","conclusion":"success"}])
            write(prefix+f"actions/runs/{number}/attempts/1/jobs?per_page=100",{"jobs":[job]})
            write(prefix+f"actions/artifacts/{100+number}/zip",data)
        write(prefix+"actions/artifacts?name=omega-audit-results-v1&per_page=100",{"artifacts":artifacts})
        def restore(directory):
            dest = root / directory
            dest.mkdir()
            result = subprocess.run(
                [cli, "restore-audit-cache"], cwd=root, capture_output=True,
                env=os.environ | dict(
                    GITHUB_REPOSITORY="example/project", GITHUB_REPOSITORY_ID="15",
                    GITHUB_REF_NAME="dev", GITHUB_BASE_REF="", OMEGA_AUDIT_CACHE=str(dest),
                    PATH=str(root) + os.pathsep + os.environ["PATH"], ACTION_FIXTURES=str(fixtures),
                ),
            )
            return dest, result

        def check_legacy(dest, result):
            assert result.returncode == 0, result.stderr
            assert "1 records, 0 conflicting keys" in result.stdout.decode()
            assert {p.name for p in (dest / "restored").iterdir()} == {shared}
            assert (dest / "restored" / shared).read_bytes() == b"first"
            assert not list((dest / "overlay-indexes").iterdir())

        dest, result = restore("audit")
        if sys.argv[2:] == ["--legacy-window"]:
            check_legacy(dest, result)
            return
        assert result.returncode == 0, result.stderr
        assert "2 records, 1 conflicting keys" in result.stdout.decode()
        assert {p.name for p in (dest / "restored").iterdir()} == {other}
        assert (dest / "restored" / other).read_bytes() == b"keep"
        assert {p.name for p in (dest / "overlay-indexes").iterdir()} == {"000000-" + overlay_name}
        assert (dest / "overlay-indexes" / ("000000-" + overlay_name)).read_bytes() == overlay

        provider = shutil.which("chrono-ci")
        assert provider, "missing Chrono CI provider"
        wrapper = root / "chrono-ci"
        wrapper.write_text(
            "#!" + sys.executable + "\n"
            "import json, subprocess, sys\n"
            "payload = sys.stdin.buffer.read()\n"
            "req = json.loads(payload)\n"
            "if 'provenance_workers' in req:\n"
            "    print('E_CI: unknown field `provenance_workers`, expected other fields', file=sys.stderr)\n"
            "    sys.exit(1)\n"
            "assert req['max_candidates'] == 12\n"
            f"sys.exit(subprocess.run([{provider!r}, *sys.argv[1:]], input=payload).returncode)\n"
        )
        wrapper.chmod(0o755)
        check_legacy(*restore("rollback"))
        wrapper.write_text(
            "#!" + sys.executable + "\n"
            "import json, sys\n"
            "assert json.load(sys.stdin)['provenance_workers'] == 4\n"
            "print('protected source refused', file=sys.stderr)\n"
            "sys.exit(1)\n"
        )
        dest, result = restore("refused")
        assert result.returncode != 0 and b"protected source refused" in result.stderr
        assert b"AssertionError" not in result.stderr and b"KeyError" not in result.stderr
        assert not list(dest.iterdir())


if __name__ == "__main__":
    main()
