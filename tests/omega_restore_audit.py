"""Restore two verified action archives through the published CI and Cache components."""
import hashlib
import io
import json
import os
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
        for number, contents in [(3, {shared:b"first", overlay_name:overlay}),
                                 (2, {shared:b"other", other:b"keep"}),
                                 (1, {shared:b"first"})]:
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
        dest=root/"audit"
        dest.mkdir()
        result=subprocess.run([cli,"restore-audit-cache"],cwd=root,
                              env=os.environ|dict(GITHUB_REPOSITORY="example/project",GITHUB_REPOSITORY_ID="15",
                                  GITHUB_REF_NAME="dev",GITHUB_BASE_REF="",OMEGA_AUDIT_CACHE=str(dest),
                                  PATH=str(root)+":"+os.environ["PATH"],ACTION_FIXTURES=str(fixtures)),
                              capture_output=True)
        assert result.returncode==0,result.stderr
        assert "2 records, 1 conflicting keys" in result.stdout.decode()
        assert {p.name for p in (dest/"restored").iterdir()}=={other}
        assert (dest/"restored"/other).read_bytes()==b"keep"
        assert {p.name for p in (dest/"overlay-indexes").iterdir()}=={"000000-"+overlay_name}
        assert (dest/"overlay-indexes"/("000000-"+overlay_name)).read_bytes()==overlay


if __name__=="__main__":
    main()
