"""Exercise the packaged checkpoint CLI against its historical wire producer."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

binary = Path(sys.argv[1]).resolve()
scripts = binary.parent.parent / "lib/checkpoint/tools/scripts/worktree"


def run(args, root, env, expected=0):
    result = subprocess.run(args, cwd=root, env=env, text=True, capture_output=True)
    assert result.returncode == expected, (result.returncode, result.stdout, result.stderr)
    return result.stdout


with tempfile.TemporaryDirectory() as directory:
    root = Path(directory)
    for name in ("D5", "Reg", "Meta", "tools/lean-inspector-reg", "tools/lean-inspector-interface"):
        (root / name).mkdir(parents=True)
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
    (root / "lakefile.toml").write_text('name = "fixture"\n')
    (root / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": "a"*40}]}))
    (root / "lean-report-inputs.json").write_text(json.dumps({"report_execution": {"environment": ["LEAN_OPTS"]}}))
    (root / "Meta/FILEMAP.toml").write_text('files = [{pattern = "Meta/ci-cache-paths.json"}]\n')
    (root / "Meta/ci-cache-paths.json").write_text(json.dumps({"schema_version": 1, "layers": {
        "dependency": [".lake/packages"], "project": [".lake/build/lib"]}}))
    for name, package, build in [("Reg", "reg", "../.lake/build/reg"),
                                 ("tools/lean-inspector-reg", "inspectorReg", "../../.lake/build/regInspector"),
                                 ("tools/lean-inspector-interface", "interface", "../../.lake/build/interface")]:
        (root / name / "lakefile.toml").write_text(f'name = "{package}"\nbuildDir = "{build}"\n')
    (root / "D5/A.lean").write_text("def a := 1\n")
    (root / "D5/B.lean").write_text("import D5.A\ndef b := a\n")
    subprocess.run(["git", "init", "-q", root], check=True)
    subprocess.run(["git", "-C", root, "add", "."], check=True)
    subprocess.run(["git", "-C", root, "-c", "user.name=Fixture", "-c", "user.email=fixture@localhost",
                    "-c", "commit.gpgsign=false", "commit", "-qm", "Fixture"], check=True)
    commit = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
    ref = "refs/heads/integration-ci-checkpoint-tests"
    env = os.environ | {"GITHUB_RUN_ID": "17", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_REF": ref,
                        "GITHUB_REF_PROTECTED": "true", "GITHUB_EVENT_NAME": "push",
                        "GITHUB_REPOSITORY": "the-omega-institute/trureturing",
                        "STRATALINT_CACHE_WRITES": "true", "STRATALINT_SHARD_VERIFICATION": "release-none",
                        "GITHUB_OUTPUT": str(root / "outputs"), "PYTHONDONTWRITEBYTECODE": "1"}
    # One grouped compiler artifact and one extra exercise both wire addresses.
    product = root / ".lake/build/lib/fixture.bin"
    product.parent.mkdir(parents=True)
    product.write_bytes(b"checkpoint fixture")
    product.chmod(0o640)
    compiled = root / ".lake/build/lib/lean/D5/A.olean"
    compiled.parent.mkdir(parents=True)
    compiled.write_bytes(b"module bytes")
    original = root / "original"
    candidate = root / "candidate"
    args = ["checkpoint-pack", "--state", "resume", "--anchor", commit, "--artifact-directory"]
    # Only the header parser runs, with no Lean build.
    # The producer CI installs the pinned toolchain before this test.
    run([sys.executable, str(scripts / "lean_actions_shards.py"), *args, str(original)], root, env)
    run([str(binary), *args, str(candidate)], root, env)
    def tree(path):
        return {item.relative_to(path).as_posix(): hashlib.sha256(item.read_bytes()).hexdigest()
                for item in path.rglob("*") if item.is_file()}
    assert tree(original) == tree(candidate), (tree(original), tree(candidate))
    index = json.loads((candidate / "index.json").read_bytes())
    assert len(index["layout"]) == 1 and len(index["entries"]) == 2
    product.unlink()
    compiled.unlink()
    restore = [str(binary), "checkpoint-restore", "--state", "resume", "--artifact-directory",
               str(original), "--previous-run", "17", "--previous-attempt", "1"]
    run(restore, root, env, expected=1)
    run(restore, root, env | {"GITHUB_RUN_ATTEMPT": "2"})
    assert product.read_bytes() == b"checkpoint fixture"
    assert product.stat().st_mode & 0o777 == 0o640
    assert compiled.read_bytes() == b"module bytes"
    assert (root / "outputs").read_text() == "available=2\n" * 3
    (next((original / "payload").glob("*.tar.gz"))).write_bytes(b"damaged")
    run(restore, root, env | {"GITHUB_RUN_ATTEMPT": "2"}, expected=1)
    assert product.read_bytes() == b"checkpoint fixture"
    assert compiled.read_bytes() == b"module bytes"
    # A previously populated payload directory can remain after interruption.
    (candidate / "index.json").unlink()
    run([str(binary), *args, str(candidate)], root, env)
    assert json.loads((candidate / "index.json").read_bytes()) == index
    only_report = index | {"entries": {"report": "b"*64}, "fingerprints": {"report": "c"*64}}
    (original / "index.json").write_text(json.dumps(only_report))
    assert run(restore, root, env | {"GITHUB_RUN_ATTEMPT":"2"}) == "available=0\n"
