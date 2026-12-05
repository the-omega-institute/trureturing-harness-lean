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
    # With an empty source graph, the old index permits registered extra bytes
    # without invoking a bulk Lean build. This exercises the production wire.
    product = root / ".lake/build/lib/fixture.bin"
    product.parent.mkdir(parents=True)
    product.write_bytes(b"checkpoint fixture")
    product.chmod(0o640)
    original = root / "original"
    candidate = root / "candidate"
    args = ["checkpoint-pack", "--state", "resume", "--anchor", commit, "--artifact-directory"]
    # The graph observer calls Lean's header parser even for the empty graph.
    # The producer CI installs the pinned toolchain before this test.
    run([sys.executable, str(scripts / "lean_actions_shards.py"), *args, str(original)], root, env)
    run([str(binary), *args, str(candidate)], root, env)
    def tree(path):
        return {item.relative_to(path).as_posix(): hashlib.sha256(item.read_bytes()).hexdigest()
                for item in path.rglob("*") if item.is_file()}
    assert tree(original) == tree(candidate)
    product.unlink()
    restore = [str(binary), "checkpoint-restore", "--state", "resume", "--artifact-directory",
               str(original), "--previous-run", "17", "--previous-attempt", "1"]
    run(restore, root, env, expected=1)
    run(restore, root, env | {"GITHUB_RUN_ATTEMPT": "2"})
    assert product.read_bytes() == b"checkpoint fixture"
    assert product.stat().st_mode & 0o777 == 0o640
    assert (root / "outputs").read_text() == "available=1\n" * 3
    (next((original / "payload").glob("*.tar.gz"))).write_bytes(b"damaged")
    run(restore, root, env | {"GITHUB_RUN_ATTEMPT": "2"}, expected=1)
    assert product.read_bytes() == b"checkpoint fixture"
