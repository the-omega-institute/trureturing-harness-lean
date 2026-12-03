"""Compare CI and operator Make on fixed checkouts in the runner's test directory."""
import hashlib
import json
import os
import platform
from pathlib import Path
import shutil
import subprocess
import sys

source = "ad653c9183be609d7bd58c80280216b288550a80"
base = "1086c23cd9a178c9ad8e3f950f4757b7b9380f1f"
candidate = "5393428bde2c3f173020726f54910baad0bd4da7"
module = "D5.X_Frontier.D5P001"
root = Path(os.environ["RUNNER_TEMP"]) / "operator-checkouts"
root.mkdir()
expected = json.loads(Path(__file__).with_name("addressed-file-hashes.json").read_text())
arm = platform.machine() == "aarch64"
common = ["/Makefile", "/Meta/tools-release.json", "/.github/scripts/install-tools.py", "/.gitignore", "/.config/mise/conf.d/"]
source_files = ["/D5/X_Frontier/D5P001.lean", "/lakefile.toml", "/lake-manifest.json", "/lean-toolchain", "/lean-report-inputs.json", "/Trureturing.lean", "/Reg/lakefile.toml", "/Reg/lake-manifest.json", "/src/D5Checks/", "/src/OmegaChecks/", "/Meta/omegamath-release.json", "/Directory.Build.props", "/Directory.Packages.props", "/global.json"]
def run(args, **options):
    return subprocess.run(args, check=True, text=True, **options)
def checkout(label, sha, files):
    path = root / label
    run(["git","init","--quiet",path])
    run(["git","remote","add","origin","https://github.com/the-omega-institute/trureturing.git"],cwd=path)
    run(["git","fetch","--no-tags","--filter=blob:none","--depth=1","origin",sha],cwd=path)
    run(["git","sparse-checkout","set","--no-cone","--stdin"],cwd=path,input="\n".join(files)+"\n")
    run(["git","checkout","--quiet","--detach","FETCH_HEAD"],cwd=path)
    assert run(["git","rev-parse","HEAD"],cwd=path,capture_output=True).stdout.strip()==sha
    return path
source_dir = checkout("input",source,common+source_files)
host = checkout("host",candidate,common)
old_host = checkout("old-host",base,common)
out = source_dir / ".lake/build"
def fingerprint():
    return {p.relative_to(out).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in out.rglob("*") if p.is_file()}
def make(label, directory, *, ci=False, rollback=False, expect="scoped", overrides=None):
    env=dict(os.environ)
    if not ci:
        env.pop("GITHUB_ACTIONS")
    if rollback:
        env["LEAN_COMPILER_CACHE"]="bundle"
    env.update(overrides or {})
    cmd=["make","lean-cache-from-github-without-mathlib","LEAN_CACHE_REPOSITORY="+str(source_dir),"LEAN_CACHE_TAG=lean-modules-"+source,"LEAN_CACHE_TARGETS="+module]
    proc=subprocess.run(cmd,cwd=directory,env=env,text=True,capture_output=True)
    print(label,proc.returncode,proc.stdout[-1400:],proc.stderr[-1100:],flush=True)
    rows=[json.loads(line.split(" ",1)[1]) for line in proc.stdout.splitlines() if line.startswith("LEAN_CACHE_FETCH ")]
    assert rows and rows[-1]["status"]==expect,(label,rows)
    assert (proc.returncode!=0)==(expect=="miss"),(label,proc.returncode)
    if expect=="scoped":
        assert rows[-1]["compiler_restored"]==rows[-1]["reports_restored"]==1
    return rows[-1]
for directory in (host,old_host,source_dir):
    run(["mise","trust"],cwd=directory)
run(["lean","--version"],cwd=source_dir)
assert not fingerprint()
make("hosted CI",host,ci=True,expect="skipped")
assert not fingerprint()
scope = "scoped" if arm else "miss"
make("operator cold",host,expect=scope)
assert fingerprint()==(expected if arm else {})
make("operator hot",host,expect=scope)
assert fingerprint()==(expected if arm else {})
make("wrong toolchain",host,expect="miss",overrides={"ELAN_TOOLCHAIN":"invalid-toolchain-for-restore"})
assert fingerprint()==(expected if arm else {})
assert all(not (d/"tools").exists() and not (d/"build/tools-releases").exists() for d in (host,source_dir))
if arm:
    ref=out/"lib/lean/D5/X_Frontier/D5P001.olean"
    saved=ref.read_bytes()
    ref.write_bytes(b"conflicting local product")
    prior=fingerprint()
    make("local conflict",host,expect="miss")
    assert fingerprint()==prior
    ref.write_bytes(saved)
if out.exists():
    shutil.move(out,root/"candidate-output")
run(["make","install-tools"],cwd=source_dir)
make("pre-migration operator",old_host,expect=scope)
old_output=fingerprint()
print("Pre-migration files",old_output,flush=True)
assert old_output==expected if arm else not expected.keys() & old_output.keys()
if out.exists():
    shutil.move(out,root/"old-output")
make("bundle rollback",host,rollback=True,expect=scope)
rollback_output=fingerprint()
print("Bundled reader files",rollback_output,flush=True)
assert rollback_output==expected if arm else not expected.keys() & rollback_output.keys()
print(json.dumps(dict(arch=platform.machine(),module=module,source=source,candidate=candidate,baseline=base,files=len(fingerprint()),scope=scope)))
