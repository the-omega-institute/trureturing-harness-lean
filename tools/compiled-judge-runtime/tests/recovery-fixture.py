"""Round-trip historical compiler archives and a component-managed Reg workspace."""

import argparse
from io import BytesIO
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tarfile

ROOT_FILES = (
    ".gitignore", "Makefile", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
    "Reg/lakefile.toml", "Reg/lake-manifest.json", "src/D5Checks/CompareLocalDecls.lean",
    ".config/mise/conf.d/reg-interface.toml", ".config/mise/conf.d/reg-workspace.toml",
)
AGGREGATE_FILES = ("Meta/tools-release.json", ".github/scripts/install-tools.py")
MODULE = "D5Checks.CompareLocalDecls"

def record(root, message):
    run(root, "git", "add", ".")
    run(root, "git", "-c", "user.name=Compiler CI", "-c", "user.email=compiler-ci@invalid",
        "commit", "-qm", message)


def run(root, *args, **kwargs):
    return subprocess.run(args, cwd=root, check=True, text=True, **kwargs)


def prepare_dependency(root, package, local_packages):
    dependency = root / ".lake/packages" / package["name"]
    dependency.mkdir()
    run(dependency, "git", "init", "-q")
    run(dependency, "git", "config", "remote.origin.url", package["url"])
    revision = package["rev"]
    if local_packages:
        checkout = local_packages / package["name"]
        git_dir = run(checkout, "git", "rev-parse", "--path-format=absolute", "--git-common-dir",
                      stdout=subprocess.PIPE).stdout.strip()
        (dependency / ".git/objects/info/alternates").write_text(f"{git_dir}/objects\n")
    else:
        run(dependency, "git", "config", "remote.origin.promisor", "true")
        run(dependency, "git", "config", "remote.origin.partialclonefilter", "blob:none")
        run(dependency, "git", "fetch", "--depth=1", "--filter=blob:none", "--no-tags", "-q", "origin", revision)
    subdir = package.get("subDir")
    prefix = f"/{subdir}" if subdir else ""
    paths = ["/lean-toolchain", "/.gitignore", f"{prefix}/{package['configFile']}",
             f"{prefix}/{package['manifestFile']}"]
    if package["name"] == "leanInspectorInterface":
        paths += ["/tools/lean-inspector-interface/"]
    if package["name"] == "mathlib":
        paths += ["/scripts/", "/widget/package.json", "/widget/package-lock.json"]
    run(dependency, "git", "config", "core.sparseCheckout", "true")
    (dependency / ".git/info/sparse-checkout").write_text("\n".join(paths) + "\n")
    run(dependency, "git", "checkout", "--detach", "-q", revision)


STAGES = ("common", "0", "1", "2", "3")
SCRIPT = Path("tools/scripts/worktree/lean_compile_layers.py")
TARGET = ".lake/build"
HOST_ACTION = ".github/actions/lean-recover-layer/action.yml"
PROFILE = "Meta/compile-layer-recover/mise.toml"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def contents(root):
    return {str(path.relative_to(root)): digest(path) for path in root.rglob("*") if path.is_file()}


def call(root, argv, env, code=0, marker=None):
    result = subprocess.run(argv, cwd=root, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, timeout=300)
    if result.returncode != code or marker is not None and marker not in result.stdout:
        raise ValueError(f"{argv}: exit {result.returncode}, expected {code}\n{result.stdout}")
    for line in result.stdout.splitlines():
        if line.startswith("LEAN_COMPILE_LAYER"):
            print(line, flush=True)
    return result.stdout


def build_workspace(root, source, local_packages):
    for name in ROOT_FILES:
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / name, path)
    for name in ("D5/LayerFixtureLeft", "D5/LayerFixtureRight", "D5/LayerFixtureFourth", "Reg/LayerFixture"):
        path = root / (name + ".lean")
        path.parent.mkdir(exist_ok=True)
        path.write_text(f"import {MODULE}\n")
    run(root, "git", "init", "-q")
    (root / ".lake/packages").mkdir(parents=True)
    for package in json.loads((root / "Reg/lake-manifest.json").read_text())["packages"]:
        if package["type"] == "git":
            prepare_dependency(root, package, local_packages)


def shell(path):
    lines = path.read_text().split("      run: |\n", 1)[1].splitlines()
    if any(not line.startswith("        ") for line in lines):
        raise ValueError(f"unexpected recovery shell in {path}")
    return "\n".join(line[8:] for line in lines) + "\n"


def execute_shell(root, env, script, stage, code=0, marker=None, targets=""):
    return call(root, ["bash", "--noprofile", "--norc", "-e", "-o", "pipefail", "-c", script],
                env | {"STAGE": stage, "LEAN_LAYER_TARGETS": targets}, code, marker)


def read_archive(path):
    with tarfile.open(path, "r:gz") as archive:
        return {member.name: archive.extractfile(member).read() for member in archive}


def alter_archive(original, destination, change):
    members = read_archive(original)
    identity = json.loads(members.pop("compile-layer.json"))["identity"]
    change(members, identity)
    manifest = json.dumps({"identity": identity, "files": {
        name: hashlib.sha256(data).hexdigest() for name, data in members.items()}}).encode()
    with tarfile.open(destination, "w:gz") as archive:
        for name, data in [*members.items(), ("compile-layer.json", manifest)]:
            member = tarfile.TarInfo(name)
            member.size = len(data)
            archive.addfile(member, BytesIO(data))


def native(root, env, executable, artifacts, stage, *extra, code=0, marker=None):
    return call(root, [executable, "--host-root", root, "recover-compile-layer", "--stage",
                       stage, "--artifacts", artifacts, *extra], env, code, marker)


def historical_reg_environment(root, env):
    config = root / ".config/mise/conf.d"
    tool = "http:trureturing-interface-inventory"
    scoped = env | {"MISE_OVERRIDE_CONFIG_FILENAMES": "reg-interface.toml",
                    "MISE_CEILING_PATHS": str(config.parent)}
    mise = ["mise", "-C", config]
    call(root, [*mise, "install", tool], scoped)
    result = env.copy()
    for name, binary in (("TRURETURING_REG_MANIFEST", "trureturing-reg-manifest"),
                         ("TRURETURING_INTERFACE_INVENTORY", "trureturing-interface-inventory")):
        path = run(root, *mise, "which", binary, "--tool", tool, env=scoped,
                   stdout=subprocess.PIPE).stdout.strip()
        assert Path(path).is_absolute() and os.access(path, os.X_OK), path
        result[name] = path
    return result


def interrupted_replay(root, env, executable, artifacts):
    archive = artifacts / "0.tar.gz"
    records = read_archive(archive)
    hashes = json.loads(records.pop("compile-layer.json"))["files"]
    build = root / TARGET
    pending = root / ".lake/.compile-layer-recovery-pending-v1"
    for foreign in (True, False):
        outputs = pending / "outputs"
        for name, data in records.items():
            path = outputs / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        (pending / "paths.json").write_text(json.dumps(sorted(records)))
        first, second = sorted(records)[:2]
        linked = build / first
        linked.parent.mkdir(parents=True, exist_ok=True)
        os.link(outputs / first, linked)
        if foreign:
            key = hashlib.sha256(os.fsencode((root / ".lake").resolve())).hexdigest()
            guard = Path.home() / ".cache/stratalint-lean-cache-guards" / (key + ".lock")
            with guard.open("a+b") as handle:
                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                native(root, env, executable, artifacts, "0", code=1, marker="cache writer guard is busy")
                assert linked.samefile(outputs / first) and pending.is_dir()
            neighbor = build / second
            neighbor.parent.mkdir(parents=True, exist_ok=True)
            neighbor.write_bytes(records[second])
            before = neighbor.stat().st_ino
            native(root, env, executable, artifacts, "0", code=1, marker="conflicts with a local artifact path")
            assert neighbor.stat().st_ino == before and neighbor.read_bytes() == records[second]
            assert not linked.exists()
            neighbor.unlink()
        else:
            native(root, env, executable, artifacts, "0")
            assert contents(build) == hashes
        assert not pending.exists()


def aggregate(root, source, executable, archive, env, artifacts, host):
    for name in AGGREGATE_FILES:
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / name, path)
    record(root, "Compile all five stages with the original producer")
    pin = json.loads((root / AGGREGATE_FILES[0]).read_text())["sha256"]
    assert digest(archive) == pin
    call(root, ["python3", "-I", "-B", AGGREGATE_FILES[1], "--archive", archive], env)
    stamp = root / "tools/.release-sha256"
    assert stamp.read_text().strip() == pin
    producer = ["python3", "-B", SCRIPT, "build", "--artifacts", artifacts]
    historical_env = historical_reg_environment(root, env)
    for stage in STAGES:
        call(root, [*producer, "--stage", stage], historical_env)
    originals = artifacts.parent / "original-archives"
    shutil.copytree(artifacts, originals)
    expected_products = {}
    identities = {}
    for stage in STAGES:
        entries = read_archive(originals / f"{stage}.tar.gz")
        manifest = json.loads(entries.pop("compile-layer.json"))
        assert set(expected_products).isdisjoint(entries)
        assert entries and (manifest["identity"]["stage"] == stage)
        identities[stage] = manifest["identity"]
        expected_products.update(manifest["files"])
    for path, expected in expected_products.items():
        assert digest(root / TARGET / path) == expected
    assert len({identity["partition"] for identity in identities.values()}) == 1
    shutil.rmtree(root / TARGET)
    if host:
        original_script = shell(Path(os.environ["RECOVERY_FIXTURE_ORIGINAL_ACTION"]))
        for stage in STAGES:
            execute_shell(root, historical_env, original_script, stage)
        assert not list(artifacts.iterdir()) and contents(root / TARGET) == expected_products
        shutil.rmtree(root / TARGET)
        for archive in originals.iterdir():
            shutil.copyfile(archive, artifacts / archive.name)
        candidate_script = shell(host / HOST_ACTION)
        profile = root / PROFILE
        profile.parent.mkdir()
        candidate = (host / PROFILE).read_bytes()
        profile.write_bytes(candidate)
    else:
        candidate_script = None
    (root / SCRIPT).write_text("raise SystemExit('POISONED_HOST_RECOVERY')\n")
    for stage in STAGES:
        saved = originals / f"{stage}.tar.gz"
        staged = artifacts / saved.name
        if candidate_script:
            execute_shell(root, env, candidate_script, stage)
            assert not staged.exists()
        else:
            native(root, env, executable, artifacts, stage)
            assert digest(staged) == digest(saved)
            staged.unlink()
    build = root / TARGET
    assert contents(build) == expected_products

    first = originals / "0.tar.gz"
    staged = artifacts / "0.tar.gz"
    staged.write_bytes(first.read_bytes())
    native(root, env, executable, artifacts, "0", code=1, marker="conflicts with a local artifact path")
    assert contents(build) == expected_products and digest(staged) == digest(first)

    if candidate_script:
        # One pin returns the aggregate path to the authenticated previous runtime.
        rollback = os.environ["RECOVERY_FIXTURE_ROLLBACK_PIN"]
        common = originals / "common.tar.gz"
        current = artifacts / common.name
        shutil.rmtree(build)
        current.write_bytes(common.read_bytes())
        shutil.copyfile(rollback, profile)
        execute_shell(root, env, candidate_script, "common", marker="modules=1 roots=1")
        assert not current.exists()
        first_products = contents(build)
        shutil.rmtree(build)
        profile.write_bytes(candidate)
        current.write_bytes(common.read_bytes())
        execute_shell(root, env, candidate_script, "common", marker="modules=1 roots=1")
        assert not current.exists() and contents(build) == first_products
    shutil.rmtree(build)
    for mutation, expected in [
        (lambda files, identity: identity.update(source="0" * 40), "identity or file hashes differ"),
        (lambda files, identity: files.pop(next(name for name in files if name.endswith(".ilean"))),
         "incomplete compiler artifacts"),
        (lambda files, identity: files.pop(next(name for name in files if name.endswith(".olean.hash"))),
         "missing compiler output hash"),
    ]:
        alter_archive(first, staged, mutation)
        before = digest(staged)
        native(root, env, executable, artifacts, "0", code=1, marker=expected)
        assert not build.exists() and digest(staged) == before
    staged.write_bytes(first.read_bytes()[: first.stat().st_size // 2])
    native(root, env, executable, artifacts, "0", code=1)
    assert not build.exists() and staged.exists()
    staged.unlink()
    native(root, env, executable, artifacts, "0", code=1, marker="unavailable compile layer")
    staged.write_bytes(first.read_bytes())
    native(root, env, executable, artifacts, "0", "--target", MODULE + ".Missing", code=1,
           marker="unknown Lean modules")
    native(root, env, executable, artifacts, "0", "--target", code=2, marker="expected at least one argument")
    assert not build.exists() and digest(staged) == digest(first)
    interrupted_replay(root, env, executable, artifacts)
    assert digest(staged) == digest(first)
    assert "POISONED_HOST_RECOVERY" in (root / SCRIPT).read_text()
    assert stamp.read_text().strip() == pin
    return {"pin": pin, "identities": identities, "products": expected_products,
            "interrupted_retry": True, "foreign_inode_preserved": True,
            "archives": {path.name: digest(path) for path in originals.iterdir()}}


def managed(root, source, executable, local_packages, env, artifacts):
    build_workspace(root, source, local_packages)
    record(root, "Exercise component-owned Reg compiler outputs")
    env = env | {"MISE_TRUSTED_CONFIG_PATHS": str(root)}
    module = "LeanInformationAuditRegAnalysis.OutputSyntax"
    # Cold activation supplies the actual component-owned source and workspace.
    native(root, env, executable, artifacts, "0", "--target", module, code=1, marker="unavailable compile layer")
    assert not (root / SCRIPT).exists()
    assert not (root / "Meta/tools-release.json").exists()
    inspector = root / "tools/lean-inspector"
    assert (inspector / (module.replace(".", "/") + ".lean")).is_file()
    location = "tools/lean-inspector-reg"
    call(root, ["lake", "-d", location, "build", f"@regInspector/+{module}:olean"], env)
    expected = root / TARGET / "lean-inspector/reg/lib/lean/LeanInformationAuditRegAnalysis/OutputSyntax.olean"
    output_sha = digest(expected)

    # The independently shipped writer packs the actual Lake outputs. The
    # observer supplies the same identity and ownership as the native command.
    package = executable.parent
    planner = Path(env["RECOVERY_FIXTURE_PLANNER"])
    script_root = package / "tools/scripts/worktree"
    packing = """
import json
from pathlib import Path
import sys
sys.path.insert(0, sys.argv[1])
from lean_compile_layers import pack
from lean_artifact_inventory import Module
root = Path.cwd()
module = sys.argv[2]
path = Path("tools/lean-inspector") / (module.replace(".", "/") + ".lean")
plan = json.loads(sys.argv[4])
assert plan["modules"] == 1 and plan["variants"][0]["build"] == "lean-inspector/reg"
pack(root, {module: Module("regInspector", path, Path("lean-inspector/reg"))}, Path(sys.argv[3]), plan["identity"])
"""
    plan = call(root, ["python3", "-I", "-B", planner, package, "managed", "0", module], env)
    output = artifacts / "0.tar.gz"
    call(root, ["python3", "-I", "-B", "-c", packing, script_root, module, output, plan], env)
    expected.unlink()
    saved = contents(root / TARGET)
    # Remove this stage's other products as a separate worker would.
    for path in read_archive(output):
        if path != "compile-layer.json":
            (root / TARGET / path).unlink(missing_ok=True)
    native(root, env, executable, artifacts, "0", "--target", module)
    assert digest(expected) == output_sha
    assert all(digest(root / TARGET / path) == value for path, value in saved.items())
    absent = root / "D5/LayerFixtureRight.lean"
    absent.unlink()
    run(root, "git", "update-index", "--skip-worktree", "D5/LayerFixtureRight.lean")
    native(root, env, executable, artifacts, "common", code=1, marker="release compiler source is absent")
    return {"module": module, "output_sha256": output_sha, "archive_sha256": digest(output),
            "owner": "regInspector", "plan": json.loads(plan)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--local-packages", type=Path)
    parser.add_argument("--aggregate", type=Path, required=True)
    parser.add_argument("--host", type=Path, help="checkout containing the migrated action and profile")
    parser.add_argument("--managed", action="store_true")
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    source = args.source.resolve(strict=True)
    executable = args.executable.resolve(strict=True)
    local_packages = args.local_packages.resolve(strict=True) if args.local_packages else None
    with tempfile.TemporaryDirectory(prefix="recovery-fixture-") as directory:
        scratch = Path(directory).resolve()
        root = scratch / "aggregate"
        root.mkdir()
        artifacts = scratch / "lean-compile"
        artifacts.mkdir()
        env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(root), "RUNNER_TEMP": str(scratch),
                            "GITHUB_WORKSPACE": str(root), "PYTHONDONTWRITEBYTECODE": "1",
                            "STRATALINT_LEAN_PRODUCER_DLL": str(executable.parent / "managed/StrataLint.Lean.dll")}
        build_workspace(root, source, local_packages)
        results = {"aggregate": aggregate(root, source, executable, args.aggregate.resolve(strict=True), env,
                                          artifacts, args.host)}
        if args.managed:
            retired = scratch / "managed"
            retired.mkdir()
            output = scratch / "managed-archives"
            output.mkdir()
            results["managed"] = managed(retired, source, executable, local_packages, env, output)
        import platform
        results["platform"] = {"system": platform.system(), "machine": platform.machine()}
        results["source"] = run(source, "git", "rev-parse", "HEAD", stdout=subprocess.PIPE).stdout.strip()
        results["runtime"] = digest(executable)
        if args.host:
            results["action"] = digest(args.host / HOST_ACTION)
            results["pin"] = digest(args.host / PROFILE)
            results["rollback_pin"] = digest(Path(os.environ["RECOVERY_FIXTURE_ROLLBACK_PIN"]))
            results["original_action"] = digest(Path(os.environ["RECOVERY_FIXTURE_ORIGINAL_ACTION"]))
        args.report.write_text(json.dumps(results, indent=2) + "\n")
    print("Compiler layer recovery fixture passed", flush=True)


if __name__ == "__main__":
    main()
