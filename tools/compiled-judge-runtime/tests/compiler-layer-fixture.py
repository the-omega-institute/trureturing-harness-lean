"""Exercise the archived verifier with real Lake traces and an object-backed workspace."""

import argparse
import hashlib
import json
import os
import runpy
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

ROOT_FILES = (
    ".gitignore", "Makefile", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
    ".editorconfig", "Directory.Build.props", "Directory.Packages.props", "global.json",
    "Reg/lakefile.toml", "Reg/lake-manifest.json", "src/D5Checks/CompareLocalDecls.lean",
    ".config/mise/conf.d/reg-interface.toml", ".config/mise/conf.d/reg-workspace.toml",
)
AGGREGATE_FILES = ("Meta/tools-release.json", ".github/scripts/install-tools.py")
MODULE = "D5Checks.CompareLocalDecls"
REPORT_INPUTS = "tools/lean-inspector/build_inputs.py"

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


def verify(root, executable, args, code, marker):
    result = subprocess.run(
        [executable, "--host-root", root, "verify-compile-layer", "--artifacts", root / "handoff", *args],
        cwd=root, env=os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(root)},
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    if result.returncode != code or marker not in result.stdout:
        raise ValueError(f"{args}: exit {result.returncode}\n{result.stdout}")
    print(f"{args}: exit {code}, {marker}", flush=True)


def verify_installed(root, source, executable, archive, build_fixture=None, action_case=None):
    for name in AGGREGATE_FILES:
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / name, path)
    record(root, "Exercise installed aggregate coexistence")
    # The same fixture retains its compiled outputs and real Git dependencies.
    run(root, "python3", "-I", "-B", AGGREGATE_FILES[1], "--archive", archive,
        env=os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(root)})
    pin = json.loads((root / AGGREGATE_FILES[0]).read_text())["sha256"]
    if (root / "tools/.release-sha256").read_text().strip() != pin:
        raise ValueError("aggregate install did not retain the issuer's digest")
    with archive.open("rb") as contents:
        if hashlib.file_digest(contents, "sha256").hexdigest() != pin:
            raise ValueError("aggregate fixture bytes differ from the issuer")
    if action_case:
        action_case(root, False)
    if build_fixture:
        dispatcher = root / REPORT_INPUTS
        original = dispatcher.read_bytes()
        build_fixture(root, executable, historical=True)
        verify(root, executable, ["--stage", "common"], 0, "roots=1")
        verify(root, executable, [], 0, "roots=4")
        if dispatcher.read_bytes() != original:
            raise ValueError("compiler stage replaced the installed report dispatcher")
        workspace = root / "tools/lean-inspector/lakefile.lean"
        workspace_bytes = workspace.read_bytes()
        workspace.write_bytes(workspace_bytes + b"\n")
        try:
            verify(root, executable, ["--stage", "common"], 1,
                   "runtime file collision at " + str(workspace.resolve()))
        finally:
            workspace.write_bytes(workspace_bytes)
        return
    host_verifier = root / "tools/scripts/worktree/lean_compile_layers.py"
    host_verifier.write_text("raise SystemExit('POISONED_HOST_VERIFIER')\n")
    (root / "tools/scripts/worktree/lean-cache-run.sh").write_text("exit 97\n")
    (root / "build/tools-releases" / (pin + ".tar.gz")).unlink()
    verify(root, executable, ["--stage", "common"], 0, "roots=1")
    verify(root, executable, [], 0, "roots=4")
    if "POISONED_HOST_VERIFIER" not in host_verifier.read_text():
        raise ValueError("verification replaced the host verifier")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--local-packages", type=Path)
    parser.add_argument("--aggregate", type=Path)
    parser.add_argument("--build-stage", action="store_true")
    parser.add_argument("--action-data", type=Path)
    parser.add_argument("--action-results", type=Path)
    args = parser.parse_args()
    if bool(args.action_data) != bool(args.action_results):
        parser.error("--action-data and --action-results must be used together")
    def action_case(root, retired):
        lane = "retired" if retired else "installed"
        with tempfile.TemporaryDirectory(prefix=f"compiler-action-{lane}-") as work:
            script = args.action_data / "replay.py"
            command = ["python3", "-I", "-B", script, root, args.action_data, work]
            if retired:
                command.append("--retired")
            run(root, *command)
            shutil.copyfile(Path(work) / "receipt.json", args.action_results / f"{lane}.json")
    source = args.source.resolve(strict=True)
    executable = args.executable.resolve(strict=True)
    local_packages = args.local_packages.resolve(strict=True) if args.local_packages else None
    with tempfile.TemporaryDirectory(prefix="compiler-layer-fixture-") as directory:
        root = Path(directory)
        for name in ROOT_FILES:
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / name, path)
        for name in ("D5/LayerFixtureLeft", "D5/LayerFixtureRight", "Reg/LayerFixture"):
            path = root / (name + ".lean")
            path.parent.mkdir(exist_ok=True)
            path.write_text(f"import {MODULE}\n")
        run(root, "git", "init", "-q")
        record(root, "Compiler layer fixture")
        (root / ".lake/packages").mkdir(parents=True)
        packages = json.loads((root / "Reg/lake-manifest.json").read_text())["packages"]
        for package in packages:
            if package["type"] == "git":
                prepare_dependency(root, package, local_packages)
        run(root, "lake", "-d", "Reg", "build", "@reg/+Reg.LayerFixture:olean",
            "@trureturing/+D5.LayerFixtureLeft:olean", "@trureturing/+D5.LayerFixtureRight:olean")
        verify(root, executable, ["--stage", "common"], 0, "roots=1")
        workspace = root / "tools/lean-inspector/lakefile.lean"
        expected_bytes = workspace.read_bytes()
        verify(root, executable, [], 0, "roots=4")
        if workspace.read_bytes() != expected_bytes:
            raise ValueError("verification changed the earlier installation")
        build_replay = None
        if args.build_stage:
            build_fixture = runpy.run_path(str(Path(__file__).with_name("compiler-layer-build.py")))
            build_replay = build_fixture["replay"]
            build_replay(root, executable, historical=False, retired=True)
            if (root / REPORT_INPUTS).exists():
                raise ValueError("compiler stage installed the report dispatcher")
        if args.action_data:
            if args.aggregate:
                # Provide the checkpoint transport's existing read-only imports
                # in the test fixture. The stage package does not own them.
                support = ["tools/scripts/worktree/" + module + ".py"
                           for module in ("lean_actions", "lean_actions_shards", "lean_cache_shards")]
                if not (args.action_data / "supervisor.toml").is_file():
                    support.extend(("tools/scripts/report/report-supervisor.sh",
                                    "tools/scripts/lib/resource-observation-lib.sh",
                                    "tools/scripts/lib/maintenance-log-lib.sh",
                                    "tools/scripts/maintenance_log.py"))
                with tarfile.open(args.aggregate) as packaged:
                    for name in support:
                        packaged.extract(packaged.getmember(name), root, filter="data")
            action_case(root, True)
        if args.aggregate:
            verify_installed(root, source, executable, args.aggregate.resolve(strict=True),
                             build_replay, action_case if args.action_data else None)
        verify(root, executable, ["--target", MODULE + ".Missing"], 1, "unknown Lean modules")
        verify(root, executable, ["--target"], 2, "expected at least one argument")
        olean = root / ".lake/build/lib/lean/D5Checks/CompareLocalDecls.olean"
        olean.unlink()
        verify(root, executable, ["--stage", "common"], 3, "needs to be rebuilt")
        if olean.exists():
            raise ValueError("verification recreated a missing olean")


if __name__ == "__main__":
    main()
