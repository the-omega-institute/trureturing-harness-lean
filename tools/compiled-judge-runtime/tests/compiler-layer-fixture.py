"""Exercise the archived verifier with real Lake traces and an object-backed workspace."""

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
import runpy
from pathlib import Path
import shutil
import subprocess
import sys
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


@contextmanager
def worker_workspace():
    """Run the packaged workers with offline command doubles."""
    with tempfile.TemporaryDirectory(prefix="layer-status-") as directory:
        root = Path(directory).resolve()
        for folder, config in ((".", "name='fixture'"), ("Reg", "name='reg'\nbuildDir='../.lake/build/reg'"),
                               ("tools/lean-inspector-reg", "name='reader'\nbuildDir='../../.lake/build/reader'")):
            (root / folder).mkdir(parents=True, exist_ok=True)
            (root / folder / "lakefile.toml").write_text(config)
        (root / "D5").mkdir()
        (root / "D5/Test.lean").touch()
        profile = root / ".config/mise/conf.d/reg-interface.toml"
        profile.parent.mkdir(parents=True)
        profile.touch()
        (root / "python3").symlink_to(sys.executable)
        for program in ("git", "mise", "inventory", "lean", "lake"):
            path = root / program
            path.write_text("#!/bin/sh\nname=" + program + r"""
if [ "$name" = git ]; then name="$1"; fi
if [ "$name" = "$FAIL" ]; then
    echo "observer $name" >&2
    if [ "$MODE" = malformed ]; then printf '\377'; fi
    if [ "$MODE" = term ]; then kill -TERM "$$"; fi
    exit 42
fi
case "$name" in
    rev-parse) if [ "$MODE" != empty ]; then echo abc; fi ;;
    status) ;;
    ls-files)
        printf '%s\0' "$LAYER_SOURCE"
        if [ "$MODE" = raw ]; then printf 'D5/\377.txt\0'; fi ;;
    mise) echo "$PWD/inventory" ;;
    inventory) echo '{"source_dir":"api","config_dir":"api","build":"interface","sources":[]}' ;;
    lean) printf '{"imports":[%s]}\n' "$LAYER_HEADER" ;;
    lake) ;;
    *) exit 99 ;;
esac
""")
            path.chmod(0o755)
        env = dict(os.environ, PATH=str(root), TRURETURING_INTERFACE_INVENTORY="", TRURETURING_REG_CONFIG_DIR="",
                   FAIL="", MODE="", LAYER_SOURCE="D5/Test.lean", LAYER_HEADER='{"errors":[],"result":{"imports":[]}}')
        yield root, env


def worker_observations(executable):
    with worker_workspace() as (root, env):
        previous = root / "0.tar.gz"
        previous.write_bytes(b"previous")
        for worker in ("--verify-layer-worker", "--compile-layer-worker"):
            for fail in ("rev-parse", "status", "ls-files", "mise", "inventory", "lean", "lake"):
                for mode, status in (("exit", 42), ("term", 143)):
                    result = subprocess.run(
                        [executable, worker, "--stage", "0", "--artifacts", root, "--target", "D5.Test"],
                        cwd=root, env=dict(env, FAIL=fail, MODE=mode), text=True, capture_output=True,
                    )
                    if previous.read_bytes() != b"previous":
                        raise ValueError(f"{worker} {fail} {mode} replaced the previous layer")
                    yield worker, fail, mode, status if worker == "--verify-layer-worker" else 1, result


def verification_boundaries(executable):
    with worker_workspace() as (root, env):
        def verify(*args, **options):
            return subprocess.run(
                [executable, "--verify-layer-worker", *args], cwd=root, env=dict(env, **options),
                text=True, capture_output=True,
            )

        args = ["--artifacts", root, "--target"]
        yield "help", 1, verify("--help")
        yield "unknown before help", 1, verify("--artifacts", root, "--unknown", "--help")
        yield "opaque directory", 0, verify("--artifacts", b"out\xff", "--target", "D5.Test")
        yield "inline opaque directory", 0, verify(b"--artifacts=out\xff", "--target", "D5.Test")
        for name in ("rev-parse", "status", "ls-files", "mise", "inventory", "lean"):
            expected = 1 if name in ("rev-parse", "mise", "lean") else 42
            yield f"bad stdout {name}", expected, verify(*args, "D5.Test", FAIL=name, MODE="malformed")
        replacement = "D5/\ufffd.lean"
        (root / replacement).touch()
        yield "valid replacement character", 0, verify(*args, "D5.\ufffd", LAYER_SOURCE=replacement)
        yield "raw target", 1, verify(*args, b"D5.\xff", LAYER_SOURCE=replacement)
        yield "inline raw target", 1, verify("--artifacts", root, b"--target=D5.\xff", LAYER_SOURCE=replacement)
        yield "checkout before raw target", 42, verify(*args, b"D5.\xff", FAIL="rev-parse")
        yield "negative decimal", 1, verify(*args, "-\u0661")
        yield "missing target", 2, verify(*args, "--help")
        for target in [("-1",), ("D5.Test", "-")]:
            yield str(target), 42, verify(*args, *target, FAIL="rev-parse")
        for mode in ("empty", "raw"):
            yield mode, 0, verify(*args, "D5.Test", MODE=mode)
        for name, code, header in [
            ("external", 0, '{"errors":[],"result":{"imports":[{"module":""}]}}'),
            ("null errors", 0, '{"errors":null,"result":{"imports":[]}}'),
            ("false errors", 0, '{"errors":false,"result":{"imports":[]}}'),
            ("null import", 0, '{"errors":[],"result":{"imports":[{"module":null}]}}'),
            ("duplicate", 0, '{"errors":["e"],"errors":[],"result":{"imports":[]}}'),
            ("unhashable import", 1, '{"errors":[],"result":{"imports":[{"module":[]}]}}'),
            ("missing errors", 1, '{"result":{"imports":[]}}'),
        ]:
            yield name, code, verify(*args, "D5.Test", LAYER_HEADER=header)
        yield "override", 0, verify(*args, "D5.Test", TRURETURING_REG_CONFIG_DIR=str(root / "absent"))
        (root / "lakefile.toml").write_text("name='fixture'\n[[lean_exe]]\nroot='Main'\n")
        yield "unused executable", 0, verify(*args, "D5.Test")


def build_observations(executable, leaf):
    with worker_workspace() as (root, env):
        env["LAYER_SOURCE"] = f"D5/{leaf}.lean"
        (root / env["LAYER_SOURCE"]).touch()
        build = root / ".lake/build"
        for directory, suffix in (("ir", "c"), ("lib/lean", "olean"), ("lib/lean", "ilean")):
            output = build / directory / "D5" / f"{leaf}.{suffix}"
            output.parent.mkdir(parents=True, exist_ok=True)
            output.write_bytes(b"output")
            output.with_suffix(f".{suffix}.hash").write_bytes(b"hash")
        trace = build / "lib/lean/D5" / f"{leaf}.trace"
        trace.write_text('{"outputs":{"o":["1"],"i":"2","c":"3"}}')
        layer = root / "0.tar.gz"
        layer.write_bytes(b"previous")
        command = [executable, "--compile-layer-worker", "--stage", "0", "--artifacts", root,
                   "--target", f"D5.{leaf}"]
        for case in ("valid", "missing hash"):
            if case == "missing hash":
                trace.with_suffix(".olean.hash").unlink()
            result = subprocess.run(command, cwd=root, env=env, text=True, capture_output=True)
            yield case, result, layer


def check_worker_status(executable):
    for worker, fail, mode, expected, result in worker_observations(executable):
        if result.returncode != expected or f"observer {fail}" not in result.stderr:
            raise ValueError(f"{worker} {fail} {mode}: expected {expected}, got {result.returncode}\n{result.stderr}")
        if worker == "--compile-layer-worker" and fail != "lake":
            summary = "build-compile-layer: compiler workspace observation exited exit status: 1"
            if result.stderr.splitlines()[-1] != summary:
                raise ValueError(f"{worker} {fail} {mode}: unexpected build summary {result.stderr}")
    diagnostics = {
        "missing errors": "KeyError: 'errors'",
        "unhashable import": "TypeError: unhashable type: 'list'",
        "missing target": "verify-compile-layer.py: error: argument --target: expected at least one argument",
    }
    for case, expected, result in verification_boundaries(executable):
        if case in diagnostics and not result.stderr.endswith(diagnostics[case] + "\n"):
            raise ValueError(f"verify {case}: unexpected diagnostic {result.stderr}")
        if result.returncode != expected:
            raise ValueError(f"verify {case}: expected {expected}, got {result.returncode}\n{result.stderr}")
    inspect = runpy.run_path(str(Path(__file__).with_name("compiler-layer-build.py")))["inspect"]
    for leaf in ("Test", r"T\est"):
        for case, result, layer in build_observations(executable, leaf):
            if case == "valid":
                if result.returncode or f"lib/lean/D5/{leaf}.olean" not in inspect(layer)[0]:
                    raise ValueError(f"{leaf} build failed: {result.stderr}")
                previous = layer.read_bytes()
            elif result.returncode != 1 or layer.read_bytes() != previous:
                raise ValueError(f"{leaf} incomplete layer: exit {result.returncode}, {result.stderr}")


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
    check_worker_status(executable)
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
