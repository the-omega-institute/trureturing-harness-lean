"""Restore one exact compiler module from the host's accepted module publication."""
import argparse
from contextlib import nullcontext
from functools import partial
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def restore_workspace(destination):
    if destination.is_symlink() or destination.parent.is_symlink():
        raise ValueError("unsafe compiler destination")
    destination.mkdir(parents=True, exist_ok=True)
    # A mounted destination can be on a different filesystem from its parent.
    return tempfile.TemporaryDirectory(prefix=".lean-module-restore.", dir=destination)


def publication_plan(index, remote):
    from lean_module_remote import COMPILER_PLAN

    published = remote.publication_layout(index["version"], COMPILER_PLAN)
    if published is None and not index.get("compiler_imports_verified"):
        published = remote.publication_layout(index["version"], "compiler-plan-v1.json")
    return published


def admit_staged(root, module, source, current, index, published, archive,
                 chrono_cache="chrono-cache", admission=HERE / "trureturing-compiler-cache", *,
                 destination=None, environment=None, budget=None):
    """Check the physical archive already downloaded by the caller for this module."""
    if environment is None:
        from lean_module_cache import compiler_environment
        environment = compiler_environment(root)

    # The release transport authenticated the metadata. Retain its headers and the
    # named records needed by the Rust lookup; whole indexes can span tens of MB.
    headers = ("schema", "kind", "source", "version", "mathlib")
    target = index["targets"][module]
    shard = target["shard"]
    scoped_index = {field: index[field] for field in headers}
    scoped_index.update(targets={module: target}, shards={shard: index["shards"][shard]})
    scoped_plan = {field: published[field] for field in headers}
    scoped_plan["compiler_dag"] = {"environment": published["compiler_dag"]["environment"]}
    request = dict(module=module, environment=environment,
                   compiler_input=current.get("compiler_input", current["key"]))
    if budget is None:
        run = subprocess.run
    else:
        from exact import run as run_release_child
        run = partial(run_release_child, budget=budget)
    with tempfile.TemporaryDirectory(dir=archive.parent) as temporary:
        stage = Path(temporary).resolve()
        with budget.limit() if budget is not None else nullcontext():
            # One private download and one inode go through observation, admission and installation.
            os.link(archive, stage / "shard.tar.gz")
            for name, data in (("request", request), ("index", scoped_index), ("compiler-plan", scoped_plan)):
                (stage / (name + ".json")).write_text(json.dumps(data), encoding="utf-8")
            registration = stage / ".chrono-harness"
            registration.mkdir()
            for filename in ("cache.json", "registry.json"):
                shutil.copyfile(HERE / filename, registration / filename)
            shutil.copyfile(root / "lean-toolchain", stage / "lean-toolchain")
            shutil.copyfile(root / source, stage / "source.lean")
        with (stage / "observations.json").open("wb") as output:
            run([chrono_cache, "plan", "--host-root", str(stage),
                 "--config", ".chrono-harness/cache.json", "--consumer", "lean.restore"], stdout=output, check=True)
        records = [stage / "request.json", stage / "index.json", stage / "compiler-plan.json", stage / "observations.json"]
        if destination is None:
            run([admission, *records], check=True)
        else:
            run([admission, "install", *records, stage / "shard.tar.gz", stage / "products",
                 destination, chrono_cache], check=True)


def restore_one(root, module, destination, index, remote, chrono_cache, admission):
    from lean_module_cache import checkout_targets, materialize_shared
    from lean_module_shards import restore_shard

    target = index.get("targets", {}).get(module)
    if not target or index.get("kind") != "compiler":
        raise ValueError("module unavailable in the compiler publication")
    published = publication_plan(index, remote)
    if published is None or not published.get("compiler_dag"):
        raise ValueError("compiler environment unavailable in this publication")
    descriptor = index["shards"][target["shard"]]
    modules, targets = checkout_targets(root, kind="compiler", requested={module}, restore_only=True)
    current = modules[module]
    ordinary = (current.package == "trureturing" and current.build == Path(".") and not current.extra_builds
                and not current.conditional_backends and not current.shared_builds and not current.plugin_input)
    workspace = restore_workspace(destination) if ordinary else tempfile.TemporaryDirectory(prefix="lean-module-restore.")
    with workspace as temporary:
        archive = Path(temporary).resolve() / "shard.tar.gz"
        remote.download(descriptor, archive)
        if ordinary:
            admit_staged(root, module, current.source, targets[module], index, published, archive,
                         chrono_cache, admission, destination=destination)
            return module
        admit_staged(root, module, current.source, targets[module], index, published, archive, chrono_cache, admission)
        restored = restore_shard(archive, descriptor, [module], modules, destination, root=root, kind="compiler")
        if restored != {module}:
            raise ValueError("local compiler artifacts conflict with the published module")
        materialize_shared(destination, modules, restored)
        return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--module", required=True)
    parser.add_argument("--version", required=True)
    parser.add_argument("--destination", type=Path, required=True)
    parser.add_argument("--chrono-cache", required=True)
    parser.add_argument("--admission", required=True)
    args = parser.parse_args()
    root = args.repository.resolve()
    destination = args.destination.absolute()
    admission = Path(args.admission).absolute()
    from exact import Unsupported, restore
    try:
        name = restore(root, args.module, args.version, destination, args.chrono_cache, admission)
    except Unsupported:
        pass
    else:
        print(json.dumps({"restored_module": name}))
        return
    sys.path.insert(0, str(root / "tools/scripts/worktree"))
    from lean_module_remote import Remote

    os.chdir(root)
    remote = Remote(root, kind="compiler")
    index = remote.published(args.version)
    if index is None:
        raise ValueError("approved compiler publication unavailable")
    restored = restore_one(root, args.module, destination, index, remote, args.chrono_cache, admission)
    print(json.dumps({"restored_module": restored}))


if __name__ == "__main__":
    try:
        main()
    except (ImportError, OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        print(f"compiler restore: {error}", file=sys.stderr)
        raise SystemExit(2)
