"""Bind the selected final lane to the workflow's existing protected Release reader."""

from importlib.machinery import PathFinder
import json
from pathlib import Path
import subprocess
import sys


def bind_reader(root, helpers, reader_root):
    worktree = Path("tools/scripts/worktree")
    readers = reader_root.resolve() / worktree
    if not (readers / "lean_module_cache.py").is_file():
        raise RuntimeError("the pinned Lean archive reader is unavailable")
    helpers = helpers.resolve()
    checkout_readers = {str(root / worktree), str(helpers.parents[1] / worktree)}

    # The protected helper prepends its checkout's tools directory during import.
    # Keep it out of Python's search in this entry point, including lazy imports.
    class ProfilePathFinder(PathFinder):
        @classmethod
        def find_spec(cls, fullname, path=None, target=None):
            if path is None:
                path = [entry for entry in sys.path if entry not in checkout_readers]
            return super().find_spec(fullname, path, target)

    sys.meta_path[sys.meta_path.index(PathFinder)] = ProfilePathFinder
    sys.path[:0] = [str(readers), str(helpers)]


def policy(executable, *args, value):
    result = subprocess.run([executable, *args], input=json.dumps(value),
                            capture_output=True, text=True, check=False)
    if result.returncode:
        raise ValueError(result.stderr.strip())
    return result.stdout


def seed(executable, reader_root, helpers, plan_path, lane):
    root = Path.cwd()
    bind_reader(root, helpers, reader_root)

    import restore_report_progress as reader
    from lean_compile_layers import checkout
    from lean_generation_index import read

    plan = read(plan_path)
    source = checkout(root)
    wanted = set(json.loads(policy(executable, "--select", source, str(lane), value=plan)))
    remote = reader.Remote(root, kind="report")
    version = remote.version(source)
    restored = set()
    try:
        catalog = remote.catalog(version)
        if wanted and catalog and {reader.LAYOUT, reader.OWNER_LAYOUT}.intersection(catalog[1]):
            mathlib, version_pin = reader.publication_mathlib(root)
            policy(executable, "--verify-mathlib", value=[
                {"revision": plan["mathlib"], "version": plan["mathlib_version"]},
                {"revision": mathlib, "version": version_pin},
            ])
            modules, targets = reader.checkout_targets(root, kind="report", requested=sorted(wanted))
            observed = []
            for name in sorted(wanted):
                target = targets[name]
                has_inputs = bool(target.get("report_inputs"))
                observed.append({
                    "planned": plan["targets"][name]["key"] if has_inputs else None,
                    "current": target["key"] if has_inputs else None,
                    "has_report_inputs": has_inputs,
                })
            policy(executable, "--verify-targets", value=observed)
            reader.restore_version(root, remote, version, reader.protected_tip(remote), mathlib,
                                   modules, targets, wanted, restored)
    except reader.READ_ERRORS as error:
        reader.warn("seed unavailable for final publication", error)
    print(f"Final report lane {lane}: seeded {len(restored)} of {len(wanted)} facets from {source}", flush=True)


if __name__ == "__main__":
    _, executable, reader_root, helpers, plan, lane = sys.argv
    seed(executable, Path(reader_root), Path(helpers), Path(plan), int(lane))
