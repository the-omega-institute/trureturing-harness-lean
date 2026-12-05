"""Bind the selected final lane to the workflow's existing protected Release reader."""

import json
from pathlib import Path
import shutil
import subprocess
import sys


def worktree_readers(root):
    tools = root / "tools"
    local = tools / "scripts/worktree"
    if (tools / ".release-sha256").is_file() and (local / "lean_module_cache.py").is_file():
        return local
    runtime = shutil.which("trureturing-compiled-judge-runtime")
    if runtime is None:
        raise RuntimeError("the pinned Lean archive reader is unavailable")
    return Path(runtime).resolve().parent / "tools/scripts/worktree"


def policy(executable, *args, value):
    result = subprocess.run([executable, *args], input=json.dumps(value),
                            capture_output=True, text=True, check=False)
    if result.returncode:
        raise ValueError(result.stderr.strip())
    return result.stdout


def seed(executable, helpers, plan_path, lane):
    root = Path.cwd()
    sys.path[:0] = [str(helpers.resolve()), str(worktree_readers(root))]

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
    _, executable, helpers, plan, lane = sys.argv
    seed(executable, Path(helpers), Path(plan), int(lane))
