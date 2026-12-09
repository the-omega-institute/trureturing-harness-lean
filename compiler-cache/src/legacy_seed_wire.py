"""Decode historical Python JSON and expose the exact canonical bytes used for cache addresses."""
import json
import sys


def distinct(fields):
    result = {}
    for key, value in fields:
        if key in result:
            raise ValueError("duplicate Actions shard index field")
        result[key] = value
    return result


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def encode_binding(binding):
    # Preserve Python's canonical values while Rust selects the addressed fields.
    fields = None
    if isinstance(binding, dict):
        fields = {key: canonical(key) + ":" + canonical(value) for key, value in binding.items()}
    return {"canonical": canonical(binding), "fields": fields, "has_runtime": "runtime" in binding}


def decode(filename):
    limit = 32 * 1024 * 1024
    with open(filename, "rb") as stream:
        raw = stream.read(limit + 1)
    if len(raw) > limit:
        raise ValueError("Actions shard index too large")
    record = json.loads(raw, object_pairs_hook=distinct)
    binding = record["binding"]
    record["binding"] = encode_binding(binding)
    for name, group in record["layout"].items():
        record["layout"][name] = [canonical(group), group]
    return record


def open_workspace(binary, directory):
    import os
    from pathlib import Path
    import subprocess

    workspace = Path(directory).resolve()
    profile = workspace / "Meta/checkpoint-workspace"
    if not (workspace / "Meta/tools-release.json").is_file() and (profile / "mise.toml").is_file():
        # The release-seed action registers this workspace for its checkpoint reader.
        # Complete snapshot keys include both Inspector packages' Lake configuration.
        subprocess.run([
            "mise", "-C", str(profile), "exec", "http:trureturing-compiled-judge-runtime", "--",
            "trureturing-compiled-judge-runtime", "--host-root", str(workspace), "register-workspace",
        ], check=True, stdout=sys.stderr, env=os.environ | {
            "MISE_OVERRIDE_CONFIG_FILENAMES": "mise.toml",
            "MISE_CEILING_PATHS": str(profile.parent),
            "MISE_TRUSTED_CONFIG_PATHS": os.pathsep.join(map(str, (profile, workspace / ".config/mise/conf.d"))),
            "MISE_ACTIVATE_AGGRESSIVE": "1",
        })

    scripts = Path(binary).resolve().parent.parent / "lib/checkpoint/tools/scripts/worktree"
    sys.path.insert(0, str(scripts))
    return workspace


def observe_checkout(binary, directory, state):
    workspace = open_workspace(binary, directory)
    from lean_actions_shards import binding, current_owner
    from lean_cache_release import tools_install_guard
    with tools_install_guard(workspace):
        return {"binding": encode_binding(binding(workspace, state)), "owner": current_owner(workspace)}


def plan_inputs(workspace, record, requested):
    from lean_artifact_inventory import import_closure, project_imports, workspace_modules

    scope = requested
    if requested:
        modules = workspace_modules(workspace)
        scope = sorted(import_closure(project_imports(workspace, modules), requested))
    return {"entries": record["entries"], "layout": record["layout"], "scope": scope}


def observe_plan(binary, directory, state, args, installer=None):
    import argparse
    from pathlib import Path

    parser = argparse.ArgumentParser()
    parser.add_argument("--index", type=Path, required=True)
    targets = parser.add_mutually_exclusive_group()
    targets.add_argument("--target", action="append")
    targets.add_argument("--targets-file", type=Path)
    if installer:
        parser.add_argument("--preparation", type=Path)
        parser.add_argument("--require-complete", action="store_true")
    options = parser.parse_args(args)
    requested = options.targets_file.read_text(encoding="utf-8").split() if options.targets_file else options.target
    if installer and options.preparation and (requested is not None or state != "complete"):
        parser.error("preparation requires a complete, unscoped install")
    workspace = open_workspace(binary, directory)
    if installer:
        return installer(workspace, state, options, requested, plan_inputs)
    from lean_actions_shards import binding, read_index
    from lean_cache_release import tools_install_guard

    with tools_install_guard(workspace):
        record = read_index(options.index, binding(workspace, state), state)
        if record is None:
            raise ValueError("Actions shard index missing")
        return plan_inputs(workspace, record, requested)


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] in {"restore-plan", "install"}:
        installer = install if sys.argv[1] == "install" else None
        result = observe_plan(*sys.argv[2:5], sys.argv[5:], installer)
    elif len(sys.argv) == 2:
        result = decode(sys.argv[1])
    else:
        result = observe_checkout(*sys.argv[1:])
    print(json.dumps(result, separators=(",", ":")))
