"""Encode the historical Python JSON used for compiler-cache addresses."""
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


def observe_checkout(binary, directory, state):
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
    from lean_actions_shards import binding, current_owner
    from lean_cache_release import tools_install_guard
    with tools_install_guard(workspace):
        return {"binding": encode_binding(binding(workspace, state)), "owner": current_owner(workspace)}


def write_seed_wire(filename):
    json.dump(decode(filename), sys.stdout, separators=(",", ":"))


def write_report_wire(filename):
    # Match the staged workflow's text decoder and last-wins object semantics.
    with open(filename) as stream:
        sys.stdout.buffer.write(canonical(json.load(stream)).encode("ascii"))
