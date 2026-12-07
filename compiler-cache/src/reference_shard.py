"""Bind the installed cache issuer's inventory and checked report packer."""
import json
import os
from pathlib import Path
import shutil
import sys

package, repository = map(Path, sys.argv[1:])
sys.path.insert(0, str(package / "tools/scripts/worktree"))
import lean_module_cache as cache
from lean_module_shards import report_paths

request = json.load(sys.stdin)
members = request["members"]


def checkout(identities=None):
    return cache.checkout_targets(
        repository, kind="report", requested=members, report_modules=request.get("report_modules"),
        source_identities=identities,
    )


def interface_identities():
    # The protected interface issuer validates all seven inputs against this
    # immutable release before publishing either supported source directory.
    manifest = json.loads((repository / "Reg/lake-manifest.json").read_bytes())
    entries = [row for row in manifest["packages"] if row["name"] == "leanInspectorInterface"]
    if len(entries) != 1 or entries[0].get("type") != "path" or entries[0].get("dir") != "../tools/lean-inspector-interface":
        return {}
    binding = cache.inventory.interface_binding(repository)
    if not binding or binding["revision"] != "544709d4b6a925d37fe13c194c3aa262812b5f29" or binding["build"] != "lean-inspector/interface":
        return {}
    legacy = Path("tools/lean-inspector-interface")
    released = Path(".lake/packages/trureturing-interface-inventory/inspector-164")
    source = Path(binding["source_dir"])
    if source not in (legacy, released) or binding["config_dir"] != binding["source_dir"]:
        return {}
    alternate = released if source == legacy else legacy
    return {Path(path): alternate / Path(path).relative_to(source) for path in binding["sources"]}


reviewed = request.get("reviewed", False)
if reviewed:
    # The selected release predates report_modules and source_identities.
    modules, targets = cache.checkout_targets(repository, kind="report", requested=members)
else:
    modules, targets = checkout()
if "key_options" in request:
    wanted = request["key_options"]
    alternate = {}
    if any(targets[name]["key"] != key for name, key in wanted.items()):
        identities = interface_identities()
        if identities:
            _, alternate = checkout(identities)
    print(json.dumps({name: (targets[name]["key"], alternate.get(name, {}).get("key")) for name in wanted}))
    sys.exit(0)

if "restore" in request:
    restore = request["restore"]
    if restore["published_aliases"]:
        identities = interface_identities()
        if not identities:
            raise ValueError("missing published interface source binding")
        _, alternate = checkout(identities)
        for name in restore["published_aliases"]:
            if alternate[name]["key"] != restore["index"]["targets"][name]["key"]:
                raise ValueError("published interface report key changed")
            targets[name] = alternate[name]

    class DownloadedShard:
        def download(self, row, destination):
            if reviewed and row != restore["index"]["shards"]["scope"]:
                raise ValueError("unregistered shard request")
            if reviewed:
                os.link(restore["archive"], destination)
            else:
                shutil.copyfile(restore["archive"], destination)

    hits = cache.restore_artifacts(
        repository, modules, targets, restore["index"], set(members), DownloadedShard(),
        repository / ".lake/build", "report", report_candidates=restore["candidates"],
    )
    print(json.dumps(sorted(hits)))
    sys.exit(0)

revision, _ = cache.publication_mathlib(repository)


def pack(selection, destination):
    fingerprint = cache.shard_fingerprint(revision, targets, selection, "report")
    return cache.pack_shard(repository, modules, selection, Path(destination), fingerprint, kind="report")


inventory = {
    "schema": cache.SCHEMA,
    "targets": {name: targets[name]["key"] for name in members},
    "compiler": {
        name: str(cache.inventory.compiler_path(name, modules[name], "lib/lean", "olean"))
        for name in request["dependencies"]
    },
    "local": [str(path) for name in members for path in report_paths(name)],
}
print(json.dumps([inventory, pack(members, request["full"]), pack(request["kept"], request["partial"])]))
