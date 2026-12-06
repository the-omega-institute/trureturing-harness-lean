"""Bind the installed cache issuer's inventory and checked report packer."""
import json
from pathlib import Path
import shutil
import sys

package, repository = map(Path, sys.argv[1:])
sys.path.insert(0, str(package / "tools/scripts/worktree"))
import lean_module_cache as cache
from lean_module_shards import report_paths

request = json.load(sys.stdin)
members = request["members"]
modules, targets = cache.checkout_targets(
    repository, kind="report", requested=members, report_modules=request.get("report_modules"),
)
if "restore" in request:
    restore = request["restore"]

    class DownloadedShard:
        def download(self, row, destination):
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
