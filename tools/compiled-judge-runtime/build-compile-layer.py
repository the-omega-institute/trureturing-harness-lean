"""Observe the pinned Lake workspace and encode an admitted compiler layer."""

import gzip
import io
import json
from pathlib import Path
import runpy
import sys
import tarfile

PACKAGE = Path(__file__).resolve().parent
VERIFY = runpy.run_path(str(PACKAGE / "verify-compile-layer.py"))
from lean_artifact_inventory import (
    PROJECT_BUILD, compiler_variants, lake_configuration, lean_artifact_paths,
    release_roots, required_compiler_paths,
)
from lean_cache import binary_platform
from lean_compile_layers import checkout, scoped_imports
from lean_release_index import MemberInput


def observe(targets):
    root = Path.cwd()
    source = checkout(root)
    modules = VERIFY["workspace_modules"](root, complete=not targets)
    targets = targets or sorted(release_roots(modules))
    graph = scoped_imports(root, modules, targets)
    rows = {}
    for name, imports in graph.items():
        module = modules[name]
        variants = []
        for variant in compiler_variants(module):
            allowed = {
                path for path in lean_artifact_paths(name, variant)
                if path.parent.parts[len(variant.build.parts):][:2] == ("lib", "lean")
                or (path.parent.parts[len(variant.build.parts):][:1] == ("ir",)
                    and path.name.removesuffix(".hash").endswith((".c", ".bc")))
            }
            variants.append({
                "allowed": sorted(map(str, allowed)),
                "required": sorted(map(str, required_compiler_paths(name, variant))),
            })
        rows[name] = {"imports": sorted(imports), "package": module.package, "variants": variants}
    json.dump({
        "source": source, "config": lake_configuration(root), "platform": binary_platform(),
        "modules": rows,
    }, sys.stdout, ensure_ascii=False)


def encode():
    plan = json.load(sys.stdin)
    hashes = {}
    with gzip.GzipFile(filename="", fileobj=sys.stdout.buffer, mode="wb", mtime=0, compresslevel=1) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|") as archive:
            for name in plan["paths"]:
                member = tarfile.TarInfo(name)
                with (PROJECT_BUILD / name).open("rb") as source:
                    member.size = source.seek(0, io.SEEK_END)
                    source.seek(0)
                    data = MemberInput(source, member.size, None)
                    archive.addfile(member, data)
                    hashes[name] = data.digest.hexdigest()
            manifest = json.dumps({"identity": plan["identity"], "files": hashes},
                                  sort_keys=True, separators=(",", ":")).encode()
            member = tarfile.TarInfo("compile-layer.json")
            member.size = len(manifest)
            archive.addfile(member, io.BytesIO(manifest))


if __name__ == "__main__":
    try:
        if sys.argv[1] == "observe":
            observe(sys.argv[2:])
        elif sys.argv[1:] == ["encode"]:
            encode()
        else:
            raise ValueError("unknown compiler layer adapter operation")
    except (OSError, ValueError) as error:
        sys.exit(f"build-compile-layer: {error}")
