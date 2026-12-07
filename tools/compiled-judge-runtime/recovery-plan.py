"""Observe the workspace for the native compiler-layer recovery command."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib

PACKAGE = Path(sys.argv[1])
sys.path.insert(0, str(PACKAGE / "tools/scripts/worktree"))

from lean_artifact_inventory import (
    INSPECTOR, PROJECT_BUILD, REG_INSPECTOR, Module, compiler_variants,
    interface_binding, lake_configuration, lean_artifact_paths, library_globs,
    library_roots, matches_module_glob, release_roots, required_compiler_paths,
    workspace_modules,
)
from lean_compile_layers import checkout, partition, scoped_imports
from lean_cache import binary_platform


def managed_modules(root, complete):
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "D5", "Reg", "src", "Trureturing.lean"], cwd=root
    )
    sources = {Path(os.fsdecode(path)) for path in tracked.split(b"\0") if path}
    if complete:
        for source in sorted(sources):
            if ((source.parts[0] in ("D5", "Reg") or source == Path("Trureturing.lean"))
                    and source.suffix == ".lean" and not (root / source).is_file()):
                raise ValueError(f"release compiler source is absent: {source}")

    binding = interface_binding(root)
    if binding is None:
        raise ValueError("compiler recovery requires the pinned Reg interface inventory")
    interface = Path(binding["source_dir"])
    sources.update(map(Path, binding["sources"]))
    for listing in ("runtime-files.txt", "recovery-sources.txt"):
        sources.update(
            source for name in (PACKAGE / listing).read_text().splitlines()
            if (source := Path(name)).is_relative_to(INSPECTOR)
            and source.suffix == ".lean" and source.name != "lakefile.lean"
        )

    packages = {
        interface: ("leanInspectorInterface", Path(binding["build"])),
        INSPECTOR: ("leanInspector", Path("lean-inspector/producer")),
    }
    configs = {
        directory: tomllib.loads((root / directory / "lakefile.toml").read_text())
        for directory in (Path("."), Path("Reg"), REG_INSPECTOR)
    }
    for directory, config in configs.items():
        build = Path(os.path.normpath(directory / config.get("buildDir", ".lake/build")))
        packages[directory] = (config["name"], build.relative_to(PROJECT_BUILD))
    config = configs[REG_INSPECTOR]
    reg_globs = {
        pattern
        for library in config.get("lean_lib", [])
        for pattern in [*library_globs(library), *(name + ".*" for name in library_roots(library))]
    } | {exe.get("root", exe["name"]) for exe in config.get("lean_exe", [])}

    modules = {}
    for source in sorted(sources):
        if source.suffix != ".lean" or source.name == "lakefile.lean" or not (root / source).is_file():
            continue
        owner = Path("Reg") if source.parts[0] == "Reg" else Path(".")
        relative = source.relative_to("src") if source.parts[0] == "src" else source
        if source.is_relative_to(interface):
            owner, relative = interface, source.relative_to(interface)
        elif source.is_relative_to(INSPECTOR):
            owner, relative = INSPECTOR, source.relative_to(INSPECTOR)
        module = ".".join(relative.with_suffix("").parts)
        if owner == INSPECTOR and any(matches_module_glob(module, glob) for glob in reg_globs):
            owner = REG_INSPECTOR
        if module in modules:
            raise ValueError(f"ambiguous module ownership: {module}")
        package, build = packages[owner]
        modules[module] = Module(package, source, build)
    return modules


def main():
    _, _, route, stage, *targets = sys.argv
    root = Path.cwd()
    source = checkout(root)
    if route == "aggregate":
        modules = workspace_modules(root)
    else:
        modules = managed_modules(root, not targets)
    targets = targets or release_roots(modules)
    layers = partition(scoped_imports(root, modules, targets), targets)
    layer = layers[stage]
    scope = [(key, sorted(part.owned)) for key, part in layers.items()]
    identity = {"schema": 1, "source": source, "config": lake_configuration(root),
                "platform": list(binary_platform()), "stage": stage,
                "partition": hashlib.sha256(json.dumps(scope).encode()).hexdigest()}
    variants = [
        {"module": name, "build": variant.build.as_posix(),
         "allowed": sorted(map(str, lean_artifact_paths(name, variant))),
         "required": sorted(map(str, required_compiler_paths(name, variant)))}
        for name in sorted(layer.owned)
        for variant in compiler_variants(modules[name])
    ]
    json.dump({"identity": identity, "modules": len(layer.owned),
               "roots": len(layer.roots), "variants": variants}, sys.stdout)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"recover-compile-layer: {error}")
