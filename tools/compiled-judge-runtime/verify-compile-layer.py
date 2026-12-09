"""Verify recovered compiler roots in the installed Inspector Reg workspace."""

import argparse
from functools import partial
import os
from pathlib import Path
import subprocess
import sys
import tomllib

PACKAGE = Path(__file__).resolve().parent
sys.path.insert(0, str(PACKAGE / "tools/scripts/worktree"))

from lean_artifact_inventory import (
    INSPECTOR, PROJECT_BUILD, REG_INSPECTOR, Module, interface_binding,
    library_globs, library_roots, matches_module_glob, release_roots,
)
from lean_compile_layers import STAGES, checkout, compile_roots, lake_build, partition, scoped_imports


def workspace_modules(root, *, complete):
    # Checkout supplies project sources. The native runtime admits the Inspector
    # bytes from its inventories and the interface owner validates its live pin.
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "D5", "Reg", "src", "Trureturing.lean"], cwd=root
    )
    sources = {Path(os.fsdecode(path)) for path in tracked.split(b"\0") if path}
    if complete:
        for source in sorted(sources):
            if (source.parts[0] != "src" and source.suffix == ".lean"
                    and not (root / source).is_file()):
                raise ValueError(f"release compiler source is absent: {source}")

    binding = interface_binding(root)
    if binding is None:
        raise ValueError("compiler verification requires the pinned Reg interface inventory")
    interface = Path(binding["source_dir"])
    sources.update(map(Path, binding["sources"]))
    for listing in ("runtime-files.txt", "layer-workspace-files.txt"):
        sources.update(
            source for name in (PACKAGE / listing).read_text().splitlines()
            if (source := Path(name)).is_relative_to(INSPECTOR)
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
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--artifacts", type=Path, required=True,
                        help="handoff directory already consumed by recovery")
    parser.add_argument("--stage", choices=STAGES)
    parser.add_argument("--target", action="extend", nargs="+", default=[])
    args = parser.parse_args()
    root = Path.cwd()
    try:
        source = checkout(root)
        modules = workspace_modules(root, complete=not args.target)
        targets = args.target or release_roots(modules)
        layers = partition(scoped_imports(root, modules, targets), targets)
        selection = [layers[args.stage]] if args.stage else layers.values()
        roots = sorted({name for layer in selection for name in layer.roots})
        compile_roots(root, modules, roots, no_build=True, build=partial(lake_build, writer_owned=True))
    except subprocess.CalledProcessError as error:
        return error.returncode if error.returncode >= 0 else 128 - error.returncode
    except (OSError, ValueError) as error:
        parser.exit(1, f"verify-compile-layer: {error}\n")
    print(f"LEAN_COMPILE_LAYER verified={args.stage or 'all'} source={source} roots={len(roots)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
