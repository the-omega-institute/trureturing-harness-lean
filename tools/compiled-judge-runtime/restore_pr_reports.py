"""Load the packaged PR Report reader before the host starts its read-only transport."""

from pathlib import Path
import runpy
import sys


def main():
    root = Path.cwd()
    helpers = root / ".github/scripts"
    # The transport adds the activated worktree readers to sys.path. Import its
    # private inventory and facets first, with the same host dependencies.
    sys.path[:0] = [str(Path(__file__).resolve().parent), str(root / "tools/scripts/worktree"),
                    str(root / "tools/lean-inspector"), str(helpers)]
    import lean_artifact_inventory
    import lean_generation_facets
    runpy.run_path(str(helpers / "restore_report_progress.py"), run_name="__main__")


if __name__ == "__main__":
    main()
