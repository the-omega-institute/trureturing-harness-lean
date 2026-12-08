"""Run the pinned v4 transport for approved production and exact candidate verification archives."""
from functools import partial
from pathlib import Path
import os
import subprocess
import sys


def main():
    programs = Path(__file__).resolve().parent
    package = programs.parent
    repository = Path(sys.argv.pop(1)).resolve()
    issuer = (package / "lib/lake-seed/current-issuer").read_text().strip()
    modules = package / "lib/lake-seed" / issuer / "tools/scripts/worktree"
    sys.path[:0] = [str(programs), str(modules)]
    import approved_seed_inputs
    import lean_cache_release

    def matches(manifest, expected):
        for key, value in expected.items():
            if key == "producer_commit_sha":
                observed = manifest.get(key)
                if not isinstance(observed, str):
                    return False
                status = subprocess.run([programs / "trureturing-compiler-publication",
                                         "--match-approved-producer", value, observed]).returncode
                if status != 0:
                    return False
            elif manifest.get(key) != value:
                return False
        return True

    approved_seed_inputs.install(lean_cache_release, repository, package)
    lean_cache_release.snapshot_manifest = partial(lean_cache_release.snapshot_manifest, matches_expected=matches)
    parent_run = os.environ.pop("TRURETURING_MAINTENANCE_RUN_ID", None)
    if parent_run:
        os.environ["TRURETURING_MAINTENANCE_PARENT_RUN_ID"] = parent_run
    os.environ["TRURETURING_MAINTENANCE_SCRIPT"] = "lean-cache-publish"
    os.environ["TRURETURING_MAINTENANCE_REPOSITORY"] = str(Path.cwd())
    sys.argv[1:1] = ["fetch", "--repository", str(repository)]
    return lean_cache_release.main()


if __name__ == "__main__":
    sys.exit(main())
