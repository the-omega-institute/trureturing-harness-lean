"""Exercise approved v4 routing and rollback through the installed package."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    package = Path(sys.argv[1]).resolve()
    publication = package / "bin/trureturing-compiler-publication"
    fetch = package / "bin/trureturing-lean-cache-fetch"
    source = "a" * 40
    for requested, observed, code in ((source, source, 0), (source, "b" * 40, 1),
                                      ("x" * 40, "x" * 40, 1), ("abc", "abc", 1)):
        assert subprocess.run([publication, "--match-approved-producer", requested, observed]).returncode == code

    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary).resolve()
        subprocess.run(["git", "init", "--quiet", root], check=True)
        (root / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": source}]}))
        subprocess.run(["git", "add", "lake-manifest.json"], cwd=root, check=True)
        subprocess.run(["git", "-c", "user.name=fixture", "-c", "user.email=fixture@example.invalid",
                        "commit", "--quiet", "-m", "fixture"], cwd=root, check=True)
        linked = root / "linked"
        subprocess.run(["git", "worktree", "add", "--quiet", "--detach", linked], cwd=root, check=True)
        approved = ["--approved-tag", "seed", "--approved-producer", source, "--refresh-stale"]
        env = os.environ | {"LEAN_CACHE_INDEXED": "0", "GITHUB_ACTIONS": "false",
                            "STRATALINT_ACTIONS_CACHE_SEEDED": "0", "LEAN_COMPILER_CACHE": ""}

        def invoke(arguments, **settings):
            return subprocess.run([fetch, *arguments], cwd=root, env=env | settings,
                                  capture_output=True, text=True)

        def receipt(arguments, expected_exit, status, reason, **settings):
            result = invoke(arguments, **settings)
            assert result.returncode == expected_exit, (result.stdout, result.stderr)
            row, = [json.loads(line.removeprefix("LEAN_CACHE_FETCH ")) for line in result.stdout.splitlines()
                    if line.startswith("LEAN_CACHE_FETCH ")]
            assert row["status"] == status and reason in row["reason"], row

        receipt(approved, 0, "skipped", "CI", GITHUB_ACTIONS="true")
        receipt(["--repository", str(linked), *approved], 1, "refused", "linked worktree")
        receipt(approved, 0, "skipped", "Actions supplied", STRATALINT_ACTIONS_CACHE_SEEDED="1")
        receipt(["--local-assets", str(root)], 1, "miss", "approved production refresh")

        candidate = ["--mode", "candidate", "--tag", "lean-cache-verify-v1-fixture", "--source-commit", source]
        with tempfile.TemporaryDirectory() as handoff:
            files = {key: str(Path(handoff) / key) for key in ("GITHUB_ENV", "GITHUB_OUTPUT")}
            head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
            manual = dict(GITHUB_ACTIONS="true", GITHUB_EVENT_NAME="workflow_dispatch",
                          GITHUB_REF="refs/heads/dev", STRATALINT_CACHE_SOURCE_REF="refs/heads/dev",
                          STRATALINT_CACHE_SOURCE_VALIDATED="true", STRATALINT_CACHE_SOURCE_COMMIT=head,
                          STRATALINT_CACHE_CHECKED_OUT_SHA=head)
            preparation = manual | dict(STRATALINT_CACHE_SOURCE_REF="refs/pull/1/merge",
                                        STRATALINT_CACHE_SOURCE_VALIDATED="false",
                                        STRATALINT_CACHE_TARGET_REF="refs/heads/dev", GITHUB_REF_PROTECTED="true",
                                        STRATALINT_CACHE_PR_SOURCE_VALIDATED="true")
            for invalid in (manual | {"STRATALINT_CACHE_CHECKED_OUT_SHA": source},
                            preparation | {"STRATALINT_CACHE_PR_SOURCE_VALIDATED": "false"}):
                for tag in ("lean-cache-verify-v1-fixture", "lean-cache-v2-fixture"):
                    receipt([*candidate, "--tag", tag], 1, "miss", "validated long producer source", **invalid, **files)
                assert all(not Path(path).exists() for path in files.values())
            receipt([*candidate[:-1], "0" * 40], 1, "miss", "immutable producer commit")

        # The original host reader is still the entry point for indexed or explicit rollback requests.
        host = root / "tools/scripts/worktree/lean-cache-publish.sh"
        host.parent.mkdir(parents=True)
        host.write_text('test "$1" = fetch || exit 9\nexit 24\n')
        for arguments, settings in ((approved, {"LEAN_CACHE_INDEXED": "1"}),
                                    (["--indexed", *approved], {}),
                                    (["--compatibility-reader", *approved], {}),
                                    (approved, {"LEAN_COMPILER_CACHE": "bundle"})):
            assert invoke(arguments, **settings).returncode == 24
        for arguments in ([*candidate, "--indexed"], [*candidate, "--target", "D5.A"],
                          [*candidate, "--source-ref", "refs/heads/dev"],
                          [*candidate, "--tag", "lean-cache-verify-v2-fixture"],
                          [*candidate, "--tag", "lean-cache-v3-fixture"],
                          ["--compatibility-reader", *candidate]):
            assert invoke(arguments).returncode == 24, arguments
        assert invoke(candidate, LEAN_CACHE_INDEXED="1").returncode == 24
        assert invoke(candidate, LEAN_COMPILER_CACHE="bundle").returncode == 24


if __name__ == "__main__":
    main()
