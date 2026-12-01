"""Exercise compiler publication evidence at the native command boundary."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

exe = Path(sys.argv[1]).resolve()
tag = "lean-modules-" + "d" * 40
digest = "sha256:" + "a" * 64
index = {"name": "index.json", "digest": digest, "size": 128 * 1024**2, "state": "uploaded"}
verified = dict(index, label="verified-compiler-index")
published = {"name": "published.json", "state": "uploaded"}


def release(*assets, **fields):
    return {"id": 17, "tag_name": tag, "draft": False, "assets": list(assets), **fields}


def check(payload, expected, version=tag):
    result = subprocess.run([exe, "compiler-index-evidence", version], input=json.dumps(payload),
                            text=True, capture_output=True)
    if expected is None:
        assert result.returncode == 1 and not result.stdout, (result, payload)
    else:
        assert (result.returncode, result.stdout) == (0, expected + "\n"), (result, payload)


for payload in [None, release(), release(verified, draft=True), release(verified, prerelease=True),
                release(dict(verified, state="new")), release(verified, dict(index, state="new"))]:
    check(payload, "unpublished")

for asset in [index, dict(index, label="verified-report-index"), dict(index, size=1)]:
    check(release(asset), "check-marker")
check(release(index, dict(published, state="new")), "check-marker")

for raw in [digest, digest.removeprefix("sha256:")]:
    evidence = json.dumps({"index_digest": raw, "version": tag}, separators=(",", ":"), sort_keys=True)
    promotion = dict(published, digest="sha256:" + hashlib.sha256(evidence.encode()).hexdigest())
    check(release(dict(index, digest=raw), promotion), "published")
    check(release(dict(index, digest=raw), dict(promotion, digest=digest)), None)
check(release(verified, published), "published")
check(release(verified, {"name": "published.json"}), "published")
check(release(index, published), None)

for asset in [dict(verified, size=0), dict(verified, size=index["size"] + 1),
              dict(verified, digest=digest.upper()), dict(verified, digest="a" * 63)]:
    check(release(asset), None)
check(release(index, tag_name=tag+"-report"), None)
check(None, None, tag+"-report")
check({key: value for key, value in release(index).items() if key != "id"}, None)
