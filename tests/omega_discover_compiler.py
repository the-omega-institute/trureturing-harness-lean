"""Check the bounded discovery command and its cache marker side effects."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

exe = Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as temporary:
    root = Path(temporary)
    document = root / "chrono-host-release"
    document.write_text("""#!/usr/bin/env python3
import json, os, sys, time
mode = os.environ["CASE"]
if sys.argv[1] == "source-tag-history":
    assert sys.argv[2:] == ["the-omega-institute/trureturing", "dev", "lean-modules-"]
    if mode == "timeout": time.sleep(15)
    if mode == "empty": sys.exit(0)
    if mode == "history-error": sys.exit(2)
    for c in "ab":
        print("bad-sha" if mode == "bad-source" else c*40, flush=True)
        if c == "b": sys.exit(2 if mode == "late-error" else 0)
        if not sys.stdin.readline(): break
    sys.exit(0)
assert sys.argv[1:3] == ["release-document", "the-omega-institute/trureturing"]
_, _, _, tag, ms = sys.argv
assert 0 < int(ms) <= 21600000
if mode == "document-error": sys.exit(2)
if tag.endswith("a"*40):
    print("null")
else:
    index = {"name":"index.json","digest":"0"*64, "state":"uploaded", "size":1}
    if mode == "label": index["label"] = "verified-compiler-index"
    if mode == "bad-index": index["size"] = 0
    print(json.dumps({"tag_name":tag,"draft":False,"id":1,"assets":[index]}))
""")
    gh = root / "gh"
    gh.write_text("""#!/usr/bin/env python3
import json, os, sys
mode=os.environ["CASE"]
assert sys.argv[1:] == ["api","repos/the-omega-institute/trureturing/git/ref/heads/lean-modules-published"]
assert mode in ("historical","other","missing","bad-marker","gh-error","late-error")
if mode in ("missing","gh-error"):
    print(json.dumps({"status":404 if mode=="missing" else 503}))
    sys.exit(1)
print(json.dumps({"ref":"wrong" if mode=="bad-marker" else "refs/heads/lean-modules-published",
                  "object":{"sha":("c" if mode in ("other","late-error") else "b")*40}}))
""")
    document.chmod(0o755)
    gh.chmod(0o755)
    marker = root / "compiler-version"
    for mode, seconds, code, writes in [
        ("label", "0008", 0, True), ("historical", "8", 0, True),
        ("empty", "8", 0, False), ("other", "8", 0, False), ("missing", "8", 0, False),
        ("late-error", "8", 1, False), ("bad-marker", "8", 1, False), ("history-error", "8", 1, False),
        ("document-error", "8", 1, False), ("gh-error", "8", 1, False),
        ("bad-index", "8", 1, False), ("bad-source", "8", 1, False),
        ("timeout", "1", 1, False), ("label", "0", 1, False),
        ("label", "+8", 1, False), ("label", "21601", 1, False),
    ]:
        marker.write_bytes(b"previous bytes\n")
        env = os.environ | {"PATH": str(root) + os.pathsep + os.environ["PATH"], "CASE": mode,
                            "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS": seconds}
        result = subprocess.run([exe, "write-compiler-version", marker], env=env, capture_output=True, timeout=8)
        assert result.returncode == code, (mode, result)
        expected = ("lean-modules-" + "b"*40 + "\n").encode() if writes else b"previous bytes\n"
        assert marker.read_bytes() == expected, mode
    marker.unlink()
    env = os.environ | {"CASE":"empty","PATH":str(root)+os.pathsep+os.environ["PATH"]}
    subprocess.run([exe,"write-compiler-version",marker],env=env,check=True)
    assert not marker.exists()
