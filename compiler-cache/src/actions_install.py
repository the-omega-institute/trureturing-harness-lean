"""Stage historical Actions payloads privately; commit the released planner's decision."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import json
import os
from pathlib import Path
import sys
import tempfile
import time


def exchange(fields):
    print(json.dumps(fields, separators=(",", ":")), flush=True)
    line = sys.stdin.readline()
    if not line:
        raise ValueError("Actions shard installation closed")
    return json.loads(line)


def stage(workspace, preparation, record, plan):
    import lean_actions_shards as shards
    selected = plan["payloads"]
    registrations = shards.native_archive_paths(workspace, ["project"])["project"]
    lake = (preparation / "native" if preparation else workspace) / ".lake"
    if lake.is_symlink():
        raise ValueError("Actions shards require a private build")
    lake.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".shards-", dir=lake) as temporary:
        directory = Path(temporary)
        unpacked, target = directory / "unpacked", lake / "build"
        continuation = record["state"] == "resume"
        if target.is_symlink() or (target.exists() and not target.is_dir()):
            raise ValueError("Actions shards require a private build directory")
        if not continuation and target.is_dir() and any(target.iterdir()):
            raise ValueError("Actions shards require an empty build destination")

        def unpack(item):
            key, expected = item
            payload = workspace / shards.transport_payload(expected)
            bundled = preparation and (preparation / "shards" / payload.name).is_file()
            if bundled:
                payload = preparation / "shards" / payload.name
            actual = shards.archive_sha(payload, None) if payload.is_file() else None
            if bundled and actual != expected:
                raise ValueError("bundled preparation shard SHA-256 mismatch: " + payload.name)
            paths = set()
            if actual == expected:
                shards.extract_payload(payload, unpacked, registrations, paths)
                if not set(record["required"].get(key, ())).issubset(map(str, paths)):
                    raise ValueError("Actions payload omits a required compiler or report output")
            return key, actual, paths

        start = time.monotonic()
        verified, paths = {}, set()
        with ThreadPoolExecutor(max_workers=plan["readers"]) as workers:
            for key, actual, extracted in workers.map(unpack, sorted(selected.items())):
                verified[key] = actual
                if continuation:
                    paths.update(extracted)
        extract_seconds = time.monotonic() - start
        decision = exchange({"verified": verified})
        start = time.monotonic()
        if decision["install"]:
            if unpacked.is_dir():
                shards.check_native_products(unpacked)
            if continuation:
                shards.install_continuation(target, unpacked, paths, directory / "base")
            elif unpacked.is_dir():
                os.replace(unpacked, target)
        install_seconds = time.monotonic() - start
    return decision["result"], extract_seconds, install_seconds


def install(workspace, state, options, requested, plan_inputs):
    import lean_actions_shards as shards

    with shards.tools_install_guard(workspace):
        binding = shards.binding(workspace, state)
        record = shards.read_index(options.index, binding, state)
        if record is None:
            raise ValueError("Actions shard index missing")
        # A continuation's marker and build must change under the same writer lock.
        with shards.cache_guard(workspace) if state == "resume" else nullcontext():
            if state == "resume":
                (workspace / shards.RESUME_RECORD).unlink(missing_ok=True)
            observed = plan_inputs(workspace, record, requested)
            selected = exchange({"plan": observed, "require_complete": options.require_complete})["entries"]
            if selected["readers"]:
                with nullcontext() if state == "resume" else shards.cache_guard(workspace):
                    summary, extract_seconds, install_seconds = stage(workspace, options.preparation, record, selected)
            else:
                summary = exchange({"verified": {}})["result"]
                extract_seconds = install_seconds = 0
            if summary["write_marker"]:
                shards.write_small_record(workspace / shards.RESUME_RECORD,
                                          {"binding": binding, "owner": shards.current_owner(workspace)})
            return {"extract_seconds": round(extract_seconds, 3), "install_seconds": round(install_seconds, 3)}
