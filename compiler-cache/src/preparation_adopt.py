"""Transport and material installation for the compiler's PR preparation consumer.

The Actions artifact format and the read/retry contracts come from the original
PR preparation workflow. Each producer identity is submitted to the installed
Rust admission logic before the artifact can alter the checkout.
"""
import argparse
import fcntl
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import zipfile
from datetime import datetime
from urllib.parse import quote, urlencode

WORKFLOW = "lean-cache-publish.yml"


def admit(**observation):
    print(json.dumps({"observation": observation}), file=sys.__stdout__, flush=True)
    reply = json.loads(sys.stdin.readline())
    if "error" in reply:
        raise ValueError(reply["error"])
    return reply["status"]


class ActionLog:
    def write(self, text):
        if text:
            print(json.dumps({"log": text}), file=sys.__stdout__, flush=True)
        return len(text)

    def flush(self):
        sys.__stdout__.flush()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def git(root, *args):
    return subprocess.run(["git", "-C", str(root), *args], check=True,
                          capture_output=True, text=True).stdout.strip()


def api(repository, path, body=None):
    command = ["gh", "api", ("repos/" + repository + "/" + path).rstrip("/")]
    if body is not None:
        command += ["--method", "POST", "--input", "-"]
    result = subprocess.run(command, input=None if body is None else json.dumps(body),
                            check=True, capture_output=True, text=True, timeout=60)
    return json.loads(result.stdout)


class OptionalPrOptInMiss(Exception):
    """Live PR opt-in could not be established for optional adoption."""


def read_pr(repository, number, *, optional_opt_in=False):
    path = "pulls/" + str(number)
    if not optional_opt_in:
        return api(repository, path)
    command = ["gh", "api", "repos/" + repository + "/" + path, "--include"]
    try:
        result = subprocess.run(command, capture_output=True, timeout=60)
    except subprocess.TimeoutExpired:
        raise OptionalPrOptInMiss("live PR opt-in lookup timed out") from None
    # gh reserves exit 4 for missing authentication and exit 2 for cancellation.
    if result.returncode not in (0, 1):
        result.check_returncode()
    status, headers, body = included_response(result)
    response = "no HTTP status" if status is None else f"HTTP {status}"
    if (status == 429 or status is not None and 500 <= status < 600
            or status == 403 and rate_limited(headers, body)
            or status in (None, 200) and result.returncode):
        raise OptionalPrOptInMiss(f"live PR opt-in lookup unavailable: {response} (gh exit {result.returncode})")
    require(status == 200 and body is not None, f"invalid live PR opt-in response: {response}")
    try:
        return decode_api_json(body)
    except InterruptedApiRead as error:
        raise OptionalPrOptInMiss(f"live PR opt-in lookup unavailable: {error}") from None


def rate_limited(headers, body):
    for header in headers.splitlines():
        name, _, value = header.partition(b":")
        if name.lower() == b"x-ratelimit-remaining" and value.strip() == b"0":
            return True
        if name.lower() == b"retry-after" and value.strip():
            return True
    try:
        value = json.loads(body or b"")
    except (json.JSONDecodeError, UnicodeDecodeError):
        return False
    message = value.get("message") if isinstance(value, dict) else None
    return isinstance(message, str) and re.search(
        r"\b(?:rate limit exceeded|exceeded a (?:secondary )?rate limit)\b", message, re.IGNORECASE) is not None


def receipt(status, identity, **fields):
    value = dict(status=status, source=identity, **fields)
    print("LEAN_PR_CACHE " + json.dumps(value, sort_keys=True), flush=True)
    return value


def artifact_name(identity, *, sharded=False):
    prefix = "lean-pr-preparation-shards-v1-" if sharded else "lean-pr-preparation-"
    return prefix + identity["pr"] + "-" + identity["head"]


def native_paths(root, registration_root, layers):
    """Expand the same registered paths used by Actions native cache transport."""
    paths = set()
    for patterns in actions.native_archive_paths(registration_root, layers).values():
        for pattern in patterns:
            for path in root.glob(pattern):
                paths.add(path.relative_to(root))
    return sorted(path for path in paths if not any(parent in paths for parent in path.parents))


class InterruptedApiRead(ValueError):
    """The API response could not be read to completion."""


def included_response(result):
    # gh prints the status line before the headers and body, including on HTTP errors.
    headers, separator, body = result.stdout.replace(b"\r\n", b"\n").partition(b"\n\n")
    line, _, headers = headers.partition(b"\n")
    status_line = re.fullmatch(rb"HTTP/\d+(?:\.\d+)? ([1-5]\d\d)(?: .*)?",
                              line)
    status = int(status_line[1]) if status_line else None
    return status, headers, body if separator else None


def decode_api_json(body):
    if not body.strip():
        raise InterruptedApiRead("HTTP 200 with empty body")
    try:
        return json.loads(body.decode("utf-8"))
    except json.JSONDecodeError as error:
        tail = error.doc[error.pos:].rstrip()
        if (not tail or error.msg.startswith("Unterminated string")
                or error.msg == "Expecting value" and any(word.startswith(tail) for word in ("true", "false", "null", "-"))):
            raise InterruptedApiRead("HTTP 200 with truncated JSON") from None
        raise ValueError(f"HTTP 200 with invalid JSON at character {error.pos}") from None
    except UnicodeDecodeError as error:
        if error.reason == "unexpected end of data" and error.end == len(body):
            raise InterruptedApiRead("HTTP 200 with truncated JSON encoding") from None
        raise ValueError("HTTP 200 with invalid JSON encoding") from None


def association_response(result):
    status, _, body = included_response(result)
    if status in (500, 502, 503, 504):
        raise InterruptedApiRead(f"HTTP {status} (gh exit {result.returncode})")
    if status is not None and status != 200:
        raise ValueError(f"HTTP {status} (gh exit {result.returncode})")
    if result.returncode and (status == 200 or not result.stdout):
        transport = re.search(rb"(?:^|: )(unexpected EOF|connection reset by peer|i/o timeout|TLS handshake timeout)$",
                              result.stderr.strip())
        if transport:
            response = "HTTP 200" if status == 200 else "no HTTP status"
            raise InterruptedApiRead(f"{response} (gh exit {result.returncode}): {transport[1].decode('ascii')}")
    require(status is not None, f"no HTTP status (gh exit {result.returncode})")
    require(body is not None and not result.returncode, f"HTTP 200 response incomplete (gh exit {result.returncode})")
    value = decode_api_json(body)
    require(isinstance(value, list) and all(isinstance(pr, dict) for pr in value),
            "HTTP 200 with invalid API listing")
    return value


def association_page(repository, path, page):
    command = ["gh", "api", "repos/" + repository + "/" + path, "--include"]
    deadline = time.monotonic() + 60
    delay = 0.25
    for attempt in (1, 2):
        try:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise ValueError("page deadline exceeded")
            return association_response(subprocess.run(command, capture_output=True, timeout=remaining))
        except (InterruptedApiRead, subprocess.TimeoutExpired) as error:
            reason = "gh timed out" if isinstance(error, subprocess.TimeoutExpired) else str(error)
            detail = f"commit PR association page {page}, attempt {attempt}: {reason}"
            if attempt == 2 or time.monotonic() + delay >= deadline:
                raise ValueError(detail) from None
            print("PR_CACHE_RETRY " + detail, file=sys.stderr)
            time.sleep(delay)
        except ValueError as error:
            raise ValueError(f"commit PR association page {page}, attempt {attempt}: {error}") from None


def paged(repository, path, field=None, *, read_association=False):
    rows, page = [], 1
    while True:
        page_path = path + ("&" if "?" in path else "?") + urlencode(dict(per_page=100, page=page))
        value = association_page(repository, page_path, page) if read_association else api(repository, page_path)
        batch = value[field] if field else value
        require(isinstance(batch, list), "invalid API listing: " + path)
        rows.extend(batch)
        if len(batch) < 100:
            return rows
        page += 1


def consumer_context(root, *, require_pr_opt_in=False):
    event = json.loads(pathlib.Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    repository, kind = os.environ["GITHUB_REPOSITORY"], os.environ["GITHUB_EVENT_NAME"]
    checkout, ref = git(root, "rev-parse", "HEAD"), os.environ["GITHUB_REF"]
    if kind == "pull_request":
        require(checkout == os.environ["GITHUB_SHA"] and ref == "refs/pull/" + str(event["number"]) + "/merge",
                "source consumer event checkout mismatch")
        source = event["pull_request"]
        parents = git(root, "show", "-s", "--format=%P", "HEAD").split()
        require(len(parents) == 2 and parents[1] == source["head"]["sha"], "consumer M parents differ from event H")
        pr = read_pr(repository, event["number"], optional_opt_in=require_pr_opt_in)
        require(pr["number"] == event["number"], "source PR identity differs")
        require(pr["state"] == "open" and pr["head"]["sha"] == source["head"]["sha"]
                and pr["base"]["ref"] == source["base"]["ref"], "source PR head or target changed, or is closed")
        if require_pr_opt_in and not any(label.get("name") == "lean-cache-produce"
                                         for label in pr.get("labels", [])):
            return None
        merged = False
    elif kind == "push" or kind == "workflow_dispatch" and actions.manual_source_is_valid():
        if kind == "push":
            require(checkout == os.environ["GITHUB_SHA"] == event["after"] and ref == event["ref"],
                    "target consumer event checkout mismatch")
        else:
            require(checkout == os.environ["STRATALINT_CACHE_CHECKED_OUT_SHA"], "manual consumer checkout mismatch")
        require(re.fullmatch(r"refs/heads/(dev|integration-[A-Za-z0-9._/-]+)", ref), "invalid target consumer ref")
        prs = paged(repository, "commits/" + checkout + "/pulls", read_association=True)
        matching = [pr for pr in prs if pr.get("merged_at") and pr.get("merge_commit_sha") == checkout
                    and "refs/heads/" + pr["base"]["ref"] == ref
                    and pr["base"]["repo"]["full_name"] == repository]
        if not matching:
            return None
        require(len(matching) == 1, "ambiguous merged PR for event checkout")
        pr = api(repository, "pulls/" + str(matching[0]["number"]))
        require(pr.get("merged") is True and pr["merge_commit_sha"] == checkout
                and "refs/heads/" + pr["base"]["ref"] == ref, "actual merge does not bind target checkout")
        merged = True
    else:
        return None
    target = "refs/heads/" + pr["base"]["ref"]
    require(pr["base"]["repo"]["full_name"] == repository, "foreign PR target")
    require(re.fullmatch(r"refs/heads/(dev|integration-[A-Za-z0-9._/-]+)", target), "invalid PR target")
    require(api(repository, "branches/" + quote(pr["base"]["ref"], safe=""))["protected"] is True,
            "consumer target is not protected")
    return dict(repository=repository, pr=str(pr["number"]), head=pr["head"]["sha"], target_ref=target,
                checkout=checkout, merged=merged)


def download(repository, artifact_id, destination):
    command = ["gh", "api", "repos/" + repository + "/actions/artifacts/" + str(artifact_id) + "/zip"]
    for attempt in (1, 2):
        try:
            with destination.open("wb") as stream:
                subprocess.run(command, stdout=stream, stderr=subprocess.PIPE, check=True)
            return
        except subprocess.CalledProcessError as error:
            interrupted = re.search(
                rb"(?:^|: )(unexpected EOF|connection timed out|connection reset by peer|i/o timeout|TLS handshake timeout)$",
                (error.stderr or b"").strip(),
            )
            if attempt == 2 or interrupted is None:
                raise
            print(f"PR_CACHE_RETRY artifact {artifact_id}: {interrupted[1].decode('ascii')}", file=sys.stderr)


def require_target_ancestor(repository, ancestor, target, reason):
    if ancestor == target:
        return
    # The history endpoint can establish ancestry without computing changed files.
    history = api(repository, "commits?" + urlencode({"sha": target, "per_page": 100}))
    require(isinstance(history, list) and history and history[0].get("sha") == target,
            "commit history does not bind the protected target")
    if any(commit.get("sha") == ancestor for commit in history):
        return
    comparison = api(repository, "compare/" + ancestor + "..." + target)
    require(comparison["merge_base_commit"]["sha"] == ancestor, reason)


def validate_preparation(root, value, context, artifact, *, sharded=False, require_pr_opt_in=False):
    # Validate identifiers before using them as API addresses.
    admit(operation="identity", value=value, context=context)
    source, runtime = value["source"], value["runtime"]
    repository = source["repository"]
    producer = api(repository, "actions/runs/" + runtime["run"] + "/attempts/" + runtime["attempt"])
    admit(operation="producer", source=source, runtime=runtime, producer=producer)
    detail = api(repository, "actions/artifacts/" + str(artifact["id"]))
    status = admit(operation="artifact", source=source, runtime=runtime, producer=producer,
                   artifact=artifact, detail=detail, sharded=sharded)
    if status == "not-ready":
        receipt(status, source, runtime=runtime, artifact=artifact["id"], reason="producer attempt has not succeeded")
        return None
    created = datetime.fromisoformat(artifact["created_at"].replace("Z", "+00:00"))
    start = datetime.fromisoformat(producer["run_started_at"].replace("Z", "+00:00"))
    end = datetime.fromisoformat(producer["updated_at"].replace("Z", "+00:00"))
    require(start <= created <= end, "artifact does not belong to producer attempt interval")
    target = api(repository, "branches/" + quote(source["target_ref"].removeprefix("refs/heads/"), safe=""))
    require(target.get("protected") is True, "producer target is not protected")
    target_head = target.get("commit", {}).get("sha")
    require(isinstance(target_head, str) and re.fullmatch(r"[0-9a-f]{40}", target_head),
            "protected target has no commit identity")
    require_target_ancestor(repository, source["base"], target_head, "B is not in the target history")
    optional = require_pr_opt_in and not context["merged"]
    pr = read_pr(repository, source["pr"], optional_opt_in=optional)
    admit(operation="pr", source=source, pr=pr, merged=context["merged"])
    attempt = api(repository, "actions/runs/" + source["source_run"] + "/attempts/" + source["source_attempt"])
    admit(operation="source-attempt", source=source, attempt=attempt)
    if optional and not any(label.get("name") == "lean-cache-produce" for label in pr.get("labels", [])):
        raise OptionalPrOptInMiss("PR is no longer opted-in for preparation")
    commit = api(repository, "git/commits/" + source["merge"])
    require(commit["sha"] == source["merge"] and [p["sha"] for p in commit["parents"]] ==
            [source["base"], source["head"]], "prepared M parents are not B,H")
    require_target_ancestor(repository, runtime["sha"], target_head, "producer runtime is outside target history")
    current = dict(partition=actions.partition_path(root), elan_key=actions.elan_key(root))
    prepared = {key: value[key] for key in current}
    if prepared != current:
        receipt("incompatible", source, runtime=runtime, artifact=artifact["id"],
                reason="preparation native partition or toolchain mismatch", prepared=prepared, current=current)
        return None
    return source, runtime


def retired_report_path(path):
    if path.parts[:3] == (".lake", "build", "stratalint") and len(path.parts) > 3:
        return path.parts[3].startswith("raw-lean-report.json")
    if path.parts[:3] != (".lake", "build", "lean-inspector") or len(path.parts) < 4:
        return False
    return path.parts[3].startswith("report.zip") or path.parts[3] == "inputs.json"


def unpack(root, archive_path, directory, *, dependency_only=False):
    names = set()
    files = []
    layers = ("dependency",) if dependency_only else actions.LAYERS
    directories = ("packages",) if dependency_only else ("packages", "build")
    allowed_roots = tuple(".lake/" + name for name in directories)

    def checked_members(archive):
        for member in archive:
            path = pathlib.PurePosixPath(member.name)
            require(member.name not in names, "duplicate native archive member")
            require(not path.is_absolute() and ".." not in path.parts and any(
                member.name == prefix or member.name.startswith(prefix + "/") for prefix in allowed_roots),
                "native archive member outside cache roots")
            names.add(member.name)
            if retired_report_path(path):
                continue
            if not member.isdir():
                files.append(pathlib.Path(member.name))
            yield member

    with tarfile.open(archive_path, "r:gz") as archive:
        archive.extractall(directory, members=checked_members(archive), filter="data")
    selected = set(native_paths(directory, root, layers))
    require(selected, "empty native preparation")
    for relative in files:
        require(relative in selected or any(parent in selected for parent in relative.parents),
                "native archive member outside registered membership: " + str(relative))
    for name in directories:
        source = directory / ".lake" / name
        require(source.is_dir() and not source.is_symlink(), "missing native preparation directory: " + name)


def install_native(root, directory):
    lake = root / ".lake"
    require(not lake.is_symlink(), "native preparation requires a private .lake directory")
    lake.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".adopt-", dir=lake) as scratch:
        stage = pathlib.Path(scratch)
        backup = stage / "previous"
        backup.mkdir()
        names = ("packages", "build")
        for name in names:
            shutil.move(directory / ".lake" / name, stage / name)
        saved, installed = [], []
        try:
            for name in names:
                target = lake / name
                if target.is_symlink() or target.exists():
                    target.rename(backup / name)
                    saved.append(name)
                (stage / name).rename(target)
                installed.append(name)
        except OSError:
            for name in reversed(installed):
                (lake / name).rename(stage / name)
            for name in reversed(saved):
                (backup / name).rename(lake / name)
            raise


def restore_project(root, directory, cache_action, identity, runtime):
    import lean_actions_shards as shards

    try:
        index = shards.read_index(directory / "project.json", shards.binding(root, "complete"), "complete")
    except shards.IncompatibleShardBinding:
        return False
    owner = dict(commit=identity["merge"], ref=identity["target_ref"], run=runtime["run"], attempt=runtime["attempt"])
    require(index is not None and index["owner"] == owner, "preparation index owner differs from validated source")
    packed = directory / "shards"
    expected = {digest + ".tar.gz" for digest in index["entries"].values()}
    bundled = {path.name for path in packed.iterdir()} if packed.is_dir() else set()
    require(bundled <= expected, "preparation contains an unreferenced shard")
    if bundled == expected:
        return shards.install(root, index, require_complete=True, preparation=directory,
                              payload_directory=packed)["complete"]
    # Earlier artifacts can still carry references to Actions cache entries.
    with tempfile.TemporaryFile(mode="w+", encoding="utf-8") as output:
        result = subprocess.run([*cache_action, "restore-preparation", str(directory)], stdout=output)
        output.seek(0)
        for line in output:
            sys.stdout.write(line)
    if result.returncode == 3:
        return False
    result.check_returncode()
    return True


def adopt(root, cache_action=None, *, require_pr_opt_in=False):
    record = root / "build/lean-cache/pr-adopted.json"
    record.unlink(missing_ok=True)
    actions.output(dict(adopted=False))
    try:
        context = consumer_context(root, require_pr_opt_in=require_pr_opt_in)
    except OptionalPrOptInMiss as miss:
        return receipt("miss", None, reason=str(miss))
    if context is None:
        reason = ("PR is not opted-in for preparation" if require_pr_opt_in
                  and os.environ["GITHUB_EVENT_NAME"] == "pull_request"
                  else "no matching merged PR at event checkout")
        return receipt("miss", None, reason=reason)
    repository = context["repository"]
    candidates = []
    variants = (True, False) if cache_action else (False,)
    for sharded in variants:
        name = artifact_name(context, sharded=sharded)
        rows = paged(repository, "actions/artifacts?" + urlencode(dict(name=name)), "artifacts")
        candidates.extend((row, sharded) for row in rows if row["name"] == name and row["expired"] is False)
    for artifact, sharded in sorted(candidates, key=lambda candidate: candidate[0]["id"], reverse=True):
        with tempfile.TemporaryDirectory(prefix="lean-pr-preparation-") as temporary:
            directory = pathlib.Path(temporary)
            artifact_zip = directory / "artifact.zip"
            download_started = time.monotonic()
            download(repository, artifact["id"], artifact_zip)
            downloaded_bytes = artifact_zip.stat().st_size
            download_seconds = time.monotonic() - download_started
            unpack_started = time.monotonic()
            with zipfile.ZipFile(artifact_zip) as archive:
                names = archive.namelist()
                native_members = {"native.tar.gz", "preparation.json"}
                require(sharded == ("project.json" in names) and len(set(names)) == len(names)
                    and native_members <= set(names) and all(
                    name in native_members or sharded and (name == "project.json"
                        or re.fullmatch(r"shards/[0-9a-f]{64}\.tar\.gz", name))
                    for name in names), "invalid preparation artifact members")
                archive.extractall(directory)
            # The native archive is the only input needed after validation.  Keep
            # the downloaded zip from occupying another full cache-sized copy
            # while the native payload is staged and unpacked.
            artifact_zip.unlink()
            value = json.loads((directory / "preparation.json").read_text())
            try:
                validated = validate_preparation(root, value, context, artifact, sharded=sharded,
                                                 require_pr_opt_in=require_pr_opt_in)
            except OptionalPrOptInMiss as miss:
                return receipt("miss", context, reason=str(miss))
            if validated is None:
                continue
            identity, runtime = validated
            if sharded and not restore_project(root, directory, cache_action, identity, runtime):
                receipt("unavailable", identity, runtime=runtime, artifact=artifact["id"],
                        reason="preparation project material is incompatible or unavailable")
                continue
            unpack(root, directory / "native.tar.gz", directory / "native", dependency_only=sharded)
            install_native(root, directory / "native")
            unpack_seconds = time.monotonic() - unpack_started
        actions.stamp_restored_dependency(root, actions.actions_keys(root))
        actions.write_small_record(record, dict(run=os.environ["GITHUB_RUN_ID"], attempt=os.environ["GITHUB_RUN_ATTEMPT"],
            repository=str(root.resolve()), checkout=context["checkout"], ref=os.environ["GITHUB_REF"],
            artifact=artifact["id"], merged=context["merged"]))
        actions.output(dict(adopted=True))
        if sharded:
            actions.output(dict(sharded=True))
        actions.output(dict(STRATALINT_ACTIONS_CACHE_SEEDED="0"), "GITHUB_ENV")
        return receipt("adopted", identity, runtime=runtime, artifact=artifact["id"],
                       downloaded_bytes=downloaded_bytes, download_seconds=round(download_seconds, 3),
                       unpack_seconds=round(unpack_seconds, 3),
                       checkout=context["checkout"], actual_merge=context["checkout"] if context["merged"] else None)
    return receipt("miss", context, reason="no unexpired preparation from a successful producer")


def main(args):
    try:
        root = args.root.resolve()
        guard = os.open(root, os.O_RDONLY)
        try:
            fcntl.flock(guard, fcntl.LOCK_EX)
            adopt(root, args.cache_action, require_pr_opt_in=args.require_pr_opt_in)
        finally:
            os.close(guard)
    except (OSError, ValueError, KeyError, TypeError, tarfile.TarError, zipfile.BadZipFile, subprocess.SubprocessError) as error:
        print("PR_CACHE_ERROR " + str(error), file=sys.stderr)
        if isinstance(error, subprocess.CalledProcessError) and error.stderr:
            print(error.stderr, file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    binary = pathlib.Path(sys.argv.pop(1)).resolve()
    sys.stdout = ActionLog()
    parser = argparse.ArgumentParser(prog=binary.name + " adopt-preparation")
    parser.add_argument("root", type=pathlib.Path)
    parser.add_argument("--cache-action", nargs=2)
    parser.add_argument("--require-pr-opt-in", action="store_true")
    args = parser.parse_args()
    sys.path.insert(0, str(binary.parent.parent / "lib/checkpoint/tools/scripts/worktree"))
    import lean_actions as actions

    raise SystemExit(main(args))
