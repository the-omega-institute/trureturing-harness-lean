"""Serve the same catalog responses to urllib and the fixture's curl command."""
import json
import os
import re
import sys
from email.message import Message
from io import BytesIO
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import OpenerDirector


def exchange(method, url, headers, data, timeout):
    trace = Path(os.environ["CATALOG_TRACE"])
    rows = trace.read_text().splitlines() if trace.exists() else []
    sequence = json.loads(os.environ["CATALOG_RESPONSES"])
    releases = "https://api.github.com/repos/the-omega-institute/trureturing/releases"
    assert method in ("GET", "POST")
    assert headers.get_all("Authorization") == ["Bearer local-fixture"]
    assert headers.get_all("Accept") == ["application/vnd.github+json"]
    assert headers.get_all("User-Agent") == ["trureturing-generation"]
    assert 0 < timeout <= min(120, int(os.environ["STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS"]))
    if method == "POST":
        assert url == releases and data is not None
        assert headers.get_all("Content-Type") == ["application/json"]
    else:
        assert re.fullmatch(re.escape(releases) + r"/tags/lean-modules-[0-9a-f]{40}", url)
        assert data is None
    wire = data.decode("ascii") if data is not None else None
    fields = dict(method=method, url=url, payload=json.loads(wire) if wire is not None else None, wire=wire)
    with trace.open("a") as stream:
        print(json.dumps(fields), file=stream)
    code, value, *extra = sequence[len(rows)]
    body = value.encode() if isinstance(value, str) else json.dumps(value).encode()
    response = Message()
    for key, value in (extra[0] if extra else {}).items():
        response[key] = value
    response["Content-Length"] = str(len(body))
    return code, response, body


def fixture(self, request, *args, **kwargs):
    fields = Message()
    for name, value in request.header_items():
        fields[name] = value
    code, headers, body = exchange(request.method, request.full_url, fields, request.data, kwargs["timeout"])
    if code >= 300:
        raise HTTPError(request.full_url, code, "fixture response", headers, BytesIO(body))
    response = BytesIO(body)
    response.headers = headers
    response.status = code
    return response


def curl():
    import argparse

    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("-q", "--disable", action="store_true")
    for flag in ("--silent", "--show-error", "--globoff", "--suppress-connect-headers"):
        parser.add_argument(flag, action="store_true")
    parser.add_argument("--proto", choices=("=https",))
    parser.add_argument("--max-redirs", choices=("0",))
    parser.add_argument("--header", action="append", required=True)
    parser.add_argument("--request", choices=("GET", "POST"), required=True)
    parser.add_argument("--url", required=True)
    parser.add_argument("--include", action="store_true", required=True)
    parser.add_argument("--data-binary")
    parser.add_argument("--max-time", required=True, type=float)
    args = parser.parse_args()
    assert all("local-fixture" not in arg for arg in sys.argv[1:])
    assert args.header.count("@-") == 1
    headers = Message()
    for field in args.header:
        stdin = field == "@-"
        lines = sys.stdin.buffer.read().decode("ascii").splitlines() if stdin else [field]
        for line in lines:
            name, separator, value = line.partition(":")
            assert separator and (stdin or name.lower() != "authorization")
            headers[name] = value.lstrip()
    data = args.data_binary.encode("ascii") if args.data_binary is not None else None
    code, response, body = exchange(args.request, args.url, headers, data, args.max_time)
    head = f"HTTP/1.1 {code} fixture response\r\n"
    head += "".join(f"{name}: {value}\r\n" for name, value in response.items())
    sys.stdout.buffer.write((head + "\r\n").encode("ascii") + body)


def offline(event, args):
    if event in ("socket.connect", "socket.getaddrinfo", "socket.sendto"):
        raise AssertionError("catalog fixtures cannot use the network")


if "CATALOG_TRACE" in os.environ:
    sys.addaudithook(offline)
    OpenerDirector.open = fixture
