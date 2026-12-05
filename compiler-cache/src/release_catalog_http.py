"""Observe GitHub HTTP using the compiler-cache package's publication inputs."""
import json
import sys

sys.path.insert(0, sys.argv[1])
import lean_cache_release as host
from lean_generation_objects import GitHubHTTP


def send(value):
    print(json.dumps(value, separators=(",", ":")), flush=True)


deadline = None
for line in sys.stdin.buffer:
    try:
        if deadline is None:
            deadline = host.operation_deadline()
            http = GitHubHTTP(deadline)
        command, *args = json.loads(line)
        if command == "repository":
            value = host.REPO
        elif command == "remaining":
            value = host.remaining(deadline)
        else:
            path, *fields = args
            payload = json.dumps(fields[0], sort_keys=True, separators=(",", ":")).encode() if fields else None
            headers = {"Content-Type": "application/json"} if fields else None
            value = http.api(path, method=command, payload=payload, headers=headers)
        send({"value": value})
    except host.GitHubCommandError as error:
        send({"http": {"diagnostic": error.stderr, "message": error.output}})
    except Exception as error:
        send({"error": str(error)})
