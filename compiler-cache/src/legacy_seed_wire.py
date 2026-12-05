"""Decode historical Python JSON and expose the exact canonical bytes used for cache addresses."""
import json
import sys


def distinct(fields):
    result = {}
    for key, value in fields:
        if key in result:
            raise ValueError("duplicate Actions shard index field")
        result[key] = value
    return result


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def decode(filename):
    limit = 32 * 1024 * 1024
    with open(filename, "rb") as stream:
        raw = stream.read(limit + 1)
    if len(raw) > limit:
        raise ValueError("Actions shard index too large")
    record = json.loads(raw, object_pairs_hook=distinct)
    binding = record["binding"]
    # Preserve Python's canonical values while Rust selects the addressed fields.
    fields = None
    if isinstance(binding, dict):
        fields = {key: canonical(key) + ":" + canonical(value) for key, value in binding.items()}
    record["binding"] = {"canonical": canonical(binding), "fields": fields,
                         "has_runtime": "runtime" in binding}
    for name, group in record["layout"].items():
        record["layout"][name] = [canonical(group), group]
    return record


if __name__ == "__main__":
    json.dump(decode(sys.argv[1]), sys.stdout, separators=(",", ":"))
