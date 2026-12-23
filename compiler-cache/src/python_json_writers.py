def write_seed_wire(filename):
    json.dump(decode(filename), sys.stdout, separators=(",", ":"))


def write_report_wire(filename):
    # Match the staged workflow's text decoder and last-wins object semantics.
    with open(filename) as stream:
        sys.stdout.buffer.write(canonical(json.load(stream)).encode("ascii"))
