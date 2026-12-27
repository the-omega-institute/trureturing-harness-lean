def write_seed_wire(filename):
    json.dump(decode(filename), sys.stdout, separators=(",", ":"))
