"""Supply the released Inspector's scope and verifier to the benchmark driver."""
import json
import os
from pathlib import Path
import sys
import tempfile

root = Path.cwd()
sys.path[:0] = [str(root / 'tools/lean-inspector'), str(root / 'tools/scripts/worktree')]
import build_inputs
import native
import scoped

area, requested = Path(sys.argv[1]), sys.argv[2]
roots = scoped.parse_targets((area / 'targets').read_text())
requested_roots = scoped.parse_targets(requested)
with tempfile.TemporaryDirectory(dir=area) as directory:
    temporary = Path(directory)
    entry = scoped.Entry(root, temporary, temporary, driver='lake')
    if roots != requested_roots:
        raise ValueError('scoped preparation roots differ from targets')
    entry.provision()
    scope, _ = entry.discover(roots, writer_owned=True)
    print('discovered', flush=True)
    if sys.stdin.readline() == 'targets\n':
        print(json.dumps(dict(lake=entry.lake_workspace(), common=build_inputs.FACET_PROGRAMS,
                              programs=build_inputs.TOOLS, targets=scoped.preparation_targets(scope),
                              reader=str(native.state(root) / 'producer/bin/reportWorkspace'),
                              environment={k: v for k, v in entry.environment.items() if os.environ.get(k) != v})), flush=True)
        if sys.stdin.readline() == 'verify\n':
            build_inputs.prepare_server(environment=entry.environment)
            print('verified', flush=True)
