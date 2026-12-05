"""Expose the released Inspector's production-origin observation."""
import json
from pathlib import Path
import sys

directory, repository, executable = map(Path, sys.argv[1:])
sys.path.insert(0, str(directory))
import publication

print(json.dumps(publication.production_origin(repository, executable)))
