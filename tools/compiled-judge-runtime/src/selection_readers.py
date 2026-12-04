"""Read report module enrollments using the released reader and its configuration files."""
import copy
import importlib.util
import json
from pathlib import Path
import sys

package, root = map(Path, sys.argv[1:3])
path = package / "tools/scripts/report/lean-report-selection.py"
spec = importlib.util.spec_from_file_location("report_selection", path)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)

class RegisteredSelection(module.Selection):
    def expand(self, name):
        if name != "config_inputs":
            return super().expand(name)
        if name in self._expanded:
            return self._expanded[name]
        declaration = self.data[name]
        locations = {self.root: [], package: []}
        for item in declaration["include"]:
            components = Path(item["pattern"]).parts[:2]
            published = components in (
                ("tools", "lean-inspector-interface"), ("tools", "lean-inspector-reg"),
                ("tools", "lean-inspector"),
            )
            locations[package if published else self.root].append(item)
        inputs = []
        for location, patterns in locations.items():
            if patterns:
                view = copy.copy(self)
                view.root = location
                view._expanded = {}
                view.data = {**self.data, name: {**declaration, "include": patterns}}
                inputs.extend(module.Selection.expand(view, name))
        self._expanded[name] = list(dict.fromkeys(inputs))
        return self._expanded[name]

value = sorted(RegisteredSelection(root).modules())
print(json.dumps(value))
