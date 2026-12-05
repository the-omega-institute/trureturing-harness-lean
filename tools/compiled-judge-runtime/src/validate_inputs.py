"""Run the pinned declaration reader over the host and the eligible release members."""
import copy
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

# Ordered path and content hashes of the tools blobs in the pinned production tree.
EXPECTED = "31d8c6baa0e11bbb468516c0b8cfc60c047363c259e45fa831c0911bf6af1ddc"
READER = "tools/scripts/report/lean-report-selection.py"


def read_package(package, supplement, request):
    digest = hashlib.sha256()
    reader = None
    for line in request:
        supply, name = line.rstrip("\n").split("\t", 1)
        path = package
        for part in Path(name).parts:
            path /= part
            mode = path.lstat().st_mode
            if stat.S_ISLNK(mode):
                raise ValueError(f"workspace input traverses a symlink: {name}")
        if not stat.S_ISREG(mode):
            raise ValueError(f"invalid workspace input: {name}")
        data = path.read_bytes()
        digest.update(os.fsencode(name) + b"\0" + hashlib.sha256(data).digest())
        if name == READER:
            reader = data
        if supply == "1":
            dest = supplement / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
    if digest.hexdigest() != EXPECTED or reader is None:
        raise ValueError("registered workspace inputs differ from the released source")
    namespace = {"__name__": "lean_report_selection", "__file__": str(package / READER)}
    exec(compile(reader, namespace["__file__"], "exec"), namespace)
    return namespace


def validate(root, supplement, reader):
    original = reader["Selection"]

    class WorkspaceSelection(original):
        def expand(self, name):
            if name in self._expanded:
                return self._expanded[name]
            scoped = name in reader["SCOPES"]
            declaration = (self.data["producer_scopes"] if scoped else self.data)[name]
            view = copy.copy(self)
            view.data = self.data.copy()
            if scoped:
                fields = view.data["producer_scopes"] = self.data["producer_scopes"].copy()
            else:
                fields = view.data
            field = fields[name] = declaration.copy()
            paths = {}
            for item in declaration["include"]:
                # Run both filesystem enumerations through the issued reader. Its original
                # required-pattern failure applies when neither root supplies a match.
                field["include"] = [dict(item, optional=True)]
                view.root, view._expanded = supplement, {}
                supplied = original.expand(view, name)
                if not supplied:
                    field["include"] = [item]
                view.root, view._expanded = self.root, {}
                physical = original.expand(view, name)
                paths.update(dict.fromkeys(sorted(set(supplied).union(physical))))
            self._expanded[name] = list(paths)
            return self._expanded[name]

    selection = WorkspaceSelection(root)
    selection.validate("lean-report")
    return selection


def source_modules(selection, reader):
    modules = selection.modules()
    for name, path in modules.items():
        if not all(name.split(".")):
            raise ValueError(f"{path}: module name has an empty component")
        selection.safe_file(path)

    # Optional globs allow growth and committed deletions. An indexed member
    # missing from the worktree must not silently shrink a published inventory.
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1")
    for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"):
        env.pop(key, None)
    git = ["git", "-C", selection.root]
    indexed = subprocess.check_output(
        git + ["ls-files", "--cached", "--full-name", "-z"], env=env)
    deleted = subprocess.check_output(
        git + ["diff", "--cached", "--no-renames", "--name-only", "--diff-filter=D", "-z"], env=env)
    declaration = selection.data["report_modules"]
    exclude = reader["patterns"](declaration["exclude"], "report_modules.exclude")
    include = []
    for item in declaration["include"]:
        pattern = item["pattern"]
        # The released selector walks below each glob's literal prefix. It
        # prunes excluded child directories, but never the walk root itself.
        prefix = Path(pattern.split("*", 1)[0].rpartition("/")[0])
        depth = len(prefix.parts) if "*" in pattern else None
        include.append((reader["compile_glob"](pattern, "report_modules"), depth))
    physical = set(modules.values())
    for raw in (indexed + deleted).split(b"\0"):
        path = os.fsdecode(raw)
        if not path or path in physical or any(p.fullmatch(path) for p in exclude):
            continue
        parts = path.split("/")
        for matcher, depth in include:
            if not matcher.fullmatch(path):
                continue
            if depth is not None and any(
                p.fullmatch("/".join(parts[:end]) + "/")
                for end in range(depth + 1, len(parts)) for p in exclude
            ):
                continue
            raise ValueError(f"{path}: indexed report source is missing from the worktree selection")
    return modules


if __name__ == "__main__":
    repository, workspace = map(Path, sys.argv[1:3])
    with tempfile.TemporaryDirectory(prefix="compiled-judge-inputs-") as scratch:
        supplement = Path(scratch)
        try:
            reader = read_package(workspace, supplement, sys.stdin)
        except (ValueError, OSError, UnicodeError) as error:
            print(f"trureturing-compiled-judge-runtime: {error}", file=sys.stderr)
            sys.exit(1)
        try:
            selection = validate(repository, supplement, reader)
            if sys.argv[3:] == ["--modules-json"]:
                print(json.dumps(source_modules(selection, reader), sort_keys=True))
        except (ValueError, OSError, UnicodeError, subprocess.CalledProcessError) as error:
            print(f"lean-report-selection: {error}", file=sys.stderr)
            sys.exit(2)
