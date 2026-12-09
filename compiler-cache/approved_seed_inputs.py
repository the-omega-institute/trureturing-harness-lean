"""Validate v4 inputs in the repository selected for an approved Release restore."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import tomllib


RUNTIME = "trureturing-compiled-judge-runtime"
TOOL = "http:" + RUNTIME
PROFILE = "Meta/scoped-report-workspace/mise.toml"
# The scoped-report-workspace profile for compiled-judge-runtime #236. Bind the
# parsed config before giving it to mise, including its hooks and platform pins.
PROFILE_SHA256 = "99d02eee80f5a2b374e69a88dd9b07dd56823470348aaaec84e23e01b96d4118"
SELECTOR = "Meta/ReportProducers/lean-report-selector.json"


def read_file(root, relative):
    path = root / relative
    if path.resolve(strict=True) != path or not path.is_file():
        raise ValueError(f"invalid registered input: {relative}")
    return path.read_bytes()


def run(command, **kwargs):
    result = subprocess.run(command, capture_output=True, text=True, **kwargs)
    if result.returncode:
        raise ValueError(result.stderr.strip() or f"{command[0]} exited {result.returncode}")
    return result.stdout.strip()


def validate_workspace(module, root, package):
    raw = read_file(root, PROFILE)
    profile = tomllib.loads(raw.decode("utf-8"))
    canonical = json.dumps(profile, sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(canonical).hexdigest() != PROFILE_SHA256:
        raise ValueError("unrecognized approved-seed workspace validator profile")
    reader = module.report_selection
    selector = Path(reader.__file__).resolve()
    if not selector.is_relative_to(package):
        raise ValueError("approved-seed selector is outside its release package")
    expected = hashlib.sha256(selector.read_bytes()).hexdigest()
    if json.loads(read_file(root, SELECTOR), object_pairs_hook=reader.unique_object) != {
        "schema": "lean-report-selector-v1", "sha256": expected,
    }:
        raise ValueError("registered selector differs from the approved-seed reader")
    system, machine = module.normalized_platform(module.platform.system(), module.platform.machine())
    os_name = "macos" if system == "darwin" else system
    expected_binary = profile["vars"][f"filemap_validate_inputs_sha256_{os_name}_{machine}"]

    # Only load the verified profile in mise, independent of cwd and additional
    # configuration in either the Make caller or the selected repository.
    with tempfile.TemporaryDirectory(prefix="approved-seed-mise-") as temporary:
        directory = Path(temporary).resolve()
        (directory / "mise.toml").write_bytes(raw)
        env = dict(os.environ, MISE_OVERRIDE_CONFIG_FILENAMES="mise.toml",
                   MISE_CEILING_PATHS=str(directory.parent), MISE_TRUSTED_CONFIG_PATHS=str(directory))
        mise = ["mise", "-C", str(directory)]
        run([*mise, "install", TOOL], env=env, cwd=directory)
        binary = Path(run([*mise, "which", RUNTIME, "--tool", TOOL], env=env, cwd=directory))
        if not binary.is_absolute() or hashlib.sha256(binary.read_bytes()).hexdigest() != expected_binary:
            raise ValueError("workspace validator differs from its registered binary")
        run([binary, "--host-root", root, "validate-inputs"], cwd=directory)


def install(module, repository, package_root):
    """Bind the fallback lazily so the transport keeps its own skip/refusal order."""
    original = module.release_key
    repository = Path(repository).resolve()
    package = Path(package_root).resolve()

    def release_key(root):
        try:
            return original(root)
        except ValueError as error:
            # Only the issued selector's empty required Tools pattern is eligible.
            message = str(error)
            if (root.resolve() != repository or os.path.lexists(root / "Meta/tools-release.json")
                    or ": tools/" not in message
                    or not message.endswith(": required registration has no files after exclusions")):
                raise
        reader = module.report_selection
        declaration = read_file(repository, reader.MANIFEST)
        toolchain = read_file(repository, "lean-toolchain")
        validate_workspace(module, repository, package)
        data = json.loads(declaration, object_pairs_hook=reader.unique_object)
        key = module.registered_release_key(repository, data.get("report_execution"))
        if (read_file(repository, reader.MANIFEST) != declaration
                or read_file(repository, "lean-toolchain") != toolchain):
            raise ValueError("registered approved-seed execution inputs changed during validation")
        return key

    module.release_key = release_key
