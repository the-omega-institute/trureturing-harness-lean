"""Exercise the released verifier with the real transport, Git checkout, and tar."""

import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest


VERIFIER = Path(sys.argv.pop(1)).resolve()

# These literals also drive the native admission checks in the CLI crate.
ACCEPTED_INPUT = "v0.1.0"
REJECTED_INPUTS = ["v0.1.0-rc.0", "v0.1", "v1.2.3-rc.01", "1.2.3"]

ARCHIVE = "omegamath-aarch64-unknown-linux-gnu.tar.gz"
PUBLISHED = "omegamath-release.json"
REPOSITORY = "the-omega-institute/omegamath"
PLANNER = "@omegamath/omegaBackendPlan"
LIBRARIES = [
    "@omegamath/" + s for s in ("OmegaInit", "OmegaMathlib", "OmegaMath", "OmegaBuild")
]


def dump(path, value):
    path.write_text(json.dumps(value))


def program(path, text):
    path.write_text("#!/usr/bin/env python3\n" + text)
    path.chmod(0o755)


class OmegaRelease(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.package = self.root / ".lake/packages/omegamath"
        self.package.mkdir(parents=True)
        self.assets = self.root / "assets"
        self.assets.mkdir()
        self.log = self.root / "calls"
        self.log.touch()
        self.cache = self.package / ".lake" / ARCHIVE
        self.build = self.cache.parent / "build"
        self.archive = self.assets / ARCHIVE
        with tarfile.open(self.archive, "w:gz") as archive:
            for name in (
                "./lib/lean/X.olean",
                "./ir/X.c",
                "./ir/X.c.o",
                "./bin/planner",
            ):
                perm = tarfile.TarInfo(name)
                perm.size = 5
                archive.addfile(perm, io.BytesIO(b"valid"))
        (self.package / "lakefile.toml").write_text('name = "omegamath"\n')
        dump(self.package / "lake-manifest.json", {"packages": []})

        def git(*args):
            return subprocess.check_output(
                ["git", *args], cwd=self.package, text=True
            ).strip()

        git("init", "--quiet")
        git("add", ".")
        git(
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "--quiet",
            "-m",
            "fixture",
        )
        self.revision = git("rev-parse", "HEAD")
        self.manifest = {
            "packagesDir": ".lake/packages",
            "packages": [
                {
                    "name": "omegamath",
                    "url": "https://github.com/" + REPOSITORY + ".git",
                    "rev": self.revision,
                },
                {"name": "mathlib", "inherited": False, "rev": "a" * 40},
            ],
        }
        (self.root / "Reg").mkdir()
        (self.root / "Meta").mkdir()
        self.pin = self.root / "Meta" / PUBLISHED
        self.published = {
            "repository": REPOSITORY,
            "source": self.revision,
            "toolchain": "leanprover/lean4:v4.35.0",
            "assets": {
                ARCHIVE: "sha256:"
                + hashlib.sha256(self.archive.read_bytes()).hexdigest()
            },
        }
        (self.root / "lean-toolchain").write_text(self.published["toolchain"])
        for name in ("lake-manifest.json", "Reg/lake-manifest.json"):
            dump(self.root / name, self.manifest)
        dump(self.pin, {**self.published, "tag": "v0.1.0-rc.1"})
        dump(self.assets / PUBLISHED, self.published)
        bin_dir = self.root / "bin"
        bin_dir.mkdir()
        self.assertIsNotNone(shutil.which("chrono-distribution"))
        self.env = dict(
            os.environ,
            PATH=str(bin_dir) + os.pathsep + os.environ["PATH"],
            OMEGA_FIXTURE=str(self.root),
            OMEGA_HOST=ARCHIVE,
        )
        recording = """import json, os, sys
from pathlib import Path
root = Path(os.environ['OMEGA_FIXTURE'])
args = sys.argv[1:]
with (root / 'calls').open('a') as out:
    print(json.dumps([Path(sys.argv[0]).name, *args]), file=out)
"""
        program(bin_dir / "lake", recording + "sys.exit(0)\n")
        program(
            bin_dir / "lean",
            recording
            + """
assert args == ['--stdin']
assert sys.stdin.read() == 'import Lake\\n#eval IO.println (Lake.defaultBuildArchive `omegamath)\\n'
print(os.environ['OMEGA_HOST'])
""",
        )
        program(
            bin_dir / "curl",
            recording
            + """
from urllib.parse import urlsplit
url = urlsplit(args[args.index('--url') + 1])
assert url.hostname == 'github.com' and url.scheme == 'https'
assert url.path.startswith('/the-omega-institute/omegamath/releases/download/')
content = (root / 'assets' / url.path.split('/')[-1]).read_bytes()
output = Path(args[args.index('--output') + 1])
if os.environ.get('OMEGA_INTERRUPT') and not url.path.endswith('.json'):
    output.write_bytes(content[:3])
    sys.exit(18)
output.write_bytes(content)
print('200', end='')
""",
        )

    def invoke(self, *args, ok=True):
        self.log.write_text("")
        p = subprocess.run(
            [VERIFIER, *args],
            cwd=self.root,
            env=self.env,
            capture_output=True,
            text=True,
        )
        self.assertEqual(p.returncode == 0, ok, p.stderr)
        if ok:
            self.assertIn("OMEGAMATH_RELEASE " + self.revision, p.stdout)
        else:
            self.assertIn("OMEGAMATH_RELEASE_ERROR", p.stderr)
        return [json.loads(line) for line in self.log.read_text().splitlines()]

    def test_modes(self):
        for native in (True, False):
            for worker in (True, False):
                with self.subTest(native=native, worker=worker):
                    if self.cache.parent.exists():
                        shutil.rmtree(self.cache.parent)
                    self.env["OMEGA_HOST"] = (
                        ARCHIVE if native else "omegamath-macos.tar.gz"
                    )
                    calls = self.invoke(*(["--install-only"] if worker else []))
                    downloads = [
                        x[x.index("--url") + 1].rsplit("/", 1)[1]
                        for x in calls
                        if x[0] == "curl"
                    ]
                    self.assertEqual(
                        downloads, [ARCHIVE] if worker else [PUBLISHED, ARCHIVE]
                    )
                    for name in ("lib/lean/X.olean", "ir/X.c"):
                        self.assertEqual((self.build / name).read_bytes(), b"valid")
                    for name in ("ir/X.c.o", "bin/planner"):
                        self.assertEqual((self.build / name).exists(), native)
                    targets = [["lake", "env", "true"]]
                    if not worker:
                        targets.append(
                            [
                                "lake",
                                "--no-cache",
                                "--no-build",
                                "build",
                                *LIBRARIES,
                                *([PLANNER] if native else []),
                            ]
                        )
                    if not native:
                        targets.append(["lake", "--no-cache", "build", PLANNER])
                    self.assertEqual([x for x in calls if x[0] == "lake"], targets)
                    warmed = self.invoke("--install-only")
                    self.assertFalse(any(call[0] == "curl" for call in warmed))

    def test_repair_and_stable_tag(self):
        dump(self.pin, {**self.published, "tag": ACCEPTED_INPUT})
        self.cache.parent.mkdir()
        self.cache.write_bytes(b"obsolete")
        calls = self.invoke()
        self.assertEqual(self.archive.read_bytes(), self.cache.read_bytes())
        urls = [call[call.index("--url") + 1] for call in calls if call[0] == "curl"]
        self.assertEqual(
            urls,
            [
                "https://github.com/" + REPOSITORY + "/releases/download/v0.1.0/" + name
                for name in (PUBLISHED, ARCHIVE)
            ],
        )

    def test_mismatch_or_interrupted_download_preserves_prior_cache(self):
        self.cache.parent.mkdir()
        self.cache.write_bytes(b"old")
        for partial in (False, True):
            with self.subTest(partial=partial):
                if partial:
                    self.env["OMEGA_INTERRUPT"] = "yes"
                else:
                    self.archive.write_bytes(b"wrong release")
                self.invoke("--install-only", ok=False)
                self.assertEqual(self.cache.read_bytes(), b"old")
                self.assertFalse(self.build.exists())

    def test_full_published_object(self):
        dump(self.assets / PUBLISHED, {**self.published, "unexpected": True})
        calls = self.invoke(ok=False)
        self.assertEqual(sum(x[0] == "curl" for x in calls), 1)
        self.assertFalse(self.cache.exists())
        self.assertFalse(self.build.exists())

    def test_identity_before_download(self):
        def mutated(path, f):
            data = json.loads(path.read_text())
            f(data)
            dump(path, data)

        reg = self.root / "Reg/lake-manifest.json"
        root = self.root / "lake-manifest.json"
        product = self.package / "lake-manifest.json"
        config = self.package / "lakefile.toml"
        cases = [
            (
                root,
                lambda: mutated(
                    root, lambda x: x["packages"][1].update(inherited=True)
                ),
            ),
            (
                root,
                lambda: mutated(root, lambda x: x["packages"].append(x["packages"][1])),
            ),
            (
                reg,
                lambda: mutated(
                    reg, lambda x: x["packages"][1].update(rev="different")
                ),
            ),
            (
                reg,
                lambda: mutated(
                    reg, lambda x: x["packages"][0].update(rev="different")
                ),
            ),
            (
                root,
                lambda: mutated(
                    root,
                    lambda x: x["packages"][0].update(url="https://example.invalid"),
                ),
            ),
            (
                product,
                lambda: dump(
                    product, {"packages": [{"name": "mathlib", "inherited": True}]}
                ),
            ),
            (config, lambda: config.write_text('[[require]]\nname = "mathlib"\n')),
            (
                self.pin,
                lambda: mutated(
                    self.pin, lambda x: x.update(repository="wrong/repository")
                ),
            ),
            (
                self.pin,
                lambda: mutated(self.pin, lambda x: x.update(toolchain="wrong")),
            ),
            (self.pin, lambda: mutated(self.pin, lambda x: x.update(assets={}))),
        ]
        cases.extend((self.pin, lambda tag=tag: mutated(self.pin, lambda x: x.update(tag=tag)))
                     for tag in REJECTED_INPUTS)
        for path, change in cases:
            with self.subTest(file=path):
                original = path.read_bytes()
                try:
                    change()
                    calls = self.invoke(ok=False)
                    self.assertFalse(any(x[0] == "curl" for x in calls))
                    self.assertFalse(self.build.exists())
                finally:
                    path.write_bytes(original)
        wrong_head = self.package / ".git/HEAD"
        wrong_head.write_text("f" * 40 + "\n")
        calls = self.invoke(ok=False)
        self.assertFalse(any(x[0] == "curl" for x in calls))


if __name__ == "__main__":
    unittest.main()
