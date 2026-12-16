"""Exercise the frozen refresh command using the same downstream command interfaces as Make."""

import json
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


PROGRAM = Path(sys.argv.pop(1)).resolve()
PACKAGED = Path(os.environ["FROZEN_TEST_PACKAGED"]).resolve() if "FROZEN_TEST_PACKAGED" in os.environ else None
VALID_SEGMENTS = "A Z9 A_b AZa09 D5 X_Frontier"
INVALID_SEGMENTS = "a 0A _A A.z A-b Aé"
CLI = "tools/StrataLint.Cli/bin/Release/net10.0/StrataLint.dll"
PRODUCER = "tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll"


class FrozenRefresh(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="refresh consumer ")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.state = self.root / "Golden/Frozen/state"
        self.trace = self.root / "calls.jsonl"
        for name in ["lakefile.toml", "lean-toolchain"]:
            (self.root / name).touch()
        programs = self.root / "bin"
        programs.mkdir()
        self.env = {**os.environ, "PATH": f"{programs}:{os.environ['PATH']}"}
        self.env.pop("STRATALINT_LEAN_PRODUCER_DLL", None)
        self.env.pop("FAIL_STEP", None)
        self.env.pop("STRATALINT_REPORT_FACT_SELECTION", None)
        self.env.pop("STRATALINT_SCOPED_REPORT_DRIVER", None)
        self.env.pop("STRATALINT_LEAN_REPORT_LOG_DIR", None)
        for name in ["dotnet", "python3", "bash", "mise"]:
            # Allow the adopted shell entry to start its embedded Python during comparison.
            shim = programs / name
            shim.write_text(f"#!{sys.executable}\n" + """
import json, os, sys
from pathlib import Path

command = Path(sys.argv[0]).name
args = sys.argv[1:]
if command == "python3" and args == ["-B", "-"]:
    os.execv(sys.executable, [sys.executable, *args])
step = {"python3": "prepare", "bash": "report", "mise": "report"}.get(command)
if command == "mise" and args[:4] == ["--quiet", "config", "get", "--file"]:
    if args[5] == 'tools."http:trureturing-lean-report".version':
        assert Path(args[4]) == Path.cwd() / "Meta/frozen-membership/mise.toml"
    else:
        assert Path(args[4]) == Path.cwd() / "Meta/research-deposit-ledger/mise.toml"
        assert args[5] == 'tools."http:trureturing-lean-deposit".version'
    print(Path(args[4]).read_text().strip())
    sys.exit(0)
if command == "mise" and "which" in args:
    tool = "http:trureturing-lean-report@scoped-version"
    assert args == ["--quiet", "-C", str(Path.cwd() / "Meta/frozen-membership"), "exec", tool,
                    "--", "mise", "--quiet", "which", "--tool", tool, "trureturing-lean-report"]
    print(Path.cwd() / "pinned inspector")
    sys.exit(0)
if command == "mise" and "trureturing-lean-deposit" in args:
    assert args[:9] == ["-C", str(Path.cwd() / "Meta/research-deposit-ledger"),
                        "exec", "http:trureturing-lean-deposit@candidate", "--",
                        "/usr/bin/env", "-C", str(Path.cwd()), "trureturing-lean-deposit"]
    assert Path(os.environ["STRATALINT_FROZEN_REFRESH_MEASURER"]).name == "trureturing-frozen-refresh"
    step = "align"
if command == "mise" and "http:trureturing-report-prepare" in args:
    assert os.environ["MISE_ACTIVATE_AGGRESSIVE"] == "1"
    step = "pinned-prepare"
if command == "dotnet":
    step = "build" if args[0] == "build" else "align"
with open("calls.jsonl", "a") as calls:
    calls.write(json.dumps([step, args, os.getenv("STRATALINT_LEAN_PRODUCER_DLL")]) + "\\n")
if os.getenv("FAIL_STEP") == step:
    sys.exit(19)
if step == "report":
    destination = "--report" if "--report" in args else "--output"
    Path(args[args.index(destination) + 1]).write_text(args[args.index("--targets") + 1])
if step == "align":
    report = Path(args[args.index("--candidate-lean-report") + 1]).read_text()
    modules = [p.removesuffix(".lean").replace("/", ".") for p in args[args.index("--selector")+1::2]]
    assert report == " ".join(modules)
""")
            shim.chmod(0o755)

    def call(self, *args, code=0):
        command = ["/bin/bash", PROGRAM] if PROGRAM.suffix == ".sh" else [PROGRAM]
        result = subprocess.run([*command, *args], cwd=self.root, env=self.env,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, code, result)
        return result

    def select(self, module):
        path = f"{module}.lean"
        for entry in [self.state / (path + ".json"), self.root / path]:
            entry.parent.mkdir(parents=True, exist_ok=True)
            entry.touch()
        return path

    def calls(self):
        return [json.loads(line) for line in self.trace.read_text().splitlines()]

    def test_empty(self):
        for existing in [False, True]:
            if existing:
                self.state.mkdir(parents=True)
            self.assertEqual(self.call().stdout, "FROZEN_REFRESH_OK selectors=0\n")
            self.assertFalse(self.trace.exists())

    def test_membership_preserves_silent_answers_and_rejects_launcher_failures(self):
        dist = self.root / "membership install"
        (dist / "libexec").mkdir(parents=True)
        program = dist / "trureturing-frozen-refresh"
        shutil.copy2(PROGRAM, program)
        command = [program, "membership", "D5/Example.lean"]
        unavailable = subprocess.run(command, cwd=self.root, env=self.env, capture_output=True)
        self.assertEqual(unavailable.returncode, 2)
        self.assertIn(b"LEDGER_FROZEN_INVALID", unavailable.stderr)
        reader = dist / "libexec/trureturing-lean-deposit"
        reader.write_text(
            f"#!{sys.executable}\nimport os,sys\n"
            "assert sys.argv[1:] == ['membership', 'D5/Example.lean']\n"
            "sys.stderr.write(os.environ['DIAGNOSTIC'])\nsys.exit(int(os.environ['STATUS']))\n"
        )
        reader.chmod(0o755)
        for status, diagnostic, expected in [(0, "", 0), (1, "", 1), (1, "runtime failure", 2),
                                              (2, "LEDGER_FROZEN_INVALID record", 2), (0, "noise", 2), (17, "", 2)]:
            env = self.env | {"STATUS": str(status), "DIAGNOSTIC": diagnostic}
            result = subprocess.run(command, cwd=self.root, env=env, capture_output=True)
            self.assertEqual(result.returncode, expected)
            self.assertEqual(result.stdout, b"")
            if diagnostic:
                self.assertEqual(result.stderr, diagnostic.encode())
            elif expected == 2:
                self.assertIn(b"LEDGER_FROZEN_INVALID", result.stderr)
            else:
                self.assertEqual(result.stderr, b"")

    def test_usage(self):
        for name in ["lakefile.toml", "lean-toolchain"]:
            with self.subTest(name=name):
                (self.root / name).unlink()
                self.assertIn("from the consumer root", self.call(code=2).stderr)
                (self.root / name).touch()
        self.assertIn("from the consumer root", self.call("unexpected", code=2).stderr)
        self.assertFalse(self.trace.exists())

    def test_invalid_record(self):
        self.select("D5/Valid")
        for name in ["D5/Bad.lean", "D5/X.json", "D5/M.lean.json.json",
                     *(f"D5/{s}.lean.json" for s in INVALID_SEGMENTS.split())]:
            with self.subTest(name=name):
                entry = self.state / name
                entry.touch()
                self.assertIn(f"FROZEN_REFRESH_INVALID state path Golden/Frozen/state/{name}",
                              self.call(code=1).stderr)
                entry.unlink()
        self.assertFalse(self.trace.exists())

    def test_source_missing(self):
        source = self.select("D5/Absent")
        (self.root / source).unlink()
        self.assertIn(f"FROZEN_REFRESH_INVALID missing source {source}", self.call(code=1).stderr)
        self.assertFalse(self.trace.exists())

    def test_state_type(self):
        self.state.parent.mkdir(parents=True)
        for target in [None, self.root, self.root / "missing"]:
            if target is None:
                self.state.touch()
            else:
                self.state.symlink_to(target)
            self.assertIn("FROZEN_REFRESH_INVALID state root", self.call(code=1).stderr)
            self.state.unlink()
        self.assertFalse(self.trace.exists())

    def test_state_links(self):
        source = self.select("D5/Accepted")
        for target in [self.root, self.root / source, self.root / "missing"]:
            link = self.state / "D5/Link.lean.json"
            link.symlink_to(target)
            self.assertIn("FROZEN_REFRESH_INVALID state path", self.call(code=1).stderr)
            link.unlink()
        self.assertFalse(self.trace.exists())

    def check_batches(self, paths, pinned=False, slot=False):
        count = len(paths)
        result = self.call()
        calls = iter(self.calls())
        self.assertEqual(next(calls), ["build", ["build", "tools/StrataLint.Cli/StrataLint.Cli.csproj",
                                                  "-c", "Release", "--nologo"],
                                       self.env.get("STRATALINT_LEAN_PRODUCER_DLL")])
        producer = self.env.get("STRATALINT_LEAN_PRODUCER_DLL", str(self.root.resolve() / PRODUCER))
        expected_output = []
        for start in range(0, count, 32):
            batch = sorted(paths)[start:start + 32]
            targets = " ".join(s.removesuffix(".lean").replace("/", ".") for s in batch)
            expected_output.append(f"FROZEN_REFRESH_BATCH selectors={start + 1}-{start + len(batch)}/{count}")
            if pinned:
                self.assertEqual(next(calls), ["pinned-prepare", ["-C", "Meta/report-prepare", "exec",
                    "http:trureturing-report-prepare", "--", "/usr/bin/env", "-C", str(self.root.resolve()),
                    "trureturing-report-prepare", "--targets", targets], producer])
            else:
                self.assertEqual(next(calls), ["prepare", ["-B", "tools/lean-inspector/build_inputs.py",
                                                           "prepare", "--targets", targets], producer])
            step, args, actual_producer = next(calls)
            if (PROGRAM.suffix == ".sh" or self.env.get("STRATALINT_REPORT_FACT_SELECTION")
                    or "STRATALINT_SCOPED_REPORT_DRIVER" in self.env):
                report = args[-1]
                expected = ["tools/scripts/report/lean-report-scoped.sh", "--targets", targets, "--output", report]
            else:
                report = args[args.index("--report") + 1]
                expected = ["exec", "http:trureturing-lean-report", "--"]
                if slot:
                    expected.extend(["mise", "-C", "Meta/lean-report-slot", "exec", "http:trureturing-lean-slot",
                                     "--", "/usr/bin/env", "-C", str(self.root.resolve()), "trureturing-lean-slot", "run"])
                expected.extend(["tools/scripts/report/report-supervisor.sh", "--role", "lean-producer",
                            "--lean-slot", "--", "trureturing-lean-report", "produce", "--repository",
                            str(self.root.resolve()), "--targets", targets, "--report", report])
                if log_dir := self.env.get("STRATALINT_LEAN_REPORT_LOG_DIR"):
                    expected.extend(["--log-dir", log_dir])
            self.assertEqual([step, args, actual_producer], ["report", expected, producer])
            self.assertEqual(next(calls), ["align", [CLI, "ledger-align", "--refresh-annotations",
                                                     "--candidate-lean-report", report,
                                                     *(arg for s in batch for arg in ["--selector", s])], producer])
            self.assertFalse(Path(report).parent.exists())
        self.assertEqual(list(calls), [])
        self.assertEqual(result.stdout.splitlines(), [*expected_output, f"FROZEN_REFRESH_OK selectors={count}"])

    @unittest.skipIf(PACKAGED is None, "requires a packaged driver")
    def test_packaged_ledger_runs_without_building_a_host_project(self):
        dist = self.root / "installed"
        managed = dist / "managed"
        managed.mkdir(parents=True)
        exe = dist / "trureturing-frozen-refresh"
        shutil.copy2(PACKAGED, exe)

        def run():
            return subprocess.run([exe], cwd=self.root, env=self.env,
                                  capture_output=True, text=True)

        self.assertEqual(run().stdout, "FROZEN_REFRESH_OK selectors=0\n")
        self.select("D5/Selected")
        self.assertEqual(run().returncode, 1)
        self.assertFalse(self.trace.exists())
        profile = self.root / "Meta/research-deposit-ledger/mise.toml"
        profile.parent.mkdir(parents=True)
        profile.write_text("candidate\n")
        producer = managed / "StrataLint.Lean.dll"
        producer.touch()
        self.assertIn("missing frozen report inspector version", run().stderr)
        self.trace.unlink()
        inspector = self.root / "Meta/frozen-membership/mise.toml"
        inspector.parent.mkdir(parents=True)
        inspector.write_text("scoped-version\n")
        self.assertIn("cannot resolve pinned frozen report inspector", run().stderr)
        self.trace.unlink()
        pinned = self.root.resolve() / "pinned inspector"
        pinned.touch()
        slot = self.root / "Meta/lean-report-slot/mise.toml"
        slot.parent.mkdir()
        slot.touch()
        for selected_producer in (producer, self.root / "explicit producer.dll"):
            if selected_producer != producer:
                self.env["STRATALINT_LEAN_PRODUCER_DLL"] = str(selected_producer)
                self.trace.unlink()
            result = run()
            self.assertEqual(result.returncode, 0, result)
            calls = self.calls()
            self.assertEqual([call[0] for call in calls], ["prepare", "report", "align"])
            self.assertEqual(calls[1][1][:8], ["-C", str(self.root.resolve() / "Meta/frozen-membership"),
                             "exec", "http:trureturing-lean-report@scoped-version", "--",
                             "/usr/bin/env", "-C", str(self.root.resolve())])
            report_args = calls[1][1]
            self.assertIn("trureturing-lean-slot", report_args)
            self.assertEqual(report_args[report_args.index("produce") - 1], str(pinned))
            observed = [Path(call[2]).resolve() for call in calls[:2]]
            self.assertEqual(observed, [selected_producer.resolve()] * 2, calls)
            if selected_producer != producer:
                self.assertEqual(calls[0][2], str(selected_producer))
            self.assertEqual(calls[-1][1][9:12], ["ledger-align", "--refresh-annotations", "--candidate-lean-report"])
            self.assertEqual(calls[-1][1][-2:], ["--selector", "D5/Selected.lean"])
        self.trace.unlink()
        self.env["FAIL_STEP"] = "align"
        rejected = run()
        self.assertNotEqual(rejected.returncode, 0)
        self.assertIn("FROZEN_REFRESH_FAILED exit=19", rejected.stderr)

    def test_shared_slot_wraps_only_the_default_native_report(self):
        path = self.select("D5/A")
        profile = self.root / "Meta/lean-report-slot/mise.toml"
        profile.parent.mkdir(parents=True)
        profile.touch()
        self.env["STRATALINT_LEAN_REPORT_LOG_DIR"] = str(self.root / "report logs")
        self.check_batches([path], slot=True)
        self.trace.unlink()
        self.env["STRATALINT_REPORT_FACT_SELECTION"] = "selected-report.json"
        self.check_batches([path])

    def test_pinned_preparation_receives_the_same_batch_and_stops_on_failure(self):
        paths = [self.select("D5/A"), self.select("D5/B")]
        profile = self.root / "Meta/report-prepare/mise.toml"
        profile.parent.mkdir(parents=True)
        profile.touch()
        self.env["STRATALINT_LEAN_PRODUCER_DLL"] = str(self.root / "selected producer.dll")
        self.check_batches(paths, pinned=True)
        self.trace.unlink()
        self.env["FAIL_STEP"] = "pinned-prepare"
        self.assertIn("FROZEN_REFRESH_FAILED exit=19", self.call(code=1).stderr)
        self.assertEqual([row[0] for row in self.calls()], ["build", "pinned-prepare"])

    def test_measurement_admits_portable_or_legacy_response_before_replacing_output(self):
        request = self.root / "module names.json"
        request.write_text('["D5.Sample"]')
        self.env["REQUEST"] = str(request.resolve())
        profile = self.root / "Meta/frozen-membership/mise.toml"
        profile.parent.mkdir(parents=True)
        profile.touch()
        guard = self.root / "bin/mise"
        guard.write_text(f"#!{sys.executable}\n" + """
import os, sys
from pathlib import Path
host = Path.cwd()
profile = host / "Meta/frozen-membership"
if sys.argv[1:4] == ["--quiet", "config", "get"]:
    assert sys.argv[4:] == ["--file", str(profile / "mise.toml"), 'tools."http:trureturing-compiled-judge-runtime".version']
    print(os.environ.get("READER_VERSION", "0.1.0-beta.6.pr.465"))
    sys.exit(0)
assert sys.argv[1:-2] == ["-C", str(profile), "exec", "http:trureturing-compiled-judge-runtime@0.1.0-beta.6.pr.465",
                          "--", "trureturing-compiled-judge-runtime", "--host-root", str(host), "read-frozen-dependencies"]
assert sys.argv[-2] == os.environ["REQUEST"]
Path(sys.argv[-1]).write_text(os.environ["MEASURED"])
sys.exit(int(os.getenv("CHILD_EXIT", "0")))
""")
        output = self.root / "measured response.json"
        module = {"name": "D5.Δ", "declarations": ["\U0001f642"]}
        self.env["MEASURED"] = json.dumps([module], ensure_ascii=False)
        self.call("measure-dependencies", request.name, output.name)
        self.assertEqual(output.read_bytes(), (json.dumps([{**module, "strictEligible": False}],
                                                           separators=(",", ":")) + "\n").encode())
        for portable in ["src/D5Checks/portable.py", "src/OmegaChecks/portable.py"]:
            source = self.root / portable
            source.parent.mkdir(parents=True)
            source.touch()
            for value in [None, False, True, "true"]:
                measured = module if value is None else {**module, "strictEligible": value}
                self.env["MEASURED"] = json.dumps([measured])
                output.write_bytes(b"previous")
                if isinstance(value, bool):
                    self.call("measure-dependencies", request, output)
                    self.assertEqual(json.loads(output.read_text()), [measured])
                else:
                    result = self.call("measure-dependencies", request, output, code=1)
                    self.assertIn("paired measurement response", result.stderr)
                    self.assertEqual(output.read_bytes(), b"previous")
            source.unlink()
        for measured, child, expected in [("{", "0", 1), ("[]", "37", 37)]:
            self.env.update(MEASURED=measured, CHILD_EXIT=child)
            self.call("measure-dependencies", request, output, code=expected)
            self.assertEqual(output.read_bytes(), b"previous")
        self.assertFalse(list(self.root.glob(".frozen-dependencies.*")))
        self.env["READER_VERSION"] = ""
        result = self.call("measure-dependencies", request, output, code=1)
        self.assertIn("missing frozen measurement reader version", result.stderr)
        self.assertEqual(output.read_bytes(), b"previous")

    def test_module_names(self):
        self.check_batches([self.select(f"D5/{name}") for name in VALID_SEGMENTS.split()])

    def test_batch_boundary(self):
        paths = [self.select(f"D5/A{n:02}") for n in reversed(range(32))]
        self.check_batches(paths)
        self.trace.unlink()
        self.env["STRATALINT_LEAN_PRODUCER_DLL"] = "caller-supplied.dll"
        self.check_batches([*paths, self.select("D5/A32")])

    def test_report_selection_and_log_directory(self):
        path = self.select("D5/Selected")
        self.env["STRATALINT_LEAN_REPORT_LOG_DIR"] = str(self.root / "report logs")
        for selection in ("", str(self.root / "selected fact keys.json"), " "):
            with self.subTest(selection=selection):
                self.env["STRATALINT_REPORT_FACT_SELECTION"] = selection
                self.check_batches([path])
                self.trace.unlink()

    def test_explicit_driver_uses_the_host_reader(self):
        path = self.select("D5/Selected")
        for driver in ("", "direct", "lake", "unsupported"):
            with self.subTest(driver=driver):
                self.env["STRATALINT_SCOPED_REPORT_DRIVER"] = driver
                self.check_batches([path])
                self.trace.unlink()

    def test_child_failure_stops_following_steps(self):
        self.select("D5/Selected")
        steps = ["build", "prepare", "report", "align"]
        for i, step in enumerate(steps):
            with self.subTest(step=step):
                self.env["FAIL_STEP"] = step
                result = self.call(code=1)
                self.assertEqual(result.stderr.strip(), "FROZEN_REFRESH_FAILED exit=19")
                self.assertNotIn("FROZEN_REFRESH_OK", result.stdout)
                self.assertEqual([c[0] for c in self.calls()], steps[:i + 1])
                self.trace.unlink()


if __name__ == "__main__":
    unittest.main()
