"""Compare the two shipped recorders on the same invocation and destination."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


PACKAGE = Path(os.environ["COMPILED_JUDGE_TEST_PAYLOAD"]).resolve()
NATIVE = PACKAGE / "trureturing-compiled-judge-runtime"
HISTORICAL = PACKAGE / "tools/lean-inspector/build_work.py"
COMPLETE = "Build completed successfully (2 jobs).\n"
PROJECT = "✔ [1/2] (Optional) Built host/Project:olean\n"
DEPENDENCY = "✔ [1/2] Built dependency/tool:exe\n"
UNKNOWN = "✔ [1/2] Built Unknown\n"
PREVIOUS = b'{"prior":true}\n'


class BuildWork(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.logs = self.root / "logs"
        self.logs.mkdir()
        self.work = self.root / "build-work.json"
        for name in [".lake/build/lib/lean/Project.olean", ".lake/packages/dep/.lake/build/bin/tool"]:
            path = self.root / name
            path.parent.mkdir(parents=True)
            path.touch()
        for phase in ["programs", "report"]:
            for suffix, value in [("exit", "0"), ("stdout", COMPLETE), ("stderr", "")]:
                (self.logs / f"{phase}.{suffix}.log").write_text(value)
        (self.logs / "native-work.jsonl").write_text("")

    def compare(self, phases, expected):
        results = []
        for command in ([sys.executable, "-B", HISTORICAL], [NATIVE, "record-build-work"]):
            self.work.write_bytes(PREVIOUS)
            previous = self.work.with_suffix(".previous")
            previous.unlink(missing_ok=True)
            os.link(self.work, previous)
            run = subprocess.run([*command, self.root, self.logs, self.work, *phases],
                                 capture_output=True, env=os.environ | {"GITHUB_RUN_ID": "é\x7f𝄞"})
            fact = self.work.read_bytes()
            observations = [line for line in run.stdout.splitlines() if line.startswith(b"LEAN_BUILD_WORK ")]
            self.assertEqual(run.returncode, 2 if expected is None else 0, run.stderr)
            self.assertEqual(previous.read_bytes(), PREVIOUS)
            self.assertFalse(list(self.root.glob(".build-work-*")))
            if expected is None:
                self.assertEqual(fact, PREVIOUS)
                self.assertTrue(run.stderr.startswith(b"LEAN_BUILD_WORK_UNKNOWN "), run.stderr)
                self.assertFalse(observations)
            else:
                value = json.loads(fact)
                self.assertEqual((value["report"], value["programs"]), expected)
                self.assertEqual(len(observations), 1)
            results.append((fact, observations))
        self.assertEqual(*results)

    def test_lake_and_native_counts(self):
        for output, activity, expected in [
            (COMPLETE, "", 0),
            (DEPENDENCY + COMPLETE, "", 0),
            (UNKNOWN + COMPLETE, "", None),
            (PROJECT + UNKNOWN + COMPLETE, '{"kind":"aggregate","count":2}', 3),
            (UNKNOWN + COMPLETE, '{"kind":"extract","count":3}', 3),
            (PROJECT + DEPENDENCY + COMPLETE, '{"kind":"extract","count":18446744073709551615}', 2**64),
            (PROJECT + COMPLETE, '{"kind":"extract","count":123456789012345678901}', 123456789012345678902),
            ("incomplete\n", '{"kind":"extract","count":-0}', None),
            ("incomplete\n", '{"kind":"extract","count":1}', 1),
            (UNKNOWN + "\u2028" + PROJECT + COMPLETE, "", 1),
        ]:
            with self.subTest(output=output, activity=activity):
                (self.logs / "report.stdout.log").write_text(output)
                (self.logs / "native-work.jsonl").write_text(activity)
                self.compare(["report", "programs"], (expected, 0))
        (self.logs / "programs.exit.log").write_text("1")
        self.compare(["programs"], (0, None))
        self.compare([], (0, 0))

    def test_failures_preserve_the_published_record(self):
        for row in ['{"kind":"other","count":1}', '{"kind":"extract","count":true}',
                    '{"kind":"aggregate","count":-1}', '{"kind":"aggregate","count":1.0}',
                    '{"kind":"extract","count":"9"}', '{"kind":"extract"}', 'null', '{']:
            with self.subTest(row=row):
                (self.logs / "native-work.jsonl").write_text('{"kind":"extract","count":3}\n' + row)
                self.compare(["report"], None)
        (self.logs / "report.stdout.log").unlink()
        self.compare(["report"], None)

    def test_interruption_preserves_the_published_record(self):
        activity = self.logs / "native-work.jsonl"
        activity.unlink()
        os.mkfifo(activity)
        self.work.write_bytes(PREVIOUS)
        with subprocess.Popen([NATIVE, "record-build-work", self.root, self.logs, self.work, "report"],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            with activity.open("w") as writer:
                writer.write('{"kind":"extract","count":1}\n')
                writer.flush()
                self.assertEqual(self.work.read_bytes(), PREVIOUS)
                child.terminate()
                child.communicate(timeout=10)
        self.assertLess(child.returncode, 0)
        self.assertEqual(self.work.read_bytes(), PREVIOUS)
        self.assertFalse(list(self.root.glob(".build-work-*")))


if __name__ == "__main__":
    unittest.main()
