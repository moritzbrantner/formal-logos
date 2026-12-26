import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import verify_results  # noqa: E402

# Stands in for verify-result.sh: "bad" is rejected, "nap" takes a moment, "big" holds memory in a
# child process and then reports it, and "beside" runs until "big" was stopped.
FAKE = '''#!/usr/bin/env bash
echo "$1" >> "{log}"
[[ $1 != bad* ]] || {{ echo "comparator error: $1"; exit 1; }}
if [[ $1 == big && $(grep -c "^big$" "{log}") == 1 ]]; then
  python3 -c 'import pathlib, time; x = b"x" * (80 << 20); pathlib.Path("{log}.holds").touch(); time.sleep(60)'
fi
if [[ $1 == beside* ]]; then until [[ -e "{log}.stopped" ]]; do sleep 0.05; done; fi
if [[ $1 == nap* ]]; then sleep 0.5; fi
echo "Your solution is okay!"
'''


class VerifyResultsTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.log = self.root / "log"
        self.script = self.root / "verify"
        self.script.write_text(FAKE.format(log=self.log))
        self.script.chmod(0o755)

    def verify(self, ids, jobs, reserve=0, share=100000):
        out, err = io.StringIO(), io.StringIO()
        listed = self.root / "ids"
        listed.write_text("\n".join(ids) + "\n")
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            status = verify_results.main(["--jobs", str(jobs), "--memory-reserve-mb", str(reserve),
                                          "--memory-share-mb", str(share),
                                          "--results-file", str(listed)], self.script)
        return status, out.getvalue(), err.getvalue(), self.log.read_text().split()

    def test_every_result_runs_once_and_a_rejection_is_final(self):
        for jobs in (1, 3):
            with self.subTest(jobs=jobs):
                self.log.unlink(missing_ok=True)
                status, out, err, started = self.verify(["a", "bad-1", "b", "c"], jobs)
                self.assertEqual(status, 1)
                self.assertIn("comparator error: bad-1", out)
                self.assertIn("::error::Comparator verification failed for bad-1", err)
                self.assertIn("verified 3 of 4 results", out)
                self.assertEqual(sorted(started), ["a", "b", "bad-1", "c"])
        self.log.unlink()
        self.assertEqual(self.verify(["a", "b"], 2)[0], 0)

    def test_only_accepted_results_are_recorded(self):
        listed, record = self.root / "ids", self.root / "record"
        listed.write_text("a\nbad\nunkeyed\n")
        with mock.patch.object(verify_results.verification_ledger, "result_keys", lambda *_: {"a": "key-a", "bad": "key-bad"}), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            status = verify_results.main(["--jobs", "2", "--results-file", str(listed), "--record", str(record)], self.script)
        self.assertEqual((status, record.read_text()), (1, "key-a\n"))

    def test_low_memory_stops_the_largest_run_and_repeats_it_alone(self):
        self.stopped_once(reserve=1000)

    def test_a_run_over_its_share_is_stopped_and_repeated_alone(self):
        self.stopped_once(share=60)

    def stopped_once(self, reserve=0, share=100000):
        holds, stopped = Path(f"{self.log}.holds"), Path(f"{self.log}.stopped")
        real_kill = verify_results.os.killpg

        def kill(group, number):
            real_kill(group, number)
            stopped.touch()

        with mock.patch.object(verify_results, "WATCH_SECONDS", 0.05), \
                mock.patch.object(verify_results.os, "killpg", kill), \
                mock.patch.object(verify_results, "available_mb",
                                  lambda: 100 if holds.exists() and not stopped.exists() else 5000):
            status, out, _, started = self.verify(["beside-1", "big", "beside-2"], 3, reserve, share)
        self.assertEqual(status, 0, out)
        self.assertIn("stopped big after", out)
        self.assertEqual(sorted(started), ["beside-1", "beside-2", "big", "big"])
        self.assertEqual(started[-1], "big")
        self.assertIn("verified 3 of 3 results", out)

    def test_a_single_run_is_never_stopped(self):
        with mock.patch.object(verify_results, "available_mb", lambda: 1), \
                mock.patch.object(verify_results, "WATCH_SECONDS", 0.1):
            status, out, _, started = self.verify(["nap-1", "nap-2"], 1, reserve=1000)
        self.assertEqual((status, started), (0, ["nap-1", "nap-2"]))
        self.assertNotIn("stopped", out)


if __name__ == "__main__":
    unittest.main()
