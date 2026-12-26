import contextlib
import io
import os
import random
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import affected_results as ar  # noqa: E402
import verification_ledger as ledger  # noqa: E402
import worker_env  # noqa: E402
from test_affected_results import Fixture  # noqa: E402

IDS = ["RESULT-A", "RESULT-B", "RESULT-C"]


class LedgerTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        base = Path(directory.name)
        self.root, self.home = base / "repo", base / "verifier"
        self.root.mkdir()
        self.fixture = Fixture(self.root)
        for name in (*ar.VERIFICATION_PATH_SCRIPTS, *ledger.ENVIRONMENT_FILES, "verifier/src/main.rs",
                     *(f"{d}/action.yml" for d in ledger.CHECKER_DIRECTORIES)):
            self.write(self.root / name, f"content of {name}\n")
        for name in worker_env.BINARIES:
            self.write(self.home / name, f"binary {name}\n")
        self.before = self.keys()
        self.assertEqual(sorted(self.before), IDS)

    @staticmethod
    def write(path, text):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def keys(self):
        return ledger.result_keys(self.root, IDS, self.home)

    def changed(self):
        after = self.keys()
        return [r for r in IDS if after.get(r) != self.before[r]]

    def append(self, path, text="\n-- edit\n"):
        path.write_text(path.read_text() + text)

    def test_keys_are_distinct_and_stable(self):
        self.assertEqual(len(set(self.before.values())), 3)
        self.assertEqual(self.changed(), [])

    def test_every_checker_and_environment_input_changes_every_key(self):
        inputs = [*ledger.checker_files(self.root), *(self.home / name for name in worker_env.BINARIES)]
        self.assertGreater(len(inputs), len(ar.VERIFICATION_PATH_SCRIPTS) + 7)
        for path in inputs:
            with self.subTest(path=path):
                old = path.read_text()
                path.write_text(old + "x")
                self.assertEqual(self.changed(), IDS)
                path.write_text(old)
        self.write(self.root / "verifier/src/new.rs", "")
        self.assertEqual(self.changed(), IDS)

    def test_runner_image_release_changes_every_key(self):
        old = os.environ.get("ImageOS")
        self.addCleanup(lambda: os.environ.pop("ImageOS", None) if old is None else os.environ.update(ImageOS=old))
        os.environ["ImageOS"] = "other"
        self.assertEqual(self.changed(), IDS)

    def test_sources_and_config_change_only_the_results_that_reach_them(self):
        self.append(self.root / "TruthCore/Unused.lean")
        self.assertEqual(self.changed(), [])
        self.append(self.root / "TruthCore/Base.lean")  # A.Solution imports it through Mid
        self.assertEqual(self.changed(), ["RESULT-A"])
        self.append(self.root / "TruthCore/Results/C/Challenge.lean")
        self.assertEqual(self.changed(), ["RESULT-A", "RESULT-C"])
        self.append(self.root / "results/RESULT-B/comparator.json", "\n")
        self.assertEqual(self.changed(), IDS)

    def test_unusual_import_forms_are_followed(self):
        for line in ("module public import TruthCore.Unused", "import all TruthCore.Unused",
                     "import\n  TruthCore.Unused", "import TruthCore.«Unused»"):
            with self.subTest(line=line):
                path = self.root / "TruthCore/Results/C/Solution.lean"
                path.write_text(line + "\ntheorem t : True := trivial\n")
                self.before = self.keys()
                self.append(self.root / "TruthCore/Unused.lean")
                self.assertEqual(self.changed(), ["RESULT-C"])

    def test_incomplete_inputs_give_no_key(self):
        path = self.root / "TruthCore/Mid.lean"
        old = path.read_text()
        for text in ("import TruthCore.Missing\n", 'def x := include_str "x.txt"\n', "#eval IO.FS.readFile \"x\"\n",
                     "open IO\n#eval FS.readFile \"x\"\n", "#eval IO.monoMsNow\n"):
            path.write_text(text)
            self.assertEqual(sorted(self.keys()), ["RESULT-B", "RESULT-C"], text)
        path.write_text(old)
        for missing in (self.home / worker_env.BINARIES[0], self.root / "lake-manifest.json"):
            content = missing.read_text()
            missing.unlink()
            self.assertEqual(self.keys(), {})
            missing.write_text(content)

    def pending(self, *options):
        """What `plan`, the command CI runs, leaves to verify, given a ledger with every old key."""
        out = self.root.parent / "plan"
        out.mkdir(exist_ok=True)
        (out / "ids").write_text("".join(f"{r}\n" for r in IDS))
        (out / "ledger").write_text("".join(f"{key}\n" for key in self.before.values()))
        environment = {"TRUTH_CORE_VERIFIER_HOME": str(self.home), "GITHUB_OUTPUT": "", "GITHUB_STEP_SUMMARY": ""}
        with mock.patch.dict(os.environ, environment), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(ledger.main([
                "--root", str(self.root), "plan", "--results-file", str(out / "ids"), "--mode", "subset",
                "--ledger", str(out / "ledger"), "--pending", str(out / "pending"), "--reused", str(out / "reused"),
                *options]), 0)
        return (out / "pending").read_text().split()

    def test_changing_any_key_input_verifies_the_result_again(self):
        # Spelled out, not taken from the code: removing an input from the key must fail here.
        files = [
            "scripts/verify-all.sh", "scripts/verify_results.py", "scripts/verify-result.sh",
            "scripts/verification_ledger.py", "scripts/affected_results.py", "scripts/result_configs.py",
            "scripts/corpus_records.py", "scripts/corpus_ids.py", "scripts/worker_env.py",
            "scripts/bootstrap-verifier.sh", "scripts/verifier-pins.env", "verifier/src/main.rs",
            ".github/actions/lean-setup/action.yml", ".github/actions/release-setup/action.yml",
            ".github/actions/verifier-setup/action.yml",
            "lean-toolchain", "lakefile.toml", "lake-manifest.json",
            "results/RESULT-A/comparator.json",
            "TruthCore/Results/A/Challenge.lean", "TruthCore/Results/A/Solution.lean",
            "TruthCore/Mid.lean", "TruthCore/Base.lean",  # imported directly and transitively
        ]
        binaries = ["rust-target/release/truth-core-comparator", "lean4export/.lake/build/bin/lean4export",
                    "bin/landrun", "nanoda_lib/target/release/nanoda_bin"]
        self.assertEqual(self.pending(), [])
        for path in [*(self.root / f for f in files), *(self.home / b for b in binaries)]:
            with self.subTest(changed=str(path)):
                old = path.read_text()
                path.write_text(old + "\n")
                self.assertIn("RESULT-A", self.pending())
                path.write_text(old)
                self.assertEqual(self.pending(), [])
        for name, change in (("OS", mock.patch.object(ledger.platform, "system", lambda: "Other")),
                             ("architecture", mock.patch.object(ledger.platform, "machine", lambda: "other")),
                             ("runner image", mock.patch.dict(os.environ, {"ImageOS": "other"}))):
            with self.subTest(changed=name), change:
                self.assertEqual(self.pending(), IDS)
        with self.subTest(changed="config path"):
            record = self.root / "corpus/results/RESULT-A.json"
            old = record.read_text()
            self.write(self.root / "results/moved/comparator.json",
                       (self.root / "results/RESULT-A/comparator.json").read_text())
            record.write_text(old.replace("results/RESULT-A/", "results/moved/"))
            self.assertEqual(self.pending(), ["RESULT-A"])
            record.write_text(old)
        self.assertEqual(self.pending(), [])
        self.assertEqual(self.pending("--fresh"), IDS)

    def test_split_keeps_a_sample_pending(self):
        known = set(self.before.values())
        rng = random.Random(1)
        self.assertEqual(ledger.split(IDS, self.before, known, 0, rng), ([], IDS))
        self.assertEqual(ledger.split(IDS, self.before, set(), 0, rng), (IDS, []))
        self.assertEqual(ledger.split(IDS, {}, known, 0, rng), (IDS, []))
        pending, reused = ledger.split(IDS, self.before, known, 2, rng)
        self.assertEqual((len(pending), sorted(pending + reused)), (2, IDS))
        self.assertEqual(ledger.split(IDS, self.before, known, 60, rng), (IDS, []))
        # Results that are pending anyway count towards the sample.
        partial = {self.before["RESULT-A"], self.before["RESULT-B"]}
        self.assertEqual(ledger.split(IDS, self.before, partial, 1, rng), (["RESULT-C"], IDS[:2]))

    def test_reading_ignores_damaged_lines_and_keeps_the_order(self):
        directory = self.root / "ledgers"
        a, b = "a" * 64, "b" * 64
        self.write(directory / "main/keys.txt", f"{b}\nnot a key\n{a[:-1]}\n{a} \n{a}\n{b}\n")
        self.assertEqual(ledger.read_ledgers([directory]), [b, a])
        self.assertEqual(ledger.read_ledgers([directory / "missing"]), [])


if __name__ == "__main__":
    unittest.main()
