"""Integration checks with compiled declarations. See lean-similarity.md for the historical replay."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from lean_test_support import requires_built

ROOT = Path(__file__).resolve().parents[1]
RUN = ["python3", "scripts/worker_env.py", "--", "lake", "env", "lean"]
PROGRAM = [*RUN, "--run", "scripts/LeanSimilarity.lean"]
DRAFT = "TruthCore.Causality.ActualizationConstituency"
PRIOR = "TruthCore.Causality.IntentionalUnity"


def search(*args, env=None):
    run = subprocess.run([*PROGRAM, *args], cwd=ROOT, env=env, text=True, capture_output=True)
    if run.returncode:
        raise AssertionError(run.stdout + run.stderr)
    return json.loads(run.stdout)


@unittest.skipIf(os.environ.get("TRUTH_CORE_LEAN_TESTS") == "false", "metadata-only job")
class LeanSimilarityTest(unittest.TestCase):
    def test_binders_constants_and_location(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            source = directory / "Example.lean"
            source.write_text("""namespace Example
def testA (_ _ : Nat) : Prop := True
def testB (_ _ : Nat) : Prop := False
def query : Prop := ∀ x y, testA x y
def renamed : Prop := ∀ z w, testA z w
def swapped : Prop := ∀ x y, testA y x
def different : Prop := ∀ x y, testB x y
def bundle : Prop := True ∧ (∀ x y, testA x y)
theorem earlier : renamed := fun _ _ => True.intro
theorem draft : query := fun _ _ => True.intro
end Example
""")
            subprocess.run([*RUN, f"--root={tmp}", "-o", str(source.with_suffix(".olean")), str(source)],
                           cwd=ROOT, check=True)
            env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ.get("LEAN_PATH", ""))
            report = search("Example.draft", "10", "Example", env=env)
        rows = {r["name"]: r for r in report["matches"]}
        self.assertTrue(report["advisory"])
        self.assertNotIn("Example.draft", rows)
        self.assertNotIn("Example.query", rows)
        self.assertEqual(report["compared"], "Example.query")
        same = rows["Example.renamed"]
        self.assertEqual((same["file"], same["line"], same["column"]), ("Example.lean", 5, 5))
        self.assertEqual(same["type"], "Prop")
        self.assertEqual([t["name"] for t in same["direct_theorems"]], ["Example.earlier"])
        self.assertIn("Example.testA", same["shared_constants"])
        self.assertAlmostEqual(same["score"], 1.0)
        self.assertLess(rows["Example.swapped"]["structure_score"], same["structure_score"])
        self.assertEqual(rows["Example.different"]["structure_score"], same["structure_score"])
        self.assertLess(rows["Example.different"]["score"], same["score"])
        self.assertEqual(rows["Example.bundle"]["component"], "R")
        self.assertAlmostEqual(rows["Example.bundle"]["score"], 1.0)

    def test_prior_excludes_query_and_transitive_importers(self):
        modules = {
            "Base": "def priorLaw : Prop := True",
            "Draft": "import Trial.Base\ndef goalLaw : Prop := True\ndef sibling : Prop := True",
            "Separate": "def independentLaw : Prop := True",
            "Later": "import Trial.Draft\ntheorem later : priorLaw := True.intro",
            "Root": "import Trial.Later\nimport Trial.Separate\ndef indirect : Prop := True",
        }
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / "Trial"
            directory.mkdir()
            env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ.get("LEAN_PATH", ""))
            for name, body in modules.items():
                source = directory / (name + ".lean")
                source.write_text(body + "\n")
                subprocess.run([*RUN, f"--root={tmp}", "-o", str(source.with_suffix(".olean")),
                                str(source)], cwd=ROOT, env=env, check=True)
            regular = search("goalLaw", "10", "Trial.Root", env=env)
            prior = search("goalLaw", "10", "Trial.Root", "--prior", env=env)
        self.assertFalse(regular["prior"])
        self.assertTrue(prior["prior"])
        self.assertEqual({r["name"] for r in regular["matches"]},
                         {"priorLaw", "sibling", "independentLaw", "later", "indirect"})
        self.assertEqual({r["name"] for r in prior["matches"]}, {"priorLaw", "independentLaw"})
        self.assertFalse(any(r["direct_theorems"] for r in prior["matches"]))

    @requires_built(PRIOR, DRAFT)
    def test_prior_laws_in_import_closure(self):
        report = search(DRAFT + ".UniformRoleLaw", "5", PRIOR, DRAFT)
        self.assertEqual(len(report["matches"]), 5)
        names = {r["name"] for r in report["matches"]}
        self.assertFalse(any(n.startswith(DRAFT + ".") for n in names))
        self.assertIn(PRIOR + ".LocalOperationUnityLaws", names)
        self.assertIn("TruthCore.Causality.ImitabilityPlurality.IdentityAndRankingLaws", names)


if __name__ == "__main__":
    unittest.main()
