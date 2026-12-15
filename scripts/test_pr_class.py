import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import pr_class as pc  # noqa: E402

RESULT = [
    ("A", "TruthCore/Results/Logic/New/Solution.lean"),
    ("A", "TruthCore/Results/Logic/New/Challenge.lean"),
    ("A", "corpus/arguments/a.json"),
    ("A", "corpus/inferences/i.json"),
    ("A", "corpus/results/r.json"),
    ("A", "results/r/comparator.json"),
    ("A", "specs/new.toml"),
    ("A", "corpus/attempts/t.json"),
    ("M", "corpus/attempts/old.json"),
    ("M", "TruthCore.lean"),
    ("M", "TruthCore/Imports/Results/Logic.lean"),
    ("M", "corpus/sense-inclusions.json"),
    ("M", "docs/handoff.md"),
]


def reader(records):
    return lambda path: records[path] if isinstance(records.get(path), str) else json.dumps(records.get(path, {}))


class PrClassTest(unittest.TestCase):
    def kind(self, changes, records=None):
        return pc.classify(changes, reader(records or {}))

    def test_new_results_over_existing_statements_are_consequence(self):
        self.assertEqual(self.kind(RESULT), ("consequence", []))

    def test_each_meaning_path(self):
        for path in [
            "corpus/definitions/d.json", "corpus/disambiguations/d.json", "corpus/lexicon/l.json",
            "corpus/statements/s.json", "corpus/relations/r.json", "corpus/claims/c.json",
            "corpus/sense-index-allowlist.json", "corpus/floor-amendments.json",
            "TruthCore/Floor/Vocabulary.lean", "TruthCore/Floor/Deeper/New.lean",
            "docs/investigation.json", "docs/calibration.json", "docs/method.md", "docs/notes/n.md",
            "TruthCore/Logic/NewVocabulary.lean",
            "corpus/configurations/c.json", "corpus/lexicon-config.json", "corpus/unknown-kind/x.json",
        ]:
            for status in ("A", "M", "D"):
                kind, reasons = self.kind(RESULT + [(status, path)])
                self.assertEqual((kind, len(reasons)), ("meaning", 1), (status, path))

    def test_changing_an_existing_result_is_meaning(self):
        for path in ["TruthCore/Results/Logic/Old/Challenge.lean", "TruthCore/Results/Logic/Old/Solution.lean",
                     "corpus/arguments/old.json", "corpus/results/old.json", "results/old/comparator.json"]:
            for status in ("M", "D"):
                self.assertEqual(self.kind(RESULT + [(status, path)])[0], "meaning", (status, path))

    def test_a_new_argument_with_a_bridge_is_meaning(self):
        for field, value in [("sense_bridges", [{"term": "T"}]), ("sense_mixing_control", True), ("superseded", {"by": "x"})]:
            kind, reasons = self.kind(RESULT, {"corpus/arguments/a.json": {field: value}})
            self.assertEqual(kind, "meaning")
            self.assertIn(field, reasons[0])
        self.assertEqual(self.kind(RESULT, {"corpus/arguments/a.json": {"sense_bridges": []}})[0], "consequence")

    def test_a_new_result_file_that_declares_more_than_theorems_is_meaning(self):
        path = "TruthCore/Results/Logic/New/Solution.lean"
        theorems = "import Mathlib\n\n/-- A definition is mentioned here. -/\ntheorem t : True := trivial\n\nlemma u : True := trivial\n"
        self.assertEqual(self.kind(RESULT, {path: theorems})[0], "consequence")
        for line in ["def carrier := Bool", "private def helper := 1", "noncomputable def f := 1", "structure S where",
                     "inductive W3 where", "axiom a : False", "instance : Inhabited Nat := ⟨0⟩", "@[simp] def g := 1",
                     "abbrev A := Nat", "opaque o : Nat", "class C where"]:
            kind, reasons = self.kind(RESULT, {path: theorems + line + "\n"})
            self.assertEqual(kind, "meaning", line)
            self.assertIn("declares more than theorems", reasons[0])

    def test_tooling_and_pages_are_other(self):
        kind, reasons = self.kind(RESULT + [("M", "scripts/preflight.sh"), ("A", "apps/corpus-explorer/src/x.ts")])
        self.assertEqual((kind, len(reasons)), ("other", 2))
        # meaning wins over other
        self.assertEqual(self.kind([("M", "scripts/preflight.sh"), ("M", "corpus/statements/s.json")])[0], "meaning")


if __name__ == "__main__":
    unittest.main()
