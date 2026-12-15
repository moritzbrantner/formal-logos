import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import floor_freeze as ff  # noqa: E402

LEAN = """module

public import Mathlib.Logic.Relation

/-!
# Module text

def notADeclaration := inside a module comment
-/

@[expose] public section

namespace TruthCore.Floor

/-- The primitives. -/
structure Vocabulary (World Thing : Type) where
  /-- **Actual.** The world that obtains. -/
  actual : World
  /-- **Exists.** -/
  existsAt : World → Thing → Prop

variable {World Thing : Type}

/-- **Exists**, simply: exists at the actual world. -/
def ExistsActually (V : Vocabulary World Thing) (x : Thing) : Prop :=
  V.existsAt V.actual x

/-- Something exists. -/
def SomethingExists (V : Vocabulary World Thing) : Prop :=
  ∃ x, ExistsActually V x

theorem somethingExists_of (V : Vocabulary World Thing) (x : Thing)
    (h : ExistsActually V x) : SomethingExists V :=
  ⟨x, h⟩

end TruthCore.Floor
"""

DEFINITION = {
    "id": "11111111-1111-4111-8111-111111111111",
    "label": "EXISTS_1: exists at the actual world",
    "term": "exists",
    "definition": "`ExistsActually V x`: x exists at the actual world.",
    "basis": "stipulative",
    "note": "Stipulated.",
    "lean_declaration": "TruthCore.Floor.ExistsActually",
}
STATEMENT = {
    "id": "22222222-2222-4222-8222-222222222222",
    "label": "Something EXISTS_1",
    "paraphrase": "Something exists.",
    "lean_declaration": "TruthCore.Floor.SomethingExists",
    "definition_ids": ["11111111-1111-4111-8111-111111111111"],
}
OTHER = {"id": "33333333-3333-4333-8333-333333333333", "label": "x", "paraphrase": "y",
         "lean_declaration": "TruthCore.Logic.Other"}
VOCABULARY = "TruthCore/Floor/Vocabulary.lean"


class FloorFreezeTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.git("init", "-q")
        self.write(VOCABULARY, LEAN)
        self.write_json("corpus/definitions/d.json", DEFINITION)
        self.write_json("corpus/statements/s.json", STATEMENT)
        self.write_json("corpus/statements/other.json", OTHER)
        self.commit()

    def tearDown(self):
        self.tmp.cleanup()

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args],
                       cwd=self.root, check=True, capture_output=True)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "c")

    def write(self, relative, text):
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def write_json(self, relative, data):
        self.write(relative, json.dumps(data, indent=2, ensure_ascii=False) + "\n")

    def replace(self, old, new):
        self.assertIn(old, LEAN)
        self.write(VOCABULARY, LEAN.replace(old, new))

    def run_check(self):
        lines = []
        return ff.check(self.root, "HEAD", lines.append), "\n".join(lines)

    def amend(self, target, review="docs/reviews/pr-0001.md", **over):
        """Append the amendment the failing check asks for."""
        ok, text = self.run_check()
        self.assertFalse(ok)
        template = next(json.loads(line) for line in text.splitlines()
                        if line.strip().startswith("{") and json.loads(line)["target"] == target)
        template.update({"date": "2026-12-15", "reason": "corrected", "review": review}, **over)
        existing = ff.amendments(ff.Tree(self.root))
        self.write_json(ff.AMENDMENTS, existing + [template])

    def test_entries(self):
        entries = ff.frozen_entries(ff.Tree(self.root))
        self.assertEqual(sorted(entries), [
            "definition:11111111-1111-4111-8111-111111111111",
            "lean:TruthCore.Floor.ExistsActually",
            "lean:TruthCore.Floor.SomethingExists",
            "lean:TruthCore.Floor.Vocabulary",
            "statement:22222222-2222-4222-8222-222222222222",
        ])
        self.assertEqual(entries, ff.frozen_entries(ff.Tree(self.root, "HEAD")))

    def test_unchanged_passes(self):
        self.assertTrue(self.run_check()[0])

    def test_free_changes_pass(self):
        # a theorem's statement and proof, a new definition, a new file, a record's note and links
        self.write(VOCABULARY, LEAN.replace("  ⟨x, h⟩", "  Exists.intro x h").replace(
            "end TruthCore.Floor", "/-- New. -/\ndef Nothing (V : Vocabulary World Thing) : Prop :=\n"
            "  ¬ SomethingExists V\n\nend TruthCore.Floor"))
        self.write("TruthCore/Floor/More.lean", "module\n\nnamespace TruthCore.Floor.More\n\ndef one : Nat := 1\n\n"
                   "end TruthCore.Floor.More\n")
        self.write_json("corpus/definitions/d.json", {**DEFINITION, "note": "Reworded note."})
        self.write_json("corpus/statements/s.json", {**STATEMENT, "definition_ids": [], "connection_plan": {}})
        self.write_json("corpus/statements/other.json", {**OTHER, "paraphrase": "changed"})
        ok, text = self.run_check()
        self.assertTrue(ok, text)
        self.assertIn("2 new", text)

    def test_changed_body_fails(self):
        self.replace("  V.existsAt V.actual x", "  ∀ w, V.existsAt w x")
        ok, text = self.run_check()
        self.assertFalse(ok)
        self.assertIn("lean:TruthCore.Floor.ExistsActually changed", text)
        self.assertNotIn("SomethingExists changed", text)

    def test_changed_doc_comment_fails(self):
        self.replace("/-- Something exists. -/", "/-- Something concrete exists. -/")
        self.assertIn("lean:TruthCore.Floor.SomethingExists changed", self.run_check()[1])

    def test_new_structure_field_fails(self):
        self.replace("  existsAt : World → Thing → Prop\n",
                     "  existsAt : World → Thing → Prop\n  law : ∀ x, existsAt actual x\n")
        self.assertIn("lean:TruthCore.Floor.Vocabulary changed", self.run_check()[1])

    def test_changed_variable_line_fails_what_follows(self):
        self.replace("variable {World Thing : Type}", "variable {World Thing : Type} [Inhabited World]")
        text = self.run_check()[1]
        self.assertIn("lean:TruthCore.Floor.ExistsActually changed", text)
        self.assertNotIn("lean:TruthCore.Floor.Vocabulary changed", text)

    def test_removed_or_renamed_fails(self):
        self.replace("def SomethingExists", "def SomethingIsThere")
        self.assertIn("lean:TruthCore.Floor.SomethingExists was removed", self.run_check()[1])

    def test_record_meaning_fields_fail(self):
        self.write_json("corpus/definitions/d.json", {**DEFINITION, "definition": "x exists at every world."})
        self.write_json("corpus/statements/s.json", {**STATEMENT, "lean_declaration": "TruthCore.Logic.Other"})
        text = self.run_check()[1]
        self.assertIn("definition:11111111-1111-4111-8111-111111111111 changed", text)
        self.assertIn("statement:22222222-2222-4222-8222-222222222222 was removed", text)

    def test_subdirectories_are_frozen(self):
        nested = "TruthCore/Floor/Deeper/More.lean"
        self.write(nested, "module\n\nnamespace TruthCore.Floor.Deeper\n\ndef one : Nat := 1\n\nend TruthCore.Floor.Deeper\n")
        self.commit()
        self.write(nested, (self.root / nested).read_text().replace(":= 1", ":= 2"))
        self.assertIn("lean:TruthCore.Floor.Deeper.one changed", self.run_check()[1])

    def test_deleted_record_fails(self):
        (self.root / "corpus/statements/s.json").unlink()
        self.assertIn("statement:22222222-2222-4222-8222-222222222222 was removed", self.run_check()[1])

    def test_amendment_with_review_passes(self):
        self.replace("  V.existsAt V.actual x", "  ∀ w, V.existsAt w x")
        self.amend("lean:TruthCore.Floor.ExistsActually")
        ok, text = self.run_check()
        self.assertFalse(ok)
        self.assertIn("the review file docs/reviews/pr-0001.md does not exist", text)
        self.write("docs/reviews/pr-0001.md", "review\n")
        ok, text = self.run_check()
        self.assertTrue(ok, text)
        # once committed, the amendment is history: a later change needs its own
        self.commit()
        self.assertTrue(self.run_check()[0])
        self.write(VOCABULARY, LEAN.replace("  V.existsAt V.actual x", "  True"))
        self.assertFalse(self.run_check()[0])

    def test_amendment_needs_reason_and_review_path(self):
        self.replace("  V.existsAt V.actual x", "  ∀ w, V.existsAt w x")
        self.amend("lean:TruthCore.Floor.ExistsActually", review="notes.md", reason=" ")
        text = self.run_check()[1]
        self.assertIn("`reason` is empty", text)
        self.assertIn("`review` must name a file docs/reviews/pr-NNNN.md", text)

    def test_amendment_without_change_fails(self):
        entry = {"target": "lean:TruthCore.Floor.ExistsActually", "from": "a", "to": "b", "date": "2026-12-15",
                 "reason": "in advance", "review": "docs/reviews/pr-0001.md"}
        self.write("docs/reviews/pr-0001.md", "review\n")
        self.write_json(ff.AMENDMENTS, [entry])
        ok, text = self.run_check()
        self.assertFalse(ok)
        self.assertIn("matches no change", text)

    def test_amendments_only_grow(self):
        self.replace("  V.existsAt V.actual x", "  ∀ w, V.existsAt w x")
        self.amend("lean:TruthCore.Floor.ExistsActually")
        self.write("docs/reviews/pr-0001.md", "review\n")
        self.commit()
        first = ff.amendments(ff.Tree(self.root))[0]
        self.write_json(ff.AMENDMENTS, [{**first, "reason": "rewritten"}])
        self.assertIn("the list only grows", self.run_check()[1])
        self.write_json(ff.AMENDMENTS, [])
        self.assertIn("the list only grows", self.run_check()[1])

    def test_unknown_top_level_line_fails_closed(self):
        self.replace("variable {World Thing : Type}", "notation \"⊨\" => True")
        with self.assertRaises(ff.FreezeError):
            self.run_check()

    def test_declaration_text_inside_comments_is_not_a_declaration(self):
        entries = ff.lean_entries("x.lean", LEAN)
        self.assertNotIn("lean:notADeclaration", entries)
        self.assertNotIn("lean:TruthCore.Floor.notADeclaration", entries)


if __name__ == "__main__":
    unittest.main()
