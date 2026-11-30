#!/usr/bin/env python3
"""Tests for scripts/argument_batch.py (owner decision 2026-11-07)."""

from __future__ import annotations

import sys
import json
import tempfile
import uuid
from unittest.mock import patch
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import argument_batch  # noqa: E402

SOLUTION = """module

public import TruthCore.Foo

@[expose] public section

/-! A module docstring
that spans lines and mentions
end of things, section headings and theorem names. -/

namespace TruthCore.Results.Bar
open TruthCore.Foo

namespace Control
def witness : Prop := True
end Control

section Helpers
/-- Helper, omitted from the Challenge. -/
theorem helper : True := trivial

/-- The advertised theorem. -/
theorem main (p : Prop) (hp : p) :
    p ∧ True :=
  ⟨hp, helper⟩
end Helpers

end TruthCore.Results.Bar
"""


class ChallengeTextTest(unittest.TestCase):
    def test_keeps_named_signatures_with_sorry_and_drops_helpers(self) -> None:
        text = argument_batch.challenge_text(SOLUTION, ["main"])
        self.assertIn("import TruthCore.Foo", text)
        self.assertNotIn("public import", text)
        self.assertNotIn("module", text.splitlines()[0])
        self.assertIn("theorem main (p : Prop) (hp : p) :\n    p ∧ True := by\n  sorry", text)
        self.assertNotIn("helper", text)
        self.assertIn("open TruthCore.Foo", text)
        self.assertIn("end TruthCore.Results.Bar", text)
        self.assertIn("namespace Control", text)
        self.assertIn("end Control", text)
        self.assertNotIn("end Helpers", text)
        self.assertIn("end of things, section headings and theorem names. -/", text)

    def test_long_doc_comment_of_an_omitted_declaration_is_dropped(self) -> None:
        # #2176: a doc comment of seven or more lines was left orphaned.
        doc = "\n".join(["/-- A helper whose doc comment is long."] + [f"Line {n}." for n in range(2, 9)] + ["End. -/"])
        solution = SOLUTION.replace("/-- Helper, omitted from the Challenge. -/", doc)
        text = argument_batch.challenge_text(solution, ["main"])
        self.assertNotIn("A helper whose doc comment", text)
        self.assertNotIn("Line 5.", text)
        self.assertNotIn("End. -/", text)
        self.assertIn("/-- The advertised theorem. -/\ntheorem main", text)

    def test_doc_comment_lines_are_never_read_as_declarations(self) -> None:
        # A kept theorem's doc comment whose lines begin with a keyword
        # (`instance`, `theorem`, `end`) stays whole.
        doc = "/-- The advertised theorem, composed from the\ninstance above; it\ntheorem-checks nothing.\nend of doc. -/"
        solution = SOLUTION.replace("/-- The advertised theorem. -/", doc)
        text = argument_batch.challenge_text(solution, ["main"])
        self.assertIn(doc + "\ntheorem main", text)

    def test_omitted_declaration_without_doc_keeps_the_preceding_doc(self) -> None:
        solution = SOLUTION.replace("/-- The advertised theorem. -/\n", "/-- The advertised theorem. -/\n"
                                    "theorem main (p : Prop) (hp : p) :\n    p ∧ True :=\n  ⟨hp, trivial⟩\n\n"
                                    "theorem other : True := trivial\n\n", 1)
        solution = solution.replace("theorem main (p : Prop) (hp : p) :\n    p ∧ True :=\n  ⟨hp, helper⟩",
                                    "theorem unused : True := trivial")
        text = argument_batch.challenge_text(solution, ["main"])
        self.assertIn("/-- The advertised theorem. -/\ntheorem main", text)
        self.assertNotIn("other", text)

    def test_missing_theorem_is_an_error(self) -> None:
        with self.assertRaises(SystemExit):
            argument_batch.challenge_text(SOLUTION, ["absent"])

    def test_qualified_names_resolve_within_their_namespaces(self) -> None:
        # A name qualified by its enclosing namespaces (fully, or relative to
        # an outer one, as a spec's theorem is to `batch.results`) selects
        # that declaration only; a bare name keeps every declaration so
        # written, as before.
        solution = SOLUTION.replace("end Helpers\n", "end Helpers\n\nnamespace Inner\n"
                                    "/-- Same bare name, inner namespace. -/\n"
                                    "theorem main : True :=\n  trivial\nend Inner\n")
        for name in ("Inner.main", "TruthCore.Results.Bar.Inner.main"):
            text = argument_batch.challenge_text(solution, [name])
            self.assertIn("namespace Inner\n/-- Same bare name, inner namespace. -/\n"
                          "theorem main : True := by\n  sorry\nend Inner", text)
            self.assertNotIn("theorem main (p : Prop)", text)
            self.assertNotIn("The advertised theorem", text)
        text = argument_batch.challenge_text(solution, ["TruthCore.Results.Bar.main"])
        self.assertIn("theorem main (p : Prop) (hp : p) :\n    p ∧ True := by\n  sorry", text)
        self.assertNotIn("Same bare name", text)
        text = argument_batch.challenge_text(solution, ["main"])
        self.assertIn("theorem main (p : Prop)", text)
        self.assertIn("theorem main : True := by", text)
        with self.assertRaises(SystemExit):
            argument_batch.challenge_text(solution, ["Control.main"])


class ChallengeSpecTheoremsTest(unittest.TestCase):
    """#2176: Comparator companions of a spec are kept or warned about."""

    SPEC = ('[batch]\nvocab = "TruthCore.Foo"\nresults = "TruthCore.Results.Bar"\n'
            '[[argument]]\nid = "x"\ntheorem = "main"\ncomparator_theorems = ["helper"]\n')

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.solution = self.root / "TruthCore/Results/Bar/Solution.lean"
        self.solution.parent.mkdir(parents=True)
        self.solution.write_text(SOLUTION)
        (self.root / "specs").mkdir()
        self.spec = self.root / "specs/bar.toml"
        self.spec.write_text(self.SPEC)
        patcher = patch.object(argument_batch, "ROOT", self.root)
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_spec_adds_companions(self) -> None:
        names = argument_batch.challenge_theorems(self.solution, [], self.spec)
        self.assertEqual(names, ["TruthCore.Results.Bar.main", "TruthCore.Results.Bar.helper"])
        text = argument_batch.challenge_text(SOLUTION, names)
        self.assertIn("theorem helper : True := by\n  sorry", text)

    def test_spec_names_resolve_within_namespaces(self) -> None:
        # Codex on #2270: spec theorems qualified below `batch.results`
        # (specs/summa-god-application.toml) were matched against the bare
        # name after `theorem` only, so `--spec` failed on them.
        solution = SOLUTION.replace("end Helpers\n", "end Helpers\n\nnamespace Inner.Deep\n"
                                    "theorem main : True :=\n  trivial\nend Inner.Deep\n")
        self.solution.write_text(solution)
        self.spec.write_text(self.SPEC.replace('theorem = "main"', 'theorem = "Inner.Deep.main"'))
        names = argument_batch.challenge_theorems(self.solution, [], self.spec)
        self.assertEqual(names, ["TruthCore.Results.Bar.Inner.Deep.main", "TruthCore.Results.Bar.helper"])
        text = argument_batch.challenge_text(solution, names)
        self.assertIn("namespace Inner.Deep\ntheorem main : True := by\n  sorry\nend Inner.Deep", text)
        self.assertNotIn("theorem main (p : Prop)", text)
        # Without --spec, naming the declaration by its bare name covers it.
        from contextlib import redirect_stderr
        from io import StringIO
        err = StringIO()
        with redirect_stderr(err):
            argument_batch.challenge_theorems(self.solution, ["main", "helper"], None)
        self.assertEqual(err.getvalue(), "")
        err = StringIO()
        with redirect_stderr(err):
            argument_batch.challenge_theorems(self.solution, ["helper"], None)
        self.assertIn("Inner.Deep.main", err.getvalue())

    def test_spec_for_another_module_is_an_error(self) -> None:
        self.spec.write_text(self.SPEC.replace("TruthCore.Results.Bar", "TruthCore.Results.Baz"))
        with self.assertRaises(SystemExit):
            argument_batch.challenge_theorems(self.solution, ["main"], self.spec)

    def test_without_spec_a_left_out_companion_is_warned_about(self) -> None:
        from contextlib import redirect_stderr
        from io import StringIO
        err = StringIO()
        with redirect_stderr(err):
            self.assertEqual(argument_batch.challenge_theorems(self.solution, ["main"], None), ["main"])
        self.assertIn("helper", err.getvalue())
        self.assertIn("--spec specs/bar.toml", err.getvalue())
        err = StringIO()
        with redirect_stderr(err):
            argument_batch.challenge_theorems(self.solution, ["main", "helper"], None)
        self.assertEqual(err.getvalue(), "")


class SpecLabelTest(unittest.TestCase):
    """#2176: an explicit spec label reaches an existing record; none keeps it."""

    def test_spec_label_wins_and_absent_label_keeps_the_record(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root / "corpus"
            for kind in ("statements", "definitions", "disambiguations"):
                (corpus / kind).mkdir(parents=True)
            spec = {
                "batch": {"vocab": "TruthCore.Test", "results": "TruthCore.Results.Test"},
                "statement": [{"id": "A test proposition", "paraphrase": "A", "lean": "A"},
                              {"id": "Another test proposition", "paraphrase": "B", "lean": "B"}],
                "argument": [{"id": "A test argument", "theorem": "main", "premises": ["A test proposition"],
                              "conclusion": "Another test proposition", "rule": "r", "meaning": "m"}],
                "relation": [{"id": "A test relation", "subject_kind": "statement",
                              "subject_id": "A test proposition", "predicate": "strengthens",
                              "object_kind": "statement", "object_id": "Another test proposition"}],
            }
            with patch.object(argument_batch, "ROOT", root), patch.object(argument_batch, "CORPUS", corpus):
                argument_batch.build_records(spec, True)

                def labels(kind: str) -> set[str]:
                    return {json.loads(p.read_text())["label"] for p in (corpus / kind).glob("*.json")}

                self.assertEqual(labels("arguments"), {"A test argument"})
                # A hand label on the inference is kept; labels absent from the spec stay.
                inference_path = next((corpus / "inferences").glob("*.json"))
                inference = json.loads(inference_path.read_text())
                inference["label"] = "A hand-given inference label"
                inference_path.write_text(json.dumps(inference, indent=2) + "\n")
                self.assertEqual(argument_batch.build_records(spec, False), [])
                # Corrected labels in the spec, with the old labels as handles.
                spec["statement"][0]["label"] = "A corrected test proposition"
                spec["argument"][0]["label"] = "A corrected test argument"
                spec["relation"][0]["label"] = "A corrected test relation"
                planned = argument_batch.build_records(spec, True)
                self.assertEqual(sorted(Path(name).parts[1] for name in planned),
                                 ["arguments", "relations", "results", "statements"])
                self.assertEqual(labels("statements"), {"A corrected test proposition", "Another test proposition"})
                self.assertEqual(labels("arguments"), {"A corrected test argument"})
                self.assertEqual(labels("relations"), {"A corrected test relation"})
                self.assertEqual(labels("inferences"), {"A hand-given inference label"})
                self.assertEqual(argument_batch.build_records(spec, False), [])


class HandlesTest(unittest.TestCase):
    """Spec handles resolve to uuids; new records get uuid4 ids and plain labels."""

    def test_legacy_handle_resolves_and_new_records_need_a_plain_label(self) -> None:
        from corpus_ids import is_uuid, legacy_uuid

        handles = argument_batch.Handles()
        self.assertEqual(handles.get("statement", "STMT-EXCLUDED-MIDDLE"),
                         legacy_uuid("statement", "STMT-EXCLUDED-MIDDLE"))
        minted = handles.get("statement", "brand new handle", "A brand new proposition for the test")
        self.assertTrue(is_uuid(minted))
        self.assertNotEqual(minted, legacy_uuid("statement", "brand new handle"))
        self.assertEqual(handles.ref("statement", "brand new handle"), minted)
        with self.assertRaises(SystemExit):
            handles.get("statement", "STMT-NOT-A-RECORD-YET")


class SenseForkGenerationTest(unittest.TestCase):
    def test_uuid_fork_records_are_stable_across_regeneration(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root / "corpus"
            statement_id = str(uuid.uuid4())
            senses = [str(uuid.uuid4()), str(uuid.uuid4())]
            for kind, records in {
                "statements": [{"id": statement_id, "label": "A test proposition", "paraphrase": "A"}],
                "definitions": [{"id": "e0b74ad0-25a4-4ce0-b739-7a99ba4c771c", "label": "Test sense", "term": "test"}],
                "disambiguations": [{"id": str(uuid.uuid4()), "term_label": "PRIOR", "senses": [
                    {"id": sid, "label": f"PRIOR_{n}"} for n, sid in enumerate(senses, 1)]}],
            }.items():
                (corpus / kind).mkdir(parents=True)
                for record in records:
                    (corpus / kind / f"{record['id']}.json").write_text(json.dumps(record))
            spec = {
                "batch": {"vocab": "TruthCore.Test", "results": "TruthCore.Results.Test"},
                "argument": [{"label": "Priority consequence", "rule": "identity", "meaning": "A implies A",
                    "research_comparisons": [{"target_statement_id": "A test proposition", "rival_statement_id": "A test proposition", "sense_definition_id": "Test sense", "outcome": "untested", "conditions": "test", "scope": "test", "coverage": "unknown", "exclusivity": "unknown", "next_step": "test"}],
                    "for_each_sense": {"term": "PRIOR", "senses": ["PRIOR_1", "PRIOR_2"]},
                    "cases": {f"PRIOR_{n}": {"theorem": f"case{n}", "premises": [statement_id],
                                               "conclusion": statement_id} for n in (1, 2)}}],
            }
            with patch.object(argument_batch, "ROOT", root), patch.object(argument_batch, "CORPUS", corpus):
                self.assertTrue(argument_batch.build_records(spec, True))
                records = [json.loads(p.read_text()) for p in (corpus / "arguments").glob("*.json")]
                self.assertEqual({r["term_senses"]["PRIOR"] for r in records}, set(senses))
                self.assertEqual(len({r["id"] for r in records}), 2)
                result = json.loads(next((corpus / "results").glob("*.json")).read_text())
                self.assertEqual(result["research_comparisons"][0]["target_statement_id"], statement_id)
                self.assertEqual(result["research_comparisons"][0]["sense_definition_id"], "e0b74ad0-25a4-4ce0-b739-7a99ba4c771c")
                self.assertEqual(argument_batch.build_records(spec, False), [])


class SpecOwnedArgumentFieldsTest(unittest.TestCase):
    """#2291: the spec owns an argument's bridges and sibling fields; a key it
    omits is not kept from the record."""

    def test_stale_record_fields_are_reported_and_removed(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root / "corpus"
            premise, conclusion = str(uuid.uuid4()), str(uuid.uuid4())
            senses = [str(uuid.uuid4()), str(uuid.uuid4())]
            disambiguation_id = str(uuid.uuid4())
            for kind, records in {
                "statements": [{"id": premise, "label": "A test premise", "paraphrase": "A"},
                               {"id": conclusion, "label": "A test conclusion", "paraphrase": "B"}],
                "definitions": [],
                "disambiguations": [{"id": disambiguation_id, "term_label": "PRIOR", "senses": [
                    {"id": sid, "label": f"PRIOR_{n}"} for n, sid in enumerate(senses, 1)]}],
            }.items():
                (corpus / kind).mkdir(parents=True)
                for record in records:
                    (corpus / kind / f"{record['id']}.json").write_text(json.dumps(record))
            spec_path = root / "spec.toml"
            spec_text = ('[batch]\nvocab = "TruthCore.Test"\nresults = "TruthCore.Results.Test"\n'
                         '[[argument]]\nid = "A test argument"\ntheorem = "main"\n'
                         f'premises = ["{premise}"]\nconclusion = "{conclusion}"\n'
                         'rule = "r"\nmeaning = "m"\n')
            stated = ('sense_bridges = [{ term = "PRIOR", from = "PRIOR_1", to = "PRIOR_2", '
                      f'statement_id = "{premise}" }}]\n'
                      f'strong_version_needed = {{ "{premise}" = "why" }}\n'
                      'sense_mixing_control = false\nweakening = "w"\n'
                      f'commitment_statement_ids = ["{premise}"]\nsenses = {{ PRIOR = "PRIOR_1" }}\n')
            stale = {"sense_bridges": [{"term": "PRIOR", "from": senses[0], "to": senses[1],
                                        "statement_id": premise}],
                     "strong_version_needed": {premise: "why"}, "sense_mixing_control": False,
                     "weakening": "w", "commitment_statement_ids": [premise],
                     "term_senses": {"PRIOR": senses[0]}}
            with patch.object(argument_batch, "ROOT", root), patch.object(argument_batch, "CORPUS", corpus):
                def check(fields: str) -> int:
                    spec_path.write_text(spec_text + fields)
                    try:
                        return argument_batch.check_specs([spec_path])
                    finally:
                        argument_batch.READ_CACHE = None

                def write(fields: str) -> dict:
                    spec_path.write_text(spec_text + fields)
                    argument_batch.build_records(argument_batch.tomllib.loads(spec_path.read_text()), True)
                    return json.loads(next((corpus / "arguments").glob("*.json")).read_text())

                # A record that states what its spec states regenerates unchanged,
                # with record fields the spec does not own.
                argument = write(stated)
                self.assertEqual({k: argument[k] for k in stale}, stale)
                argument["note"] = "a hand-kept field the spec does not own"
                argument["disambiguation_ids"] = [str(uuid.uuid4())]  # as `--fix` adds them
                next((corpus / "arguments").glob("*.json")).write_text(json.dumps(argument, indent=2) + "\n")
                self.assertEqual(check(stated), 0)
                # The spec omits every key (the #2291 gap): the stale record values
                # fail --check, and --write removes them and keeps the rest.
                self.assertEqual(check(""), 1)
                written = write("")
                self.assertFalse(set(stale) & set(written))
                self.assertEqual(written["note"], argument["note"])
                self.assertEqual(written["disambiguation_ids"], argument["disambiguation_ids"])
                self.assertEqual(check(""), 0)
                # An id the spec lists on an existing argument is added after the
                # record's own: --check reports it missing and --write adds it (#2308).
                listed = f'disambiguations = ["{disambiguation_id}"]\n'
                self.assertEqual(check(listed), 1)
                self.assertEqual(write(listed)["disambiguation_ids"],
                                 argument["disambiguation_ids"] + [disambiguation_id])
                self.assertEqual(check(listed), 0)
                self.assertEqual(check(""), 0)
                # An explicit empty list is written as one and replaces stale bridges.
                write(stated)
                self.assertEqual(check("sense_bridges = []\n"), 1)
                self.assertEqual(write("sense_bridges = []\n")["sense_bridges"], [])
                self.assertEqual(check("sense_bridges = []\n"), 0)


class IdempotenceTest(unittest.TestCase):
    """#1484: regenerating a committed spec writes nothing."""

    def test_relabelled_result_and_escaped_json_are_not_regenerated(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root / "corpus"
            for kind in ("statements", "definitions", "disambiguations"):
                (corpus / kind).mkdir(parents=True)
            spec = {
                "batch": {"vocab": "TruthCore.Test", "results": "TruthCore.Results.Test"},
                "statement": [{"id": "A test proposition…", "paraphrase": "A…", "lean": "A"}],
                "argument": [{"id": "A test argument", "theorem": "main", "premises": [],
                              "conclusion": "A test proposition…", "rule": "identity", "meaning": "A",
                              "description": "A, described", "comparator_theorems": ["helper"]}],
                "relation": [{"id": "A test relation", "subject_kind": "statement",
                              "subject_id": "A test proposition…", "predicate": "strengthens",
                              "object_kind": "statement", "object_id": "A test proposition…",
                              "verification_result_id": "A test argument"}],
            }
            spec_path = root / "spec.toml"
            with patch.object(argument_batch, "ROOT", root), patch.object(argument_batch, "CORPUS", corpus):
                self.assertTrue(argument_batch.build_records(spec, True))
                result_path = next((corpus / "results").glob("*.json"))
                result = json.loads(result_path.read_text())
                self.assertEqual(result["description"], "A, described")
                comparator = json.loads((root / result["comparator_config"]).read_text())
                self.assertEqual(comparator["theorem_names"],
                                 ["TruthCore.Results.Test.main", "TruthCore.Results.Test.helper"])
                # A later hand relabel of the result, and an ASCII-escaped statement file.
                result["label"] = "A relabelled result"
                result_path.write_text(json.dumps(result, indent=2) + "\n")
                spec["argument"][0]["label"] = "A relabelled result"
                statement_path = next((corpus / "statements").glob("*.json"))
                statement_path.write_text(json.dumps(json.loads(statement_path.read_text()), indent=2) + "\n")
                self.assertIn("\\u2026", statement_path.read_text())
                # #2176: the spec label now reaches the argument and its derived
                # inference label, and nothing else is rewritten.
                planned = argument_batch.build_records(spec, True)
                self.assertEqual(sorted(Path(name).parts[1] for name in planned), ["arguments", "inferences"])
                argument = json.loads(next((corpus / "arguments").glob("*.json")).read_text())
                inference = json.loads(next((corpus / "inferences").glob("*.json")).read_text())
                self.assertEqual(argument["label"], "A relabelled result")
                self.assertEqual(inference["label"], "A relabelled result (inference)")
                self.assertIn("\\u2026", statement_path.read_text())
                self.assertEqual(argument_batch.build_records(spec, False), [])
                spec_path.write_text('[batch]\nvocab = "TruthCore.Test"\nresults = "TruthCore.Results.Test"\n'
                                     '[[statement]]\nid = "A test proposition…"\nparaphrase = "A…"\nlean = "A"\n')
                try:
                    self.assertEqual(argument_batch.check_specs([spec_path]), 0)
                    spec_path.write_text(spec_path.read_text().replace('"A…"', '"B"'))
                    self.assertEqual(argument_batch.check_specs([spec_path]), 1)
                finally:
                    argument_batch.READ_CACHE = None


class ConnectionPlanTest(unittest.TestCase):
    """A `[statement.connection_plan]` table survives `records --write` and `--check`."""

    def test_plan_is_emitted_and_regenerates_unchanged(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root / "corpus"
            for kind in ("statements", "definitions", "disambiguations"):
                (corpus / kind).mkdir(parents=True)
            target = str(uuid.uuid4())
            (corpus / "statements" / f"{target}.json").write_text(
                json.dumps({"id": target, "label": "A root-route target", "paraphrase": "T"}))
            spec_path = root / "spec.toml"
            spec_path.write_text(
                '[batch]\nvocab = "TruthCore.Test"\nresults = "TruthCore.Results.Test"\n'
                '[[statement]]\nid = "A planned island"\nparaphrase = "P"\n'
                '[statement.connection_plan]\ntarget_statement_id = "A root-route target"\n'
                'missing_bridge = "P implies T."\nblocker = "No shared vocabulary yet."\n')
            with patch.object(argument_batch, "ROOT", root), patch.object(argument_batch, "CORPUS", corpus):
                spec = argument_batch.tomllib.loads(spec_path.read_text())
                self.assertTrue(argument_batch.build_records(spec, True))
                written = [json.loads(p.read_text()) for p in (corpus / "statements").glob("*.json")]
                planned = next(r for r in written if r["id"] != target)
                self.assertEqual(planned["connection_plan"], {
                    "target_statement_id": target, "missing_bridge": "P implies T.",
                    "blocker": "No shared vocabulary yet."})
                try:
                    self.assertEqual(argument_batch.check_specs([spec_path]), 0)
                    spec_path.write_text(spec_path.read_text().replace('"P implies T."', '"Other."'))
                    self.assertEqual(argument_batch.check_specs([spec_path]), 1)
                finally:
                    argument_batch.READ_CACHE = None
                spec["statement"][0]["connection_plan"]["issue"] = "1"
                with self.assertRaises(SystemExit):
                    argument_batch.build_records(spec, False)


class DuplicateLinkTest(unittest.TestCase):
    """#2282: a legacy id and its uuid name one definition, which is listed once."""

    def test_legacy_id_and_uuid_alias_are_listed_once(self):
        from corpus_ids import legacy_uuid
        definition = legacy_uuid("definition", "DEF-TEST-TERM")
        other = str(uuid.uuid4())
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root / "corpus"
            for kind in ("statements", "definitions", "disambiguations"):
                (corpus / kind).mkdir(parents=True)
            for record in ({"id": definition, "legacy_id": "DEF-TEST-TERM", "label": "Test term", "term": "t"},
                           {"id": other, "label": "Other term", "term": "o"}):
                (corpus / "definitions" / f"{record['id']}.json").write_text(json.dumps(record))
            links = [definition, other, "DEF-TEST-TERM", other]
            spec = {
                "batch": {"vocab": "TruthCore.Test", "results": "TruthCore.Results.Test"},
                "statement": [{"id": "A linked proposition", "paraphrase": "A", "definitions": links}],
                "argument": [{"id": "A linked argument", "theorem": "main", "premises": [],
                              "conclusion": "A linked proposition", "rule": "identity", "meaning": "A",
                              "definitions": links}],
            }
            with patch.object(argument_batch, "ROOT", root), patch.object(argument_batch, "CORPUS", corpus):
                self.assertTrue(argument_batch.build_records(spec, True))
                for kind in ("statements", "arguments"):
                    record = json.loads(next((corpus / kind).glob("*.json")).read_text())
                    self.assertEqual(record["definition_ids"], [definition, other])
                self.assertEqual(argument_batch.build_records(spec, False), [])


class CommandSmokeTests(unittest.TestCase):
    def test_empty_map(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "map.toml"
            path.write_text('target = "test"\n')
            self.assertEqual(argument_batch.check_map(path, False), 0)

    def test_materialized_map_mode_preserves_default_and_rejects_missing_text(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "map.toml"
            path.write_text('[[node]]\nid="STMT-EXCLUDED-MIDDLE"\nnew=true\ntext="Designed node"\n')
            self.assertEqual(argument_batch.check_map(path, False), 1)
            self.assertEqual(argument_batch.check_map(path, False, allow_materialized_nodes=True), 0)
            path.write_text('[[node]]\nid="STMT-EXCLUDED-MIDDLE"\nnew=true\n')
            self.assertEqual(argument_batch.check_map(path, False, allow_materialized_nodes=True), 1)

    def test_materialized_map_edges_match_only_declared_statement_identities(self):
        from corpus_ids import legacy_uuid
        statement = legacy_uuid("statement", "STMT-EXCLUDED-MIDDLE")
        other = legacy_uuid("statement", "STMT-CATHOLICISM-TRUE")
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "map.toml"
            text = ('[[node]]\nid="STMT-EXCLUDED-MIDDLE"\n[[edge]]\n'
                    f'premises=["{statement}"]\nconclusion="STMT-EXCLUDED-MIDDLE"\n')
            path.write_text(text)
            self.assertEqual(argument_batch.check_map(path, False), 1)
            self.assertEqual(argument_batch.check_map(path, False, allow_materialized_nodes=True), 0)
            path.write_text(text.replace(statement, other))
            self.assertEqual(argument_batch.check_map(path, False, allow_materialized_nodes=True), 1)

    def test_fix_without_arguments(self):
        from subprocess import CompletedProcess
        with patch.dict(argument_batch.os.environ, {"TRUTH_CLI": "truth"}), \
             patch.object(argument_batch.subprocess, "run", return_value=CompletedProcess([], 0, "", "")) as run:
            self.assertEqual(argument_batch.fix_disambiguations({}), 0)
        self.assertEqual(run.call_args.args[0], ["truth", "--root", str(argument_batch.ROOT), "check"])


if __name__ == "__main__":
    unittest.main()
