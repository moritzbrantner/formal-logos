"""The binding policy of `scripts/Discover.lean` (`truth discover`) on fixtures.

A sense tag on a whole binder identifies two binders of different modules; a
tag with fixed arguments (`CausesIn _ _ esse`, key `sense|_ _ esse`) describes
only that partial application and must never identify the full relations
(Codex P1 on #1796, AGENTS.md invariant 9). The fixture modules in
`scripts/testdata/discover-binding/` import only Init; the scratch file is
assembled as `truth discover` assembles it (`scratch_text` in
`truth/src/discover.rs`), with the transcription probe stubbed because no
target here reaches it as a finding.

#1845 adds: a schema built by recursion (`conv`, standing in for
`convergenceFormula`) evaluated by its equations before Duper, with a negative
control and a re-elaboration of the certification text; a projection
alternative that only a dropped premise introduced is not ambiguous; and the
vocabulary export marks a structure binder used only through one field.

The prove-sweep portfolio (`PORTFOLIO` and `PRELUDE` of
`truth/src/prove_sweep.rs`, read from that source, not restated) runs inside
the search: it closes a goal Duper has no premise for, and a portfolio proof
that rests on a library theorem outside the bundle is rejected.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOL = ROOT / "scripts" / "Discover.lean"
FIXTURES = ROOT / "scripts" / "testdata" / "discover-binding"
DUPER = ROOT / ".lake" / "packages" / "Duper" / ".lake" / "build" / "lib" / "lean" / "Duper.olean"
MODULES = ["DiscoverFixtureTarget", "DiscoverFixturePremise"]
TARGET = "TruthCore.DiscoverFixtureTarget.Target"
PREMISE = "TruthCore.DiscoverFixturePremise.Premise"


def skip_reason() -> str | None:
    if os.environ.get("TRUTH_CORE_LEAN_TESTS") == "false":
        return "Lean integration tests are outside this metadata-only CI job"
    if not shutil.which("lake"):
        return "needs the Lean toolchain (lake)"
    if not DUPER.is_file() and not os.environ.get("CI"):
        return "needs Duper built (`lake build Duper`)"
    return None


SWEEP = ROOT / "truth" / "src" / "prove_sweep.rs"


def sweep_source() -> tuple[str, list[list[str]], list[str]]:
    """`PRELUDE`, `PORTFOLIO` and `PORTFOLIO_IMPORTS` of prove-sweep's source."""
    source = SWEEP.read_text()
    prelude = re.search(r'pub const PRELUDE: &str = r#"(.*?)"#;', source, re.S).group(1)
    block = re.search(r"pub const PORTFOLIO: &\[\(&str, &str\)\] = &\[(.*?)\];", source, re.S).group(1)
    portfolio = [list(pair) for pair in re.findall(r'\("([^"]+)", "([^"]+)"\)', block)]
    imports = re.findall(r'"([^"]+)"', re.search(r"pub const PORTFOLIO_IMPORTS[^=]*= &\[(.*?)\];", source, re.S).group(1))
    return prelude, portfolio, imports


def lean_string(text: str) -> str:
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def tags(relation_key: str) -> list[list[str]]:
    rows = []
    for decl, relation in ((TARGET, "CausesIn"), (PREMISE, "Causes")):
        rows += [[decl, "B", "carrier"], [decl, "a", "element"], [decl, relation, relation_key]]
    return rows


def scratch(commands: list[str], portfolio: bool = False) -> str:
    body = "\n".join(line for line in TOOL.read_text().splitlines() if not line.startswith("import "))
    imports = ["Duper", "Lean"] + [f"TruthCore.{m}" for m in MODULES]
    tactics = '\nmacro "prove_sweep_probe" : tactic => `(tactic| fail "stub")\n\n'
    if portfolio:
        prelude, _, extra = sweep_source()
        imports += extra
        tactics = "\n" + prelude + "\n"
    return (
        "".join(f"import {m}\n" for m in imports)
        + tactics
        + body
        + "\nset_option maxHeartbeats 0\n\n"
        + "\n".join(commands)
        + "\n"
    )


def run(commands: list[str], portfolio: bool = False, raw: list | None = None) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        module_dir = Path(tmp) / "TruthCore"
        module_dir.mkdir()
        compile_steps = []
        for module in MODULES:
            shutil.copy(FIXTURES / f"{module}.lean", module_dir / f"{module}.lean")
            compile_steps.append(
                f'lean --root="$1" -o "$1/TruthCore/{module}.olean" "$1/TruthCore/{module}.lean"'
            )
        path = Path(tmp) / "Scratch.lean"
        path.write_text(scratch(commands, portfolio))
        script = " && ".join(compile_steps) + ' && LEAN_PATH="$1:$LEAN_PATH" lean "$2"'
        completed = subprocess.run(
            ["lake", "env", "sh", "-c", script, "sh", tmp, str(path)],
            cwd=ROOT, capture_output=True, text=True, check=False,
        )
    if completed.returncode != 0:
        raise AssertionError(completed.stderr or completed.stdout)
    if raw is not None:
        raw.append(completed.stdout)
    outcomes: dict = {}
    for line in completed.stdout.splitlines():
        if "DISCOVER-JSON " in line:
            value = json.loads(line.split("DISCOVER-JSON ", 1)[1])
            outcomes[value["label"]] = value
    return outcomes


def compiled(tmp: str) -> str:
    """Compiles the fixture modules into `tmp`; the shell steps."""
    module_dir = Path(tmp) / "TruthCore"
    module_dir.mkdir(exist_ok=True)
    steps = []
    for module in MODULES:
        shutil.copy(FIXTURES / f"{module}.lean", module_dir / f"{module}.lean")
        steps.append(f'lean --root="$1" -o "$1/TruthCore/{module}.olean" "$1/TruthCore/{module}.lean"')
    return " && ".join(steps)


def check(text: str) -> None:
    """Elaborates `text` (a theorem over the fixture modules) with Duper."""
    imports = ["Duper"] + [f"TruthCore.{m}" for m in MODULES]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Check.lean"
        path.write_text("".join(f"import {m}\n" for m in imports) + "\n" + text)
        script = compiled(tmp) + ' && LEAN_PATH="$1:$LEAN_PATH" lean "$2"'
        completed = subprocess.run(
            ["lake", "env", "sh", "-c", script, "sh", tmp, str(path)],
            cwd=ROOT, capture_output=True, text=True, check=False,
        )
    if completed.returncode != 0 or ": error" in completed.stdout:
        raise AssertionError(completed.stdout + completed.stderr)


def export(declarations: list[str]) -> list[dict]:
    """`scripts/StatementConstants.lean` over the fixture modules."""
    with tempfile.TemporaryDirectory() as tmp:
        listing = Path(tmp) / "declarations.txt"
        listing.write_text("\n".join(declarations) + "\n")
        script = (
            compiled(tmp)
            + f' && LEAN_PATH="$1:$LEAN_PATH" lean --run {ROOT / "scripts" / "StatementConstants.lean"}'
            + ' TruthCore.DiscoverFixtureTarget "$2"'
        )
        completed = subprocess.run(
            ["lake", "env", "sh", "-c", script, "sh", tmp, str(listing)],
            cwd=ROOT, capture_output=True, text=True, check=False,
        )
    if completed.returncode != 0:
        raise AssertionError(completed.stderr or completed.stdout)
    # The export is the last line; compiling the fixtures may print warnings.
    return json.loads(completed.stdout.strip().splitlines()[-1])


@unittest.skipIf(skip_reason() is not None, skip_reason() or "")
class DiscoverBindingTest(unittest.TestCase):
    def test_partial_application_tags_never_identify_whole_binders(self):
        commands = [
            f'#discover "{label}" 20000 "" {lean_string(json.dumps({"tags": tags(key)}))} '
            f"{TARGET} from {PREMISE}"
            for label, key in (("whole", "cause"), ("partial", "cause|_ _ 0"))
        ]
        outcomes = run(commands)

        def froms(label: str) -> list[str]:
            return sorted(b["from"] for b in outcomes[label]["binders"])

        # A whole-binder tag identifies the two relations: one shared binder, so
        # the premise proves the target.
        self.assertEqual(froms("whole"), [f"{TARGET}.B", f"{TARGET}.CausesIn", f"{TARGET}.a"])
        self.assertIsNotNone(outcomes["whole"]["closed"])
        # The same tag only at `_ _ 0` leaves both full relations separate
        # binders: nothing equates them at respect `1`, which the goal needs,
        # so it is not found.
        self.assertEqual(
            froms("partial"),
            [f"{PREMISE}.Causes", f"{TARGET}.B", f"{TARGET}.CausesIn", f"{TARGET}.a"],
        )
        self.assertIsNone(outcomes["partial"]["closed"])
        self.assertEqual(outcomes["partial"]["domain_identified_by_name"], [])

    def test_premise_free_check_ignores_premise_only_binders(self):
        target = "TruthCore.DiscoverFixtureTarget.Inhabited'"
        premise = "TruthCore.DiscoverFixturePremise.HasElement"
        config = lean_string(json.dumps({"tags": [[premise, "B", "carrier"], [target, "B", "carrier"]]}))
        outcome = run([f'#discover "nonempty" 20000 "" {config} {target} from {premise}'])["nonempty"]
        # `x : B` comes only from the premise: the target is no theorem of its
        # vocabulary, though the goal with the premise (which binds `x`) closes.
        self.assertIsNone(outcome["alone"])
        self.assertIsNotNone(outcome["closed"])

    def test_contradiction_uses_the_premises_own_binders(self):
        target = "TruthCore.DiscoverFixtureTarget.HoldsAt"
        premise = "TruthCore.DiscoverFixturePremise.EverywhereBoth"
        rows = [[d, b, b] for d in (target, premise) for b in ("B", "R")]
        config = lean_string(json.dumps({"tags": rows}))
        outcome = run([f'#discover "incompatible" 20000 "" {config} {target} from {premise}'])["incompatible"]
        # The premise is refuted only with the target's `x : B`; over an empty
        # `B` it holds, so it is no incompatibility (the derivation still closes).
        self.assertIsNotNone(outcome["closed"])
        self.assertIsNone(outcome["vacuous"])

    def test_bridges_never_borrow_an_unused_candidates_element(self):
        allp = "TruthCore.DiscoverFixturePremise.AllP"
        marker = "TruthCore.DiscoverFixturePremise.Marker"
        some_q = "TruthCore.DiscoverFixtureTarget.SomeQ"
        some_q_at = "TruthCore.DiscoverFixtureTarget.SomeQAt"
        rows = [[d, "B", "carrier"] for d in (allp, marker, some_q, some_q_at)]
        config = lean_string(json.dumps({"tags": rows, "bridges": True}))
        outcomes = run([
            f'#discover "borrowed" 20000 "" {config} {some_q} from {allp} {marker}',
            f'#discover "own" 20000 "" {config} {some_q_at} from {allp}',
        ])
        # `∀ y, P y → Q y` with `∀ y, P y` proves `∃ y, Q y` only given an
        # element; the one `Marker` introduces is not the report's (Marker is
        # unused), so over an empty `B` the reported bridge would fail.
        self.assertIsNone(outcomes["borrowed"]["closed"])
        self.assertEqual(outcomes["borrowed"]["bridges"], [])
        # Control: with the target's own `x : B` the same bridge is reported.
        own = outcomes["own"]["bridges"]
        self.assertTrue(own, outcomes["own"])
        self.assertEqual((own[0]["from"], own[0]["to"]), (f"{allp}.P", f"{some_q_at}.Q"))
        self.assertEqual(own[0]["used"], [0])
        self.assertEqual(own[0]["assumed_binders"], [])

    def test_models_rest_only_on_allowed_axioms(self):
        target = "TruthCore.DiscoverFixtureTarget.NeedsHard"
        premise = "TruthCore.DiscoverFixtureTarget.GivesHard"
        outcome = run([f'#discover "axiom" 20000 "" "{{}}" {target} from {premise}'])["axiom"]
        # The derivation closes without the axiom (the premise gives `Hard`), but
        # every one-point model needs `Hard`, which only `simp` with the
        # disallowed axiom `hard_holds` closes: no model is reported.
        self.assertIsNotNone(outcome["closed"])
        self.assertLessEqual(set(outcome["proof"]["axioms"]), {"propext", "Classical.choice", "Quot.sound"})
        self.assertIsNone(outcome["witness"])

    def test_name_identification_survives_dropping_its_origin(self):
        marker = "TruthCore.DiscoverFixturePremise.DomMarker"
        rule = "TruthCore.DiscoverFixturePremise.DomRule"
        goal = "TruthCore.DiscoverFixtureTarget.DomGoal"
        witness = "TruthCore.DiscoverFixtureTarget.DomWitness"
        rows = [[goal, "Q", "q"], [rule, "Q", "q"], [rule, "P", "p"], [witness, "P", "p"]]
        config = lean_string(json.dumps({"tags": rows}))
        outcome = run([f'#discover "alias" 20000 "" {config} {goal} from {marker} {rule} {witness}'])["alias"]
        # `DomMarker` introduces `C`; `DomRule` (same module) shares it by the
        # module convention, `DomWitness` (other module) by name only. Dropping
        # the unused `DomMarker` leaves the two retained premises sharing `C`
        # across modules by name alone: the flag must stay.
        self.assertIsNotNone(outcome["closed"])
        self.assertEqual(outcome["minimal"], [1, 2])
        self.assertEqual(outcome["domain_identified_by_name"], [f"{witness}.C = {rule}.C"])

    def test_bridge_domains_include_the_declarations_of_bridge_only_binders(self):
        target = "TruthCore.DiscoverFixtureTarget.BTarget"
        every = "TruthCore.DiscoverFixtureTarget.BAll"
        mark = "TruthCore.DiscoverFixturePremise.BMark"
        config = lean_string(json.dumps({"tags": [[every, "P", "p"], [mark, "P", "p"]], "bridges": True}))
        outcome = run([f'#discover "fixed" 20000 "" {config} {target} from {every} {mark}'])["fixed"]
        # The fixed bridge `∀ d, P x d → Q x d` uses `BMark`'s element `x`, which
        # neither the used premise nor the target mentions: it is an assumed
        # binder, and `BMark`'s carrier `B` joined the target's by name only, so
        # the bridge carries that identification although `BMark` is unused.
        fixed = [b for b in outcome["bridges"] if b["fixed"] == ["x"]]
        self.assertTrue(fixed, outcome)
        self.assertEqual(fixed[0]["assumed_binders"], ["x"])
        self.assertIn(f"{mark}.B = {target}.B", fixed[0]["domain_identified_by_name"])

    def test_literal_negation_cores_are_marked_and_genuine_ones_are_not(self):
        target = "TruthCore.DiscoverFixtureTarget.Unrelated"
        lit_p = "TruthCore.DiscoverFixturePremise.LitP"
        lit_not_p = "TruthCore.DiscoverFixturePremise.LitNotP"
        gen_some = "TruthCore.DiscoverFixturePremise.GenSome"
        outcomes = run([
            f'#discover "literal" 20000 "" "{{}}" {target} from {lit_p} {lit_not_p}',
            f'#discover "genuine" 20000 "" "{{}}" {target} from {lit_p} {gen_some}',
        ])
        # `LitNotP C S := ¬ LitP C S`: the core is P and its literal negation
        # (#1819); `truth discover` filters it as `literal_negation`.
        literal = outcomes["literal"]
        self.assertIsNotNone(literal["vacuous"])
        self.assertEqual(sorted(literal["vacuous_core"]), [0, 1])
        self.assertEqual(literal["literal_negation"], [0, 1])
        # Negative control: `∃ y, ¬ S y` contradicts `∀ y, S y` but is not its
        # definitional negation, so the incompatibility stays reported.
        genuine = outcomes["genuine"]
        self.assertIsNotNone(genuine["vacuous"])
        self.assertEqual(sorted(genuine["vacuous_core"]), [0, 1])
        self.assertIsNone(genuine["literal_negation"])

    def test_conjunctive_antecedents_get_one_conjunctive_bridge(self):
        conj = "TruthCore.DiscoverFixtureTarget.ConjGoal"
        single = "TruthCore.DiscoverFixtureTarget.SingleGoal"
        rule = "TruthCore.DiscoverFixturePremise.ConjRule"
        rows = [[d, b, b] for d in (conj, single, rule) for b in ("B", "Q")]
        config = lean_string(json.dumps({"tags": rows, "bridges": True}))
        outcomes = run([
            f'#discover "conj" 20000 "" {config} {conj} from {rule}',
            f'#discover "single" 20000 "" {config} {single} from {rule}',
        ])
        bridges = outcomes["conj"]["bridges"]
        # No bridge makes one conjunct (`A1` or `A2`) sufficient for `R`.
        singles = [b for b in bridges if b["from"] in (f"{conj}.A1", f"{conj}.A2") and b["to"] == f"{rule}.R"]
        self.assertEqual(singles, [], bridges)
        # The conjunctive version is reported once instead.
        conjunctive = [b for b in bridges if b.get("conjunctive")]
        self.assertEqual(len(conjunctive), 1, bridges)
        self.assertEqual(conjunctive[0]["from"], f"{conj}.A1 ∧ {conj}.A2")
        self.assertEqual(conjunctive[0]["to"], f"{rule}.R")
        self.assertEqual(conjunctive[0]["replaces_single_conjuncts"], [f"{conj}.A1", f"{conj}.A2"])
        # Control: a single antecedent keeps its ordinary bridge `A1 → R`.
        plain = outcomes["single"]["bridges"]
        self.assertTrue(any(b["from"] == f"{single}.A1" and b["to"] == f"{rule}.R" for b in plain), plain)
        self.assertFalse(any(b.get("conjunctive") for b in plain), plain)

    def test_projection_binding_is_an_explicit_reported_choice(self):
        target = "TruthCore.DiscoverFixtureTarget.ProjTarget"
        premise = "TruthCore.DiscoverFixtureTarget.ProjPremise"
        wrong = "TruthCore.DiscoverFixtureTarget.ProjWrong"
        outcomes = run([
            f'#discover "projection" 20000 "" "{{}}" {target} from {premise}',
            f'#discover "useless" 20000 "" "{{}}" {target} from {wrong}',
        ])
        # Over separate `x : B` and `b : Box B` the goal is false; binding `x`
        # to `b.val` closes it, and the choice is reported, not silent.
        found = outcomes["projection"]
        self.assertIsNotNone(found["closed"])
        self.assertEqual(found["projection"]["binder"], f"{target}.x")
        self.assertEqual(found["projection"]["bound_to"], f"{premise}.b.val")
        bound = [b for b in found["binders"] if b.get("bound_to")]
        self.assertEqual([(b["from"], b["bound_to"]) for b in bound], [(f"{target}.x", f"{premise}.b.val")])
        self.assertIn("val", found["signature"])
        self.assertNotIn("(x :", found["signature"])
        # A choice that does not close the goal is listed as tried; the goal
        # stays unresolved.
        useless = outcomes["useless"]
        self.assertIsNone(useless["closed"])
        self.assertEqual([c["bound_to"] for c in useless["projections_tried"]], [f"{wrong}.b.val"])

    def test_predicate_binders_are_never_bound_to_a_field(self):
        target = "TruthCore.DiscoverFixtureTarget.PredTarget"
        premise = "TruthCore.DiscoverFixtureTarget.PredPremise"
        outcome = run([f'#discover "pred" 20000 "" "{{}}" {target} from {premise}'])["pred"]
        # Only the element `x` may be bound (to `b.val`); `R := b.Q` would
        # close the goal by equating two relations through their type alone.
        self.assertIsNone(outcome["closed"])
        self.assertEqual([c["bound_to"] for c in outcome["projections_tried"]], [f"{premise}.b.val"])

    def test_aliased_predicate_binders_are_never_bound_to_a_field(self):
        target = "TruthCore.DiscoverFixtureTarget.AliasTarget"
        premise = "TruthCore.DiscoverFixtureTarget.AliasPremise"
        outcome = run([f'#discover "alias" 20000 "" "{{}}" {target} from {premise}'])["alias"]
        # `R : Pred B` unfolds to `B → Prop`: a predicate, so only `x := b.val`.
        self.assertIsNone(outcome["closed"])
        self.assertEqual([c["bound_to"] for c in outcome["projections_tried"]], [f"{premise}.b.val"])

    def test_a_projection_with_alternatives_is_ambiguous(self):
        target = "TruthCore.DiscoverFixtureTarget.ProjTarget"
        premise = "TruthCore.DiscoverFixtureTarget.TwoPremise"
        outcome = run([f'#discover "two" 20000 "" "{{}}" {target} from {premise}'])["two"]
        # `x := t.fst` and `x := t.snd` both have the type of `x`: the first
        # closes the goal, and the choice is reported ambiguous.
        self.assertIsNotNone(outcome["closed"])
        self.assertTrue(outcome["projection"]["ambiguous"])
        self.assertEqual(outcome["projection"]["alternatives"], [f"{premise}.t.fst", f"{premise}.t.snd"])
        # Control: the single-field box is not ambiguous.
        unique = run([f'#discover "one" 20000 "" "{{}}" {target} from TruthCore.DiscoverFixtureTarget.ProjPremise'])["one"]
        self.assertFalse(unique["projection"]["ambiguous"])

    def test_a_projection_whose_structure_premise_is_dropped_is_unused(self):
        target = "TruthCore.DiscoverFixtureTarget.ProjTarget"
        owner = "TruthCore.DiscoverFixtureTarget.OwnsBox"
        every = "TruthCore.DiscoverFixtureTarget.EveryBox"
        outcome = run([f'#discover "unused" 20000 "" "{{}}" {target} from {owner} {every}'])["unused"]
        # `x := b.val` closes the goal by `EveryBox` alone; minimization drops
        # `OwnsBox`, the premise that introduced `b`.
        self.assertIsNotNone(outcome["closed"])
        self.assertEqual(outcome["projection"]["bound_to"], f"{owner}.b.val")
        self.assertEqual(outcome["minimal"], [1])
        self.assertTrue(outcome["projection_unused"])

    def test_single_conjunct_bridges_remain_when_no_conjunctive_one_passes(self):
        skew = "TruthCore.DiscoverFixtureTarget.ConjSkew"
        rule = "TruthCore.DiscoverFixturePremise.ConjRule"
        rows = [[d, b, b] for d in (skew, rule) for b in ("B", "Q")]
        config = lean_string(json.dumps({"tags": rows, "bridges": True}))
        bridges = run([f'#discover "skew" 20000 "" {config} {skew} from {rule}'])["skew"]["bridges"]
        # The conjunctive builder applies `R` to `g`, but `Q h` is asked: no
        # conjunctive bridge passes, so the single one `A2 → R` is kept, demoted.
        self.assertFalse(any(b.get("conjunctive") for b in bridges), bridges)
        kept = [b for b in bridges if b["from"] == f"{skew}.A2" and b["to"] == f"{rule}.R"]
        self.assertTrue(kept, bridges)
        self.assertTrue(kept[0]["single_conjunct"])

    def test_computed_formulas_are_evaluated_before_duper(self):
        ns = "TruthCore.DiscoverFixtureTarget"
        outcomes = run([
            f'#discover "five" 100000 "" "{{}}" {ns}.FiveValid from {ns}.EuclFrame',
            f'#discover "refl" 20000 "" "{{}}" {ns}.FiveValid from {ns}.ReflFrame',
            f'#discover "copy" 20000 "" "{{}}" {ns}.FiveValidCopy from {ns}.FiveValid',
        ])
        # `conv 1 0 1 1` is evaluated by its equations (#1845): the
        # Euclidean frame validates the 5 schema.
        five = outcomes["five"]
        self.assertIsNotNone(five["closed"], five)
        # The plain prover runs first; the equations are its fallback.
        self.assertEqual(five["proof"]["prover"], "duper+equations")
        # A goal the plain prover closes, treating the computed term as an
        # opaque symbol, keeps the plain proof and lists no equations.
        copy = outcomes["copy"]
        self.assertIsNotNone(copy["closed"], copy)
        self.assertEqual(copy["proof"]["prover"], "duper")
        self.assertEqual(copy["equations"], [])
        for name in ("conv", "iterB", "iterD"):
            self.assertIn(f"{ns}.{name}", five["equations"])
        # Propositions are delta-expanded as before (`Sat` included).
        self.assertIn(f"{ns}.Sat", five["unfold"])
        self.assertIn(f"{ns}.Val", five["unfold"])
        self.assertNotIn(f"{ns}.Sat", five["equations"])
        # The statement keeps the computed term; only the proof evaluates it.
        self.assertIn(f"{ns}.FiveValid", five["signature"])
        # Negative control: reflexivity does not give the 5 schema.
        self.assertIsNone(outcomes["refl"]["closed"])
        # The certification text (`proof_text` in truth/src/discover.rs)
        # re-elaborates from the original statement.
        proof = (
            f"by\n  delta {' '.join(five['unfold'])} at *\n"
            f"  try simp only [{', '.join(five['equations'])}] at *\n  all_goals duper [*]"
        )
        text = (
            f"set_option maxHeartbeats 100000 in\ntheorem discovered1 {five['signature']} :=\n"
            f"  {proof.replace(chr(10), chr(10) + '  ')}\n"
        )
        check(text)
        # Control, at the same heartbeat budget: the plain script
        # (delta-expansion only), which the search tries first, leaves the
        # computed formula unevaluated, and Duper does not close it.
        plain = f"by\n    delta {' '.join(five['unfold'])} at *\n    duper [*]"
        with self.assertRaises(AssertionError):
            check(f"set_option maxHeartbeats 100000 in\ntheorem plain {five['signature']} :=\n  {plain}\n")

    def test_projection_alternatives_only_a_dropped_premise_introduced_are_not_ambiguous(self):
        target = "TruthCore.DiscoverFixtureTarget.ProjTarget"
        premise = "TruthCore.DiscoverFixtureTarget.ProjPremise"
        owner = "TruthCore.DiscoverFixtureTarget.OwnsBox"
        outcome = run([f'#discover "dropped" 20000 "" "{{}}" {target} from {premise} {owner}'])["dropped"]
        # `x := b.val` closes the goal from `ProjPremise`; `OwnsBox`'s tagged box
        # also has a field of `x`'s type, but minimization drops it: the
        # theorem has one structure, so the choice is not ambiguous (#1845).
        self.assertIsNotNone(outcome["closed"])
        self.assertEqual(outcome["minimal"], [0])
        self.assertFalse(outcome["projection"]["ambiguous"])
        self.assertEqual(outcome["projection"]["alternatives"], [f"{premise}.b.val"])
        self.assertEqual(outcome["projection"]["dropped_alternatives"], [f"{owner}.b.val"])

    def test_vocabulary_export_marks_projection_only_binders(self):
        ns = "TruthCore.DiscoverFixtureTarget"
        rows = export([f"{ns}.FrameOnly", f"{ns}.FrameAndOther", f"{ns}.Whole"])
        uses = {r["declaration"]: r["binder_uses"] for r in rows}
        # `m` occurs only as `m.frame : Fr W`: a statement about the frame.
        self.assertEqual(uses[f"{ns}.FrameOnly"], [[], [f"{ns}.Fr"]])
        # Through another field too, or whole: not projection-only.
        self.assertEqual(uses[f"{ns}.FrameAndOther"], [[], []])
        self.assertEqual(uses[f"{ns}.Whole"], [[], []])


    def test_the_prove_sweep_portfolio_closes_what_duper_has_no_premise_for(self):
        ns = "TruthCore.DiscoverFixtureTarget"
        _, portfolio, _ = sweep_source()
        labels = [label for label, _ in portfolio]
        for label in ("tauto", "unfold+aesop", "unfold+grind"):
            self.assertIn(label, labels)
        with_pf = lean_string(json.dumps({"portfolio": portfolio, "portfolio_heartbeats": 20000}))
        without = lean_string(json.dumps({}))
        outcomes = run([
            f'#discover "pf" 2000 "" {with_pf} {ns}.PlusOne from {ns}.Keeps',
            f'#discover "duper" 2000 "" {without} {ns}.PlusOne from {ns}.Keeps',
        ], portfolio=True)
        # Duper alone has no premise for `n < n + 1` (the control).
        self.assertIsNone(outcomes["duper"]["closed"])
        found = outcomes["pf"]
        self.assertIsNone(found["alone"])
        self.assertTrue(found["closed"]["prover"].startswith("portfolio:"), found["closed"])
        # The same minimization as Duper's: the premise is needed.
        self.assertEqual(found["minimal"], [0])
        self.assertEqual(found["deletions"], [{"premise": 0, "outcome": "kept"}])
        self.assertTrue(found["proof"]["prover"].startswith("portfolio:"))
        self.assertTrue(set(found["proof"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"})
        self.assertNotIn("outside_bundle_rejected", found)
        # The certification text states the portfolio tactic with its
        # unfolding step as an explicit `delta` (`explicit_portfolio_tactic`),
        # no scratch tactic defined, and Lean accepts it.
        label = found["proof"]["prover"].removeprefix("portfolio:")
        tactic = dict((l, t) for l, t in portfolio)[label]
        sweep = found["sweep_unfold"]
        steps = [s.strip() for s in tactic.split(";")]
        steps = [(f"delta {' '.join(sweep)} at *" if s == "prove_sweep_unfold" else s)
                 for s in steps if s != "prove_sweep_unfold" or sweep]
        _, _, extra = sweep_source()
        delta = " ".join(found["unfold"])
        text = (
            "".join(f"import {m}\n" for m in extra)
            + f"\ntheorem discovered1 {found['signature']} := by\n  delta {delta} at *\n  {'; '.join(steps)}\n"
        )
        self.assertNotIn("prove_sweep_unfold", text)
        check(text)

    def test_a_portfolio_proof_through_a_library_theorem_is_rejected(self):
        ns = "TruthCore.DiscoverFixtureTarget"
        _, portfolio, _ = sweep_source()
        config = lean_string(json.dumps({"portfolio": portfolio, "portfolio_heartbeats": 20000}))
        stdout: list = []
        outcomes = run([
            f'#discover "outside" 2000 "" {config} {ns}.DoubleTarget from {ns}.DoubleKeeps',
            f"#discover_external {ns}.usesDoubleEq",
            f"#discover_external {ns}.usesEquations",
        ], portfolio=True, raw=stdout)
        outcome = outcomes["outside"]
        # `simp_all`, `aesop` and `grind` close it only through the `@[simp]`/
        # `@[grind]` theorem `double_eq`: no proof from the bundle, not even a
        # vocabulary theorem.
        self.assertIsNone(outcome["alone"])
        self.assertIsNone(outcome["closed"])
        rejected = outcome["outside_bundle_rejected"]
        self.assertTrue(rejected)
        for entry in rejected:
            self.assertTrue(entry["prover"].startswith("portfolio:"))
            self.assertEqual(entry["outside_bundle"], [f"{ns}.double_eq"])
        # The certification check: a library theorem is reported, the
        # generated equation lemmas of `double` are not.
        reports = [
            json.loads(line.split("discover-external: ", 1)[1])
            for line in stdout[0].splitlines() if "discover-external: " in line
        ]
        self.assertEqual(reports, [[f"{ns}.double_eq"], []])

    def test_generated_lemma_names_are_exempt_only_for_their_kind(self):
        ns = "TruthCore.DiscoverFixtureTarget"
        stdout: list = []
        run([f"#discover_external {ns}.{t}" for t in
             ("usesInjName", "usesExtName", "usesAlias", "usesCtorInj")], raw=stdout)
        reports = [
            json.loads(line.split("discover-external: ", 1)[1])
            for line in stdout[0].splitlines() if "discover-external: " in line
        ]
        # `double.inj` on a definition and `double.ext` are hand-written;
        # `doubleAlias` is a Prop-typed definition: all three are premises.
        self.assertEqual(reports[0], [f"{ns}.double.inj"])
        self.assertEqual(reports[1], [f"{ns}.double.ext"])
        self.assertIn(f"{ns}.doubleAlias", reports[2])
        # A constructor's generated `injEq` is vocabulary.
        self.assertEqual(reports[3], [])

    def test_an_element_binder_is_never_bound_to_a_premise_term(self):
        ns = "TruthCore.DiscoverFixtureTarget"
        _, portfolio, _ = sweep_source()
        config = lean_string(json.dumps({"portfolio": portfolio, "portfolio_heartbeats": 20000}))
        outcome = run([f'#discover "elem" 2000 "" {config} {ns}.TgtAt from {ns}.PremAtPick'],
                      portfolio=True)["elem"]
        # Binding `w := pick W f v` would relabel the premise's instance as the
        # target: the goal stays unresolved, and no term choice is tried.
        self.assertIsNone(outcome["closed"])
        self.assertEqual(outcome["projections_tried"], [])

    def test_a_projection_and_a_term_for_one_binder_are_ambiguous(self):
        ns = "TruthCore.DiscoverFixtureTarget"
        outcome = run([f'#discover "both" 20000 "" "{{}}" {ns}.AllOther from {ns}.BothOffered'])["both"]
        self.assertIsNotNone(outcome["closed"])
        projection = outcome["projection"]
        # The projection is tried first and closes the goal; the kept premise
        # also builds the term, so both remain alternatives: identification
        # by type alone, which `truth discover` rejects.
        self.assertEqual(projection["bound_to"], f"{ns}.BothOffered.q.prof")
        self.assertTrue(projection["ambiguous"])
        self.assertEqual(sorted(projection["alternatives"]),
                         sorted([f"{ns}.BothOffered.q.prof", f"{ns}.mkProf W F o"]))
        self.assertFalse(outcome["projection_unused"])


    def test_a_target_binder_is_bound_to_a_term_a_premise_builds(self):
        ns = "TruthCore.DiscoverFixtureTarget"
        outcome = run([f'#discover "term" 20000 "" "{{}}" {ns}.AllOther from {ns}.AllOtherBuilt'])["term"]
        # `m` and the adapter's profile are unrelated binders; bound to the
        # term the premise builds, the goal closes as a reported
        # specialization, not silently.
        self.assertIsNotNone(outcome["closed"])
        projection = outcome["projection"]
        self.assertEqual(projection["term"], f"{ns}.mkProf W F o")
        self.assertEqual(projection["bound_to"], f"{ns}.mkProf W F o")
        self.assertFalse(projection["ambiguous"])
        self.assertFalse(outcome["projection_unused"])
        bound = [b for b in outcome["binders"] if "bound_to" in b]
        self.assertEqual([b["from"] for b in bound], [f"{ns}.AllOther.m"])

    def test_a_renamed_binder_still_joins_its_own_modules_binder(self):
        target = "TruthCore.DiscoverFixtureTarget.AtWorld"
        here = "TruthCore.DiscoverFixturePremise.HoldsHere"
        also = "TruthCore.DiscoverFixturePremise.AlsoHere"
        rows = [[d, "W", "carrier"] for d in (target, here, also)]
        config = lean_string(json.dumps({"tags": rows}))
        outcome = run([f'#discover "renamed" 20000 "" {config} {target} from {here} {also}'])["renamed"]
        # The target's `w` is another module's: the first premise's `w` is a
        # new binder, renamed `w_2` on entry. The second premise, of the same
        # module, joins that `w_2` by its declared name `w` (before #1926 it
        # got a third world `w_3`).
        worlds = sorted(b["name"] for b in outcome["binders"] if b["name"].startswith("w"))
        self.assertEqual(worlds, ["w", "w_2"])

    def test_the_statement_vocabulary_is_its_meaning_not_value_bodies(self):
        ns = "TruthCore.DiscoverFixtureTarget"
        _, portfolio, _ = sweep_source()
        config = lean_string(json.dumps({"portfolio": portfolio, "portfolio_heartbeats": 20000}))
        stdout: list = []
        outcomes = run([f"#discover_external {ns}.{t}" for t in
                        ("usesTaggedAndLemma", "usesIntro", "usesProjection", "usesCases")]
                       + [f'#discover "ind" 2000 "" {config} {ns}.TgtI from {ns}.PremI'],
                       portfolio=True, raw=stdout)
        reports = [
            json.loads(line.split("discover-external: ", 1)[1])
            for line in stdout[0].splitlines() if "discover-external: " in line
        ]
        # `double_eq` occurs in the body of the value definition `tagged`,
        # which the statement mentions: that does not make it vocabulary.
        self.assertEqual(reports[0], [f"{ns}.double_eq"])
        # The constructor, projection and recursor of an inductive type the
        # statement uses are its own rules.
        self.assertEqual(reports[1:], [[], [], []])
        # So a proof by the constructor stays a proof.
        found = outcomes["ind"]
        self.assertIsNotNone(found["alone"] or found["closed"])
        self.assertNotIn("outside_bundle_rejected", found)

if __name__ == "__main__":
    unittest.main()
