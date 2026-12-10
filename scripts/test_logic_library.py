"""Tests for the TruthLogic purity, tier and axiom gates (scripts/logic_library.py)."""

import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import logic_library as ll  # noqa: E402
from lean_test_support import requires_built  # noqa: E402

LAKEFILE = """name = "fixture"

[[lean_lib]]
name = "TruthCore"

[[lean_lib]]
name = "TruthLogic"
roots = []
globs = [{globs}]
"""

CORE = "TruthCore.Modal.FrameBoxCore"
KRIPKE = "TruthCore.Modal.Kripke"
CUBE = "TruthCore.Modal.Cube"
BRIDGE = "TruthCore.Modal.GraphBridge"


class Fixture:
    """A scratch repository with a lakefile and module files."""

    def __init__(self, root: Path):
        self.root = root

    def lakefile(self, *globs: str, text: str | None = None) -> None:
        body = text if text is not None else LAKEFILE.format(globs=", ".join(f'"{g}"' for g in globs))
        (self.root / "lakefile.toml").write_text(body)

    def module(self, name: str, *imports: str, extra: str = "") -> None:
        path = ll.module_file(self.root, name)
        path.parent.mkdir(parents=True, exist_ok=True)
        lines = ["module", ""] + [f"public import {m}" for m in imports]
        path.write_text("\n".join(lines) + "\n\n" + extra + "theorem t : True := trivial\n")

    def problems(self, tier=(CORE, KRIPKE, CUBE)) -> list[str]:
        library = ll.load(self.root)
        return ll.problems(self.root, ll.Library(library.members, tuple(tier)))


class GateTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.fx = Fixture(Path(self.tmp.name))
        self.fx.lakefile(CORE, KRIPKE, CUBE, BRIDGE)
        self.fx.module(CORE)
        self.fx.module(KRIPKE, CORE)
        self.fx.module(CUBE, KRIPKE, "Init.Core")
        self.fx.module(BRIDGE, KRIPKE, "Mathlib.Logic.Relation", "Batteries.Data.List")

    def test_clean_library_passes(self):
        self.assertEqual(self.fx.problems(), [])

    def test_member_importing_case_vocabulary_fails(self):
        self.fx.module(BRIDGE, KRIPKE, "TruthCore.Logic.ExcludedMiddle")
        [error] = self.fx.problems()
        self.assertIn("imports TruthCore.Logic.ExcludedMiddle", error)

    def test_member_importing_a_solution_fails(self):
        self.fx.module(BRIDGE, "TruthCore.Results.Modal.GraphBridge.Solution")
        self.assertIn("TruthCore.Results.Modal.GraphBridge.Solution", self.fx.problems()[0])

    def test_tier_member_importing_mathlib_fails(self):
        self.fx.module(CUBE, KRIPKE, "Mathlib.Order.Basic")
        [error] = self.fx.problems()
        self.assertIn("Mathlib-free tier", error)
        self.assertIn("Mathlib.Order.Basic", error)

    def test_tier_member_importing_batteries_fails(self):
        self.fx.module(KRIPKE, CORE, "Batteries.Data.List")
        self.assertIn("Mathlib-free tier", self.fx.problems()[0])

    def test_tier_member_importing_a_mathlib_member_fails(self):
        # The closure, not only the direct imports: GraphBridge imports Mathlib.
        self.fx.module(CUBE, KRIPKE, BRIDGE)
        [error] = self.fx.problems()
        self.assertIn(f"{CUBE} imports {BRIDGE}", error)

    def test_import_inside_a_docstring_is_not_read(self):
        self.fx.module(CORE, extra="/-! Use it like this:\nimport Mathlib.Foo\n-/\n")
        self.assertEqual(self.fx.problems(), [])

    def test_header_forms(self):
        text = (
            "/- licence -/\n-- note\nmodule\n\npublic import A.B -- why\n"
            "meta import C\nimport all D\nimport E F\n/-! doc -/\nimport G\n"
        )
        self.assertEqual(ll.header_imports(text), ["A.B", "C", "D", "E", "F"])

    def test_missing_member_fails(self):
        self.fx.lakefile(CORE, KRIPKE, CUBE, BRIDGE, "TruthCore.Modal.Absent")
        self.assertIn("no file", self.fx.problems()[0])

    def test_results_member_fails(self):
        self.fx.lakefile(CORE, KRIPKE, CUBE, "TruthCore.Results.Modal.X.Solution")
        self.assertIn("never TruthLogic members", self.fx.problems()[0])

    def test_tier_must_be_members(self):
        self.fx.lakefile(CORE, KRIPKE, BRIDGE)
        self.assertIn("not a TruthLogic member", self.fx.problems()[0])

    def test_declared_before_truthcore_fails(self):
        self.fx.lakefile(text='[[lean_lib]]\nname = "TruthLogic"\nroots = []\nglobs = ["A"]\n'
                              '[[lean_lib]]\nname = "TruthCore"\n')
        with self.assertRaisesRegex(ll.LibraryError, "after 'TruthCore'"):
            ll.load(self.fx.root)

    def test_default_roots_fail(self):
        self.fx.lakefile(text='[[lean_lib]]\nname = "TruthCore"\n[[lean_lib]]\nname = "TruthLogic"\n'
                              'globs = ["A"]\n')
        with self.assertRaisesRegex(ll.LibraryError, "roots = \\[\\]"):
            ll.load(self.fx.root)

    def test_glob_expansion(self):
        self.fx.module("TruthCore.Modal.Sub.A")
        self.fx.module("TruthCore.Modal.Sub.B.C")
        self.assertEqual(ll.expand_glob(self.fx.root, "TruthCore.Modal.Sub.*"),
                         ["TruthCore.Modal.Sub.A", "TruthCore.Modal.Sub.B.C"])
        self.assertEqual(ll.expand_glob(self.fx.root, "TruthCore.Modal.Sub.+")[0], "TruthCore.Modal.Sub")

    def test_member_importing_a_test_module_fails(self):
        self.fx.lakefile(CORE, KRIPKE, CUBE, BRIDGE, "TruthCore.Modal.Examples")
        self.fx.module("TruthCore.Modal.Examples", CUBE)
        self.fx.module(BRIDGE, KRIPKE, "TruthCore.Modal.Examples")
        library = ll.load(self.fx.root)
        [error] = ll.problems(self.fx.root, library)
        self.assertIn("imports the test module", error)

    def test_axiom_free_members_follow_the_mathlib_closure(self):
        # A Mathlib-free member outside the named tier is still audited as axiom-free;
        # GraphBridge (Mathlib) and the test module may use the classical three.
        self.fx.lakefile(CORE, KRIPKE, CUBE, BRIDGE, "TruthCore.Modal.Plain", "TruthCore.Modal.Examples")
        self.fx.module("TruthCore.Modal.Plain", KRIPKE)
        self.fx.module("TruthCore.Modal.Examples", CUBE)
        library = ll.load(self.fx.root)
        self.assertEqual(ll.axiom_free_members(self.fx.root, library),
                         (CORE, KRIPKE, CUBE, "TruthCore.Modal.Plain"))
        self.fx.module("TruthCore.Modal.Plain", BRIDGE)
        self.assertEqual(ll.axiom_free_members(self.fx.root, library), (CORE, KRIPKE, CUBE))

    def test_cli_exit_code(self):
        self.fx.module(CUBE, "Mathlib")
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(ll.main(["check", "--root", str(self.fx.root)]), 1)


class RepositoryTest(unittest.TestCase):
    def test_repository_library_is_pure(self):
        library = ll.load()
        self.assertEqual(ll.problems(ll.ROOT, library), [])
        self.assertTrue(set(ll.MATHLIB_FREE_TIER) <= set(library.members))
        self.assertEqual(ll.axiom_free_members(ll.ROOT, library), ll.MATHLIB_FREE_TIER)


@requires_built(*ll.MATHLIB_FREE_TIER, BRIDGE, "TruthCore.Modal.Convergence", "TruthCore.Modal.Examples")
class AxiomAuditTest(unittest.TestCase):
    def audit(self, library: ll.Library) -> tuple[int, str]:
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            code = ll.run_axioms(ll.ROOT, library)
        return code, out.getvalue()

    def test_repository_library_passes(self):
        code, output = self.audit(ll.load())
        self.assertEqual(code, 0, output)
        self.assertIn(f"{KRIPKE}: ", output)

    def test_classical_module_in_the_axiom_free_tier_fails(self):
        # A Mathlib module GraphBridge imports, so it is built; its proofs use the classical three.
        module = "Mathlib.Logic.Relation"
        code, output = self.audit(ll.Library((module,), (module,)))
        self.assertNotEqual(code, 0)
        self.assertIn("axiom tier violations", output)

    def test_classical_module_in_the_classical_tier_passes(self):
        module = "Mathlib.Logic.Relation"
        code, output = self.audit(ll.Library((module,), ()))
        self.assertEqual(code, 0, output)


if __name__ == "__main__":
    unittest.main()
