"""Binder-annotation regressions (#1948, #2159); requires Lean and the pinned lean4export.

Run after cargo build:
  python3 verifier/tests/test_binder_info.py verifier/target/debug/truth-core-comparator
Optional LEAN4EXPORT overrides ~/.cache/truth-core-verifier/.../lean4export.

Unlike test_lambda_binders.py, nothing is replayed: Comparator runs the real
lean4export with its own target list and order, so the exporter's interning of
`Expr.eqv`-equal expressions happens exactly as in production. Only the sandbox
(landrun) and `lake build` are replaced; the modules are compiled here.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

BINARY = Path(sys.argv.pop(1)).resolve()
EXPORTER = Path(os.environ.get("LEAN4EXPORT", str(Path.home() / ".cache/truth-core-verifier/lean4export/.lake/build/bin/lean4export")))
FIXTURES = Path(__file__).parent / "fixtures"


def run(*args, **kwargs):
    return subprocess.run(args, text=True, capture_output=True, check=True, timeout=180, **kwargs)


class BinderInfo(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temporary = tempfile.TemporaryDirectory(prefix="comparator-binder-info-")
        cls.root = Path(cls.temporary.name)
        repository = Path(__file__).resolve().parents[2]
        prefix = run("lean", "--print-prefix", cwd=repository).stdout.strip()
        cls.env = {**os.environ, "LEAN_PATH": str(cls.root), "PATH": str(Path(prefix) / "bin") + os.pathsep + os.environ["PATH"]}
        challenge = (FIXTURES / "BinderInfoChallenge.lean").read_text()
        solution = (FIXTURES / "BinderInfoSolution.lean").read_text()
        modules = {
            "Challenge": challenge,
            "Solution": solution,
            # Logical changes the normalization must still reject.
            "ChangedBody": solution.replace("∀ a b, q a b → r a b", "∀ a b, q a b → r b a").replace("fun _ _ h => h", "fun _ _ h => h.symm").replace(
                "theorem subBinderAnnotationIrrelevant : @explicitSub = @implicitSub := rfl\n", ""),
            "ChangedStatement": solution.replace("theorem restated {n : Nat} : n + 0 = n := helper n", "theorem restated {n : Nat} : 0 + n = n := Nat.zero_add n"),
        }
        for module, text in modules.items():
            (cls.root / f"{module}.lean").write_text(text)
            run("lean", "-o", f"{module}.olean", f"{module}.lean", cwd=cls.root, env=cls.env)
        # Run the real exporter through a transport that only drops the sandbox
        # arguments and skips `lake build` (the modules are compiled above).
        transport = cls.root / "transport"
        transport.write_text('''#!/bin/sh
while [ "$1" != "--" ]; do shift; done
shift
case "$1" in
  lake) exit 0 ;;
  *) exec "$@" ;;
esac
''')
        transport.chmod(0o755)
        cls.env.update(COMPARATOR_LANDRUN=str(transport), COMPARATOR_LEAN4EXPORT=str(EXPORTER))

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def compare(self, theorems, solution="Solution", expected=None):
        config = self.root / "config.json"
        config.write_text(json.dumps(dict(challenge_module="Challenge", solution_module=solution, theorem_names=theorems, permitted_axioms=[])))
        result = subprocess.run([str(BINARY), str(config)], cwd=self.root, env=self.env, text=True, capture_output=True, timeout=180)
        if expected is None:
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Your solution is okay!", result.stdout)
        else:
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn(expected, result.stderr)

    def export(self, module, *targets):
        """Declarations of an export by name, with its expression table."""
        lines = run(str(EXPORTER), module, "--", "Nat", "String", "String.mk", "Char", *targets, cwd=self.root, env=self.env).stdout.splitlines()
        items = [json.loads(line) for line in lines]
        names, declarations = {0: ""}, {}
        for item in items:
            if "in" in item:
                data = item.get("str", item.get("num"))
                segment = str(data.get("str", data.get("i")))
                names[item["in"]] = segment if not names[data["pre"]] else names[data["pre"]] + "." + segment
            for kind in ["def", "thm"]:
                if kind in item:
                    declarations[names[item[kind]["name"]]] = item[kind]
        return declarations, {item["ie"]: item for item in items if "ie" in item}

    def test_exporter_merges_binder_variants(self):
        # The upstream cause, pinned so the regressions below keep exercising it:
        # lean4export's `visitedExprs : HashMap Expr Nat` uses Expr's BEq (Expr.eqv)
        # and hash, which ignore binder annotations. If this fails, the pinned
        # exporter changed; re-check what the tests below cover.
        declarations, expressions = self.export("Solution", "first", "second")
        self.assertEqual(declarations["explicitSub"]["value"], declarations["implicitSub"]["value"])
        declarations, expressions = self.export("Solution", "restated")
        restated = expressions[declarations["restated"]["type"]]
        self.assertEqual(declarations["restated"]["type"], declarations["helper"]["type"])
        self.assertEqual(restated["forallE"]["binderInfo"], "default")  # source: {n : Nat}
        declarations, expressions = self.export("Challenge", "restated")
        self.assertEqual(expressions[declarations["restated"]["type"]]["forallE"]["binderInfo"], "implicit")

    def test_restated_statement_equal_up_to_binder_annotation(self):
        # #2159: was "challenge and solution theorem statements do not match: restated".
        self.compare(["restated"])

    def test_dependency_value_equal_up_to_binder_annotation(self):
        # #1948: was "constant does not match between challenge and solution: explicitSub (value)".
        self.compare(["first", "second"])

    def test_logical_changes_are_still_rejected(self):
        self.compare(["first", "second"], "ChangedBody", "constant does not match between challenge and solution: explicitSub (value)")
        self.compare(["restated"], "ChangedStatement", "challenge and solution theorem statements do not match: restated")


if __name__ == "__main__":
    unittest.main()
