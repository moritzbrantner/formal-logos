import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import affected_results as ar  # noqa: E402

SCRIPT = Path(__file__).resolve().parent / "affected_results.py"


class Fixture:
    """A tiny repository: Base <- Mid <- A.Solution, B.Solution imports Mathlib, C stands alone."""

    def __init__(self, root: Path):
        self.root = root
        self.module("TruthCore.Base", [])
        self.module("TruthCore.Mid", ["TruthCore.Base"])
        self.module("TruthCore.Unused", [])
        for name, solution_imports in (
            ("A", ["TruthCore.Mid"]),
            ("B", ["Mathlib.Analysis.SpecificLimits.Basic"]),
            ("C", []),
        ):
            self.module(f"TruthCore.Results.{name}.Challenge", ["TruthCore.Base"] if name == "A" else [])
            self.module(f"TruthCore.Results.{name}.Solution", solution_imports)
            self.result(f"RESULT-{name}", f"TruthCore.Results.{name}")

    def module(self, name: str, imports: list[str]) -> None:
        path = self.root / (name.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        header = "".join(f"import {module}\n" for module in imports)
        path.write_text(f"{header}\n/-- doc mentioning import Nothing.Here -/\ntheorem t : True := trivial\n")

    def result(self, result_id: str, prefix: str) -> None:
        config_path = f"results/{result_id}/comparator.json"
        (self.root / config_path).parent.mkdir(parents=True, exist_ok=True)
        (self.root / config_path).write_text(
            json.dumps({"challenge_module": f"{prefix}.Challenge", "solution_module": f"{prefix}.Solution"})
        )
        (self.root / "corpus/results").mkdir(parents=True, exist_ok=True)
        (self.root / f"corpus/results/{result_id}.json").write_text(
            json.dumps({"id": result_id, "comparator_config": config_path})
        )


class AffectedResultsTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.fixture = Fixture(self.root)

    def tearDown(self):
        self.tmp.cleanup()

    def select(self, *changed):
        return ar.select(self.root, changed)

    def test_migrated_result_uses_its_record_and_config_paths(self):
        from corpus_ids import legacy_uuid
        path = self.root / 'corpus/results/RESULT-A.json'
        record = json.loads(path.read_text())
        record['id'] = legacy_uuid('result', 'RESULT-A')
        record['legacy_id'] = 'RESULT-A'
        path.write_text(json.dumps(record))
        expected = ('subset', [record['id']])
        self.assertEqual(self.select('corpus/results/RESULT-A.json'), expected)
        self.assertEqual(self.select('results/RESULT-A/comparator.json'), expected)

    def test_transitive_import_change_selects_dependents(self):
        self.assertEqual(self.select("TruthCore/Base.lean"), ("subset", ["RESULT-A"]))
        self.assertEqual(self.select("TruthCore/Mid.lean"), ("subset", ["RESULT-A"]))

    def test_challenge_or_solution_change_selects_result(self):
        self.assertEqual(self.select("TruthCore/Results/C/Challenge.lean"), ("subset", ["RESULT-C"]))
        self.assertEqual(self.select("TruthCore/Results/B/Solution.lean"), ("subset", ["RESULT-B"]))

    def test_own_records_select_result(self):
        self.assertEqual(self.select("results/RESULT-B/comparator.json"), ("subset", ["RESULT-B"]))
        self.assertEqual(self.select("corpus/results/RESULT-C.json"), ("subset", ["RESULT-C"]))

    def test_unrelated_changes_select_nothing(self):
        self.assertEqual(
            self.select("TruthCore/Unused.lean", "corpus/statements/STMT-X.json", "docs/x.md", "TruthCore.lean"),
            ("subset", []),
        )

    def test_prefix_of_result_id_does_not_match_other_result(self):
        self.fixture.result("RESULT-A-EXTRA", "TruthCore.Results.C")
        self.assertEqual(self.select("results/RESULT-A/comparator.json"), ("subset", ["RESULT-A"]))

    def test_toolchain_and_verifier_changes_select_everything(self):
        everything = ("full", ["RESULT-A", "RESULT-B", "RESULT-C"])
        for path in (
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            "scripts/verify-result.sh",
            "scripts/verify-all.sh",
            "scripts/verify-library.sh",
            "scripts/bootstrap-verifier.sh",
            "scripts/verifier-pins.env",
            "scripts/affected_results.py",
            "scripts/TruthCoreConstants.lean",
            "scripts/corpus_records.py",
            "verifier/src/main.rs",
            "verifier/Cargo.lock",
            ".github/workflows/ci.yml",
        ):
            with self.subTest(path=path):
                self.assertEqual(self.select(path, "docs/x.md"), everything)

    def test_scripts_off_the_verification_path_keep_checks_without_proof_shards(self):
        # #2355: only the scripts that select, build, export or check results force a full
        # Comparator run; any other script keeps every Lean, CLI, test and explorer check.
        for path in ("scripts/source_evidence.py", "scripts/test_scaffold_result.py", "scripts/new.py",
                     "scripts/Discover.lean", "scripts/discover_blueprint.py", "scripts/root_imports.py",
                     "scripts/testdata/frontier-transcription-closure.json", "scripts/nested/x.py"):
            with self.subTest(path=path):
                self.assertEqual(ar.input_kind(path), "tooling")
                plan = ar.impact_plan(self.root, [path])
                self.assertEqual((plan["mode"], plan["selected"]), ("subset", []))
                for key in ("lean", "truth_cli", "explorer", "explorer_tests", "report", "comparator_library"):
                    self.assertTrue(plan["checks"][key], key)
                self.assertFalse(plan["checks"]["full"])
                self.assertEqual(ar.nanoda_scope(self.root, [path]), ("scoped", []))

    def test_verification_path_scripts_read_only_listed_scripts(self):
        # Fails when a verification-path script starts reading or importing a script that
        # is not listed, which would otherwise escape the full run (#2355).
        repo = Path(__file__).resolve().parent.parent
        listed = set(ar.VERIFICATION_PATH_SCRIPTS)
        # A shell script runs a script it names on a non-comment line; a Python script uses
        # the local modules it imports (anywhere, including function-local imports). Script
        # names inside data (pattern tables, fixtures) are not uses.
        run = re.compile(r"scripts/([A-Za-z0-9_.-]+)")
        imp = re.compile(r"^\s*(?:from|import)\s+([A-Za-z_][A-Za-z0-9_]*)", re.M)
        for path in sorted(listed):
            text = (repo / path).read_text(encoding="utf-8")
            used = set()
            if path.endswith(".sh"):
                for line in text.splitlines():
                    if not line.lstrip().startswith("#"):
                        used |= {f"scripts/{n.rstrip('.')}" for n in run.findall(line)}
            if path.endswith((".py", ".sh")):
                used |= {f"scripts/{m}.py" for m in imp.findall(text)}
            used = {u for u in used if (repo / u).is_file()}
            with self.subTest(path=path):
                self.assertLessEqual(used, listed, sorted(used - listed))

    def test_nanoda_scope_is_changed_modules_and_reverse_dependents(self):
        self.assertEqual(
            ar.nanoda_scope(self.root, ["TruthCore/Base.lean", "docs/x.md"]),
            (
                "scoped",
                [
                    "TruthCore.Base",
                    "TruthCore.Mid",
                    "TruthCore.Results.A.Challenge",
                    "TruthCore.Results.A.Solution",
                ],
            ),
        )
        self.assertEqual(
            ar.nanoda_scope(self.root, ["TruthCore/Results/C/Solution.lean"]),
            ("scoped", ["TruthCore.Results.C.Solution"]),
        )

    def test_nanoda_scope_covers_dependents_of_a_deleted_module(self):
        (self.root / "TruthCore/Mid.lean").unlink()
        self.assertEqual(
            ar.nanoda_scope(self.root, ["TruthCore/Mid.lean"]),
            ("scoped", ["TruthCore.Results.A.Solution"]),
        )

    def test_nanoda_scope_without_lean_changes_is_empty(self):
        self.assertEqual(ar.nanoda_scope(self.root, ["corpus/statements/STMT-X.json", "docs/x.md"]), ("scoped", []))

    def test_nanoda_scope_is_full_when_every_result_is_selected(self):
        for path in ("lean-toolchain", "scripts/TruthCoreConstants.lean", ".github/actions/lean-setup/action.yml"):
            with self.subTest(path=path):
                self.assertEqual(ar.nanoda_scope(self.root, [path, "TruthCore/Base.lean"]), ("full", []))

    def test_nanoda_modules_cli_reads_git_diff(self):
        def git(*args):
            subprocess.run(
                ["git", "-c", "user.name=t", "-c", "user.email=t@t", *args],
                cwd=self.root,
                check=True,
                capture_output=True,
            )

        git("init", "-q")
        git("add", "-A")
        git("commit", "-qm", "base")
        self.fixture.module("TruthCore.Mid", ["TruthCore.Base", "TruthCore.Unused"])
        git("commit", "-qam", "head")
        output = self.root / "modules.txt"
        subprocess.run(
            [
                sys.executable,
                str(SCRIPT),
                "--root",
                str(self.root),
                "nanoda-modules",
                "--base",
                "HEAD^",
                "--output",
                str(output),
            ],
            check=True,
            capture_output=True,
            env={key: value for key, value in os.environ.items() if key != "GITHUB_OUTPUT"},
        )
        self.assertEqual(output.read_text().split(), ["TruthCore.Mid", "TruthCore.Results.A.Solution"])

    def test_new_result_is_selected_through_its_records(self):
        self.fixture.module("TruthCore.Results.D.Challenge", [])
        self.fixture.module("TruthCore.Results.D.Solution", ["TruthCore.Base"])
        self.fixture.result("RESULT-D", "TruthCore.Results.D")
        mode, selected = self.select(
            "corpus/results/RESULT-D.json",
            "results/RESULT-D/comparator.json",
            "TruthCore/Results/D/Challenge.lean",
            "TruthCore/Results/D/Solution.lean",
        )
        self.assertEqual((mode, selected), ("subset", ["RESULT-D"]))

    def test_research_metadata_with_new_result_and_shared_lean_selects_both(self):
        self.fixture.module("TruthCore.Results.D.Challenge", [])
        self.fixture.module("TruthCore.Results.D.Solution", ["TruthCore.Base"])
        self.fixture.result("RESULT-D", "TruthCore.Results.D")
        changed = ["specs/batch.toml", "explorations/batch.toml", "corpus/results/RESULT-D.json",
                   "TruthCore/Results/D/Solution.lean", "TruthCore/Base.lean"]
        self.assertEqual(self.select(*changed), ("subset", ["RESULT-A", "RESULT-D"]))
        scope, modules = ar.nanoda_scope(self.root, changed)
        self.assertEqual(scope, "scoped")
        self.assertEqual(modules, ["TruthCore.Base", "TruthCore.Mid", "TruthCore.Results.A.Challenge",
                                   "TruthCore.Results.A.Solution", "TruthCore.Results.D.Solution"])

    def test_import_line_forms(self):
        self.fixture.module("TruthCore.Multi", [])
        (self.root / "TruthCore/Multi.lean").write_text(
            "public import TruthCore.Base TruthCore.Unused -- comment\nmeta import TruthCore.Mid\n"
        )
        self.assertEqual(
            ar.module_imports(self.root, "TruthCore.Multi"), ["TruthCore.Base", "TruthCore.Unused", "TruthCore.Mid"]
        )

    def test_shards_partition_and_spread_mathlib_results(self):
        ids = sorted(ar.load_results(self.root))
        shards = [ar.shard(self.root, ids, i, 2) for i in range(2)]
        self.assertEqual(sorted(shards[0] + shards[1]), ids)
        self.assertFalse(set(shards[0]) & set(shards[1]))
        self.assertIn("RESULT-B", shards[0])
        with self.assertRaises(ValueError):
            ar.shard(self.root, ids, 2, 2)

    def test_shard_count(self):
        self.assertEqual(ar.shard_count(self.root, []), 0)
        self.assertEqual(ar.shard_count(self.root, ["RESULT-A"]), 1)
        per_shard = ar.SHARD_CAPACITY // ar.MATHLIB_WEIGHT
        self.assertEqual(ar.shard_count(self.root, ["RESULT-B"] * per_shard), 1)
        self.assertEqual(ar.shard_count(self.root, ["RESULT-B"] * (per_shard + 1)), 2)
        self.assertEqual(ar.shard_count(self.root, ["RESULT-B"] * per_shard * 50), ar.MAX_SHARDS)

    def test_external_imports(self):
        (self.root / "TruthCore.lean").write_text("import TruthCore.Results.B.Solution\nimport TruthCore.Mid\n")
        self.assertEqual(ar.external_imports(self.root), ["Mathlib.Analysis.SpecificLimits.Basic"])

    def test_cli_select_against_git_diff(self):
        git = ["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@example.com"]
        subprocess.run([*git, "init", "-q"], check=True)
        subprocess.run([*git, "add", "-A"], check=True)
        subprocess.run([*git, "commit", "-qm", "base"], check=True)
        (self.root / "TruthCore/Base.lean").write_text("theorem changed : True := trivial\n")
        subprocess.run([*git, "commit", "-qam", "change"], check=True)
        output = subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(self.root), "select", "--base", "HEAD~1"],
            check=True,
            capture_output=True,
            text=True,
        ).stdout
        self.assertEqual(output.split(), ["RESULT-A"])


REPO = SCRIPT.parent.parent
SCRIPT_REFERENCE = re.compile(r"scripts/[A-Za-z0-9_./-]*[A-Za-z0-9_]")
PY_IMPORT = re.compile(r"^\s*(?:from\s+(\w+)\s+import|import\s+(\w+))", re.MULTILINE)


class ImpactPlanTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.fixture = Fixture(self.root)

    def plan(self, *paths, main=False):
        return ar.impact_plan(self.root, paths, main=main)

    def test_docs_only_bypasses_heavy_work_but_keeps_fast_checks(self):
        for paths in [("AGENTS.md",), ("docs/catholic-case.md", "docs/decisions/x.md"),
                      ("README.md", "CONTEXT.md", "CLAUDE.md"),
                      (".agents/skills/truth-core-research/SKILL.md", "AGENTS.md"), ()]:
            with self.subTest(paths=paths):
                for main in (False, True):
                    plan = self.plan(*paths, main=main)
                    self.assertEqual(plan["selected"], [])
                    self.assertEqual([k for k, v in plan["checks"].items() if v], ["fast"])

    def test_deployment_files_run_only_the_fast_checks_because_nothing_reads_them(self):
        plan = ar.impact_plan(self.root, list(ar.DEPLOYMENT_FILES))
        self.assertEqual((plan["mode"], plan["selected"]), ("subset", []))
        self.assertEqual([key for key, run in plan["checks"].items() if run], ["fast"])
        self.assertTrue(ar.impact_plan(self.root, ["deploy/truth-mcp/new.sh"])["checks"]["full"])
        self.assertTrue(ar.impact_plan(self.root, [ar.DEPLOYMENT_FILES[0], "verifier/src/main.rs"])["checks"]["full"])
        for path in ar.DEPLOYMENT_FILES:
            self.assertTrue((REPO / path).is_file(), path)
        # Prose, and the two files of this list, may name them; code and workflows must not.
        named = subprocess.run(["git", "grep", "-lIF", "deploy/truth-mcp", "--", ":!deploy", ":!*.md",
                                ":!scripts/affected_results.py", ":!scripts/test_affected_results.py"],
                               cwd=REPO, capture_output=True, text=True).stdout.split()
        self.assertEqual(named, [])

    def test_leaf_and_shared_lean_keep_binding_results_and_nanoda(self):
        for path in ("TruthCore/Results/A/Solution.lean", "TruthCore/Base.lean"):
            with self.subTest(path=path):
                plan = self.plan(path)
                self.assertEqual(plan["selected"], ["RESULT-A"])
                for key in ("lean", "library_changed", "comparator_library", "report", "explorer_tests"):
                    self.assertTrue(plan["checks"][key])
                for key in ("explorer", "full"):
                    self.assertFalse(plan["checks"][key])
        self.assertIn("TruthCore.Results.A.Solution", ar.nanoda_scope(self.root, ["TruthCore/Base.lean"])[1])

    def test_truth_cli_parity_runs_only_when_an_implementation_may_change(self):
        for path in ("corpus/statements/S.json", "results/RESULT-A/comparator.json",
                     "TruthCore/Results/A/Solution.lean", "AGENTS.md"):
            with self.subTest(path=path):
                self.assertFalse(self.plan(path)["checks"]["truth_cli"])
        for path in ("truth/src/frontier.rs", "truth/tests/golden/frontier/test_fixture.json", "Cargo.toml",
                     "Cargo.lock", "scripts/truth_cli.py", ".github/workflows/ci.yml"):
            with self.subTest(path=path):
                self.assertTrue(self.plan(path)["checks"]["truth_cli"])
        # Corpus drift on the real corpus is still compared after merge and nightly.
        self.assertTrue(self.plan("corpus/statements/S.json", main=True)["checks"]["truth_cli"])
        self.assertTrue(ar.impact_plan(self.root, None)["checks"]["truth_cli"])

    def test_cli_and_retrieval_harness_changes_keep_cli_checks_without_proof_shards(self):
        for path in ("truth/src/frontier.rs", "truth/tests/golden/frontier/test_fixture.json",
                     "truth/tests/golden.rs", "truth/Cargo.toml", "truth/README.md", "Cargo.toml",
                     "Cargo.lock", "scripts/retrieval_benchmark.py",
                     "scripts/retrieval_correctness_benchmark.py",
                     "scripts/test_retrieval_correctness_benchmark.py",
                     "scripts/testdata/retrieval-correctness-measurement.json",
                     "scripts/testdata/retrieval-correctness-oracle.json",
                     "scripts/support_formula.py", "scripts/test_support_formula.py",
                     "scripts/testdata/support-formula-2026-11-13.json"):
            for main in (False, True):
                with self.subTest(path=path, main=main):
                    self.assertEqual(ar.input_kind(path), "tooling")
                    plan = self.plan(path, main=main)
                    self.assertEqual((plan["mode"], plan["selected"]), ("subset", []))
                    self.assertEqual(ar.shard_count(self.root, plan["selected"]), 0)
                    for key in ("fast", "lean", "truth_cli", "explorer_tests", "explorer", "report",
                                "comparator_library"):
                        self.assertTrue(plan["checks"][key], key)
                    for key in ("library_changed", "full"):
                        self.assertFalse(plan["checks"][key], key)
                    self.assertEqual(ar.nanoda_scope(self.root, [path]), ("scoped", []))

    def test_truth_cli_mixed_with_lean_keeps_the_scoped_selection(self):
        plan = self.plan("truth/src/frontier.rs", "TruthCore/Results/A/Solution.lean")
        self.assertEqual((plan["mode"], plan["selected"]), ("subset", ["RESULT-A"]))
        self.assertTrue(plan["checks"]["library_changed"])
        self.assertTrue(plan["checks"]["truth_cli"])
        self.assertFalse(plan["checks"]["full"])

    def test_retrieval_harness_mixed_with_formal_changes_keeps_affected_checks(self):
        retrieval = "scripts/retrieval_correctness_benchmark.py"
        for path, result in (("TruthCore/Base.lean", "RESULT-A"),
                             ("results/RESULT-B/comparator.json", "RESULT-B"),
                             ("corpus/results/RESULT-C.json", "RESULT-C")):
            with self.subTest(path=path):
                plan = self.plan(retrieval, path)
                self.assertEqual((plan["mode"], plan["selected"]), ("subset", [result]))
                self.assertEqual(ar.shard_count(self.root, plan["selected"]), 1)
                for key in ("lean", "truth_cli", "explorer_tests", "explorer", "report",
                            "comparator_library"):
                    self.assertTrue(plan["checks"][key], key)
                self.assertEqual(plan["checks"]["library_changed"], path.endswith(".lean"))
                self.assertEqual(ar.nanoda_scope(self.root, [retrieval, path]),
                                 ar.nanoda_scope(self.root, [path]))
                main = self.plan(retrieval, path, main=True)
                self.assertEqual(main["mode"], "full")
                self.assertEqual(main["selected"], ["RESULT-A", "RESULT-B", "RESULT-C"])

    def test_unlisted_retrieval_scripts_and_fixtures_keep_full_fallback(self):
        # Since #2355 any script off the verification path is tooling; only inputs outside
        # scripts/ fall back to a full run.
        for path in ("retrieval_new.py", "tests/test_retrieval_new.py", "retrieval/benchmark.json"):
            with self.subTest(path=path):
                plan = self.plan("scripts/retrieval_benchmark.py", path)
                self.assertEqual((plan["mode"], plan["selected"]),
                                 ("full", ["RESULT-A", "RESULT-B", "RESULT-C"]))
                self.assertTrue(all(plan["checks"].values()))
                self.assertEqual(ar.nanoda_scope(self.root, [path]), ("full", []))

    def test_selection_and_verifier_inputs_beside_the_cli_still_run_everything(self):
        for path in ("scripts/affected_results.py", "scripts/verify-all.sh", "scripts/verify-result.sh",
                     "scripts/test_affected_results.py", "scripts/bootstrap-verifier.sh",
                     "verifier/Cargo.lock", "verifier/src/main.rs",
                     ".github/workflows/ci.yml", "lean-toolchain", "lakefile.toml", "scripts/result_configs.py"):
            with self.subTest(path=path):
                self.assertNotEqual(ar.input_kind(path), "tooling")
                plan = self.plan("truth/src/frontier.rs", "scripts/retrieval_benchmark.py", path)
                self.assertEqual(plan["mode"], "full")
                self.assertEqual(plan["selected"], ["RESULT-A", "RESULT-B", "RESULT-C"])
                self.assertTrue(all(plan["checks"].values()))

    def test_source_and_corpus_changes_retain_integrity_binding_and_data_tests(self):
        for path in ("corpus/passages/P.json", "corpus/claims/C.json", "corpus/sources/S.json",
                     "corpus/statements/S.json", "corpus/models/M.json", "results/RESULT-A/comparator.json"):
            with self.subTest(path=path):
                plan = self.plan(path)
                for key in ("lean", "explorer_tests", "report", "comparator_library"):
                    self.assertTrue(plan["checks"][key])
                self.assertFalse(plan["checks"]["explorer"])
                self.assertFalse(plan["checks"]["library_changed"])

    def test_supported_research_metadata_keeps_corpus_checks_without_selecting_all_results(self):
        for path in ("specs/batch.toml", "explorations/map.toml"):
            with self.subTest(path=path):
                plan = self.plan(path)
                expected = self.plan("corpus/statements/S.json")
                for key in ("checks", "mode", "selected"):
                    self.assertEqual(plan[key], expected[key])
                self.assertEqual(ar.nanoda_scope(self.root, [path]), ("scoped", []))
                self.assertEqual(self.plan(path, main=True)["mode"], "full")

    def test_unknown_research_neighbors_and_future_formats_keep_full_fallback(self):
        for path in ("specs/batch.json", "specs/batch.py", "explorations/map.yaml",
                     "specs/nested/batch.toml", "explorations/nested/map.toml", "other/batch.toml"):
            with self.subTest(path=path):
                plan = self.plan(path)
                self.assertTrue(plan["checks"]["full"])
                self.assertEqual(plan["selected"], ["RESULT-A", "RESULT-B", "RESULT-C"])

    def test_explorer_only_gets_live_report_and_both_browsers_without_library_recheck(self):
        for path in ("apps/corpus-explorer/src/lib/corpus.ts", "bun.lock", "package.json", "turbo.json"):
            with self.subTest(path=path):
                plan = self.plan(path)
                for key in ("explorer", "explorer_tests", "report", "comparator_library"):
                    self.assertTrue(plan["checks"][key])
                for key in ("lean", "library_changed"):
                    self.assertFalse(plan["checks"][key])
                self.assertEqual(plan["selected"], [])

    def test_uncertain_tooling_generator_and_verifier_inputs_run_everything(self):
        for path in ("unknown", "docs/executable.py", "TruthCore/new.data", "scripts/affected_results.py",
                     "scripts/test_affected_results.py", "scripts/verify-library.sh",
                     "scripts/TruthCoreConstants.lean", "scripts/corpus_records.py",
                     "scripts/verifier-pins.env", ".github/workflows/ci.yml", ".github/actions/new/action.yml",
                     "verifier/README.md", "lean-toolchain", "lake-manifest.json"):
            with self.subTest(path=path):
                plan = self.plan(path)
                self.assertTrue(all(plan["checks"].values()))
                self.assertEqual(plan["selected"], ["RESULT-A", "RESULT-B", "RESULT-C"])

    def test_main_formal_changes_remain_exhaustive_without_unrelated_browsers(self):
        for path in ("TruthCore/Base.lean", "corpus/passages/P.json"):
            plan = self.plan(path, main=True)
            self.assertEqual(plan["mode"], "full")
            self.assertEqual(plan["selected"], ["RESULT-A", "RESULT-B", "RESULT-C"])
            for key in ("lean", "library_changed", "report"):
                self.assertTrue(plan["checks"][key])
            self.assertFalse(plan["checks"]["explorer"])

    def test_missing_base_and_full_nightly_manual_cli(self):
        for args in (("--base", "unavailable"), ("--all",)):
            with self.subTest(args=args):
                output = self.root / "github-output"
                summary = self.root / "summary"
                output.write_text("")
                result = subprocess.run(
                    [sys.executable, str(SCRIPT), "--root", str(self.root), "select", *args],
                    env={**os.environ, "GITHUB_OUTPUT": str(output), "GITHUB_STEP_SUMMARY": str(summary)},
                    capture_output=True, text=True, check=True,
                )
                self.assertEqual(result.stdout.split(), ["RESULT-A", "RESULT-B", "RESULT-C"])
                self.assertIn("mode=full", output.read_text())
                for key in ("lean", "library_changed", "explorer", "report", "comparator_library"):
                    self.assertIn(f"{key}=true", output.read_text())
                self.assertIn("not fresh formal certification", summary.read_text())

    def test_git_diff_preserves_unusual_names_and_both_sides_of_renames(self):
        git = ["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t"]
        subprocess.run([*git, "init", "-q"], check=True)
        subprocess.run([*git, "add", "-A"], check=True)
        subprocess.run([*git, "commit", "-qm", "base"], check=True)
        path = "unexpected\nname.txt"
        (self.root / path).write_text("unknown input")
        old = "TruthCore/Base.lean"
        new = "TruthCore/Renamed.lean"
        (self.root / old).rename(self.root / new)
        subprocess.run([*git, "add", "-A"], check=True)
        subprocess.run([*git, "commit", "-qm", "rename and unknown"], check=True)
        changed = ar.git_changed_files(self.root, "HEAD^", "HEAD")
        self.assertEqual(sorted(changed), sorted([path, old, new]))
        self.assertTrue(ar.impact_plan(self.root, changed)["checks"]["full"])

    def test_docs_mixed_with_an_input_does_not_hide_the_input(self):
        for path in ("TruthCore/Base.lean", "corpus/claims/C.json", "unknown"):
            self.assertEqual(self.plan("docs/x.md", path)["checks"], self.plan(path)["checks"])


class ResearchMetadataValidationTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        (self.root / "scripts").mkdir()
        for name in ("argument_batch.py", "corpus_ids.py"):
            shutil.copyfile(REPO / "scripts" / name, self.root / "scripts" / name)
        (self.root / "corpus/statements").mkdir(parents=True)
        self.statement = "bb5931e4-f966-432f-bcca-2529c7997ca3"
        (self.root / "corpus/statements/s.json").write_text(json.dumps(
            {"id": self.statement, "label": "Known statement", "paraphrase": "Known"}))
        (self.root / "specs").mkdir()
        (self.root / "explorations").mkdir()
        self.git("init", "-q")
        self.commit()

    def git(self, *args):
        return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *args],
                              cwd=self.root, check=True, capture_output=True)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "fixture")

    def validate(self, base="HEAD^1"):
        return subprocess.run([sys.executable, str(SCRIPT), "--root", str(self.root),
                               "check-research-metadata", "--base", base],
                              capture_output=True, text=True)

    def test_standalone_materialized_map_and_spec_validate_without_writes(self):
        (self.root / "explorations/map.toml").write_text(
            'target = "Known statement"\n[[node]]\nid = "Known statement"\n'
            'new = true\ntext = "Proposed at design time"\n[[edge]]\n'
            'premises = ["Known statement"]\nconclusion = "Known statement"\n')
        (self.root / "specs/batch.toml").write_text(
            '[batch]\nvocab = "TruthCore.Test"\nresults = "TruthCore.Results.Test"\n'
            '[[argument]]\nid = "Known identity"\ntheorem = "identity"\n'
            'premises = ["Known statement"]\nconclusion = "Known statement"\n'
            'rule = "identity"\nmeaning = "Identity"\n')
        self.commit()
        before = {p: p.read_bytes() for p in self.root.rglob("*") if p.is_file() and ".git" not in p.parts}
        result = self.validate()
        self.assertEqual(result.returncode, 0, result.stderr)
        # Importing the helpers may create Python bytecode, but never generated records.
        after = {p: p.read_bytes() for p in self.root.rglob("*")
                 if p.is_file() and ".git" not in p.parts and "__pycache__" not in p.parts}
        self.assertEqual(before, after)

    def test_invalid_changed_toml_shape_and_references_fail(self):
        for path, text in (("specs/batch.toml", "[batch"),
                           ("specs/batch.toml", '[[statement]]\nid="New"\nparaphrase="New"\n'),
                           ("specs/batch.toml", '[batch]\n[[argument]]\nid="New"\n'
                            'premises=["Unknown"]\nconclusion="Known statement"\n'),
                           ("explorations/map.toml", '[[node]]\nid="Unknown"\n'),
                           ("explorations/map.toml", '[[edge]]\npremises=[]\nconclusion="Unknown"\n')):
            with self.subTest(path=path, text=text):
                (self.root / path).write_text(text)
                self.commit()
                self.assertNotEqual(self.validate().returncode, 0)

    def test_deleted_metadata_does_not_require_the_removed_file(self):
        path = self.root / "specs/deleted.toml"
        path.write_text("[batch]\n")
        self.commit()
        path.unlink()
        self.commit()
        self.assertEqual(self.validate().returncode, 0)

    def test_unavailable_base_validates_all_current_metadata_instead(self):
        path = self.root / "specs/batch.toml"
        path.write_text("[batch]\n")
        result = self.validate(base="unavailable")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("validate all supported research metadata", result.stderr)
        path.write_text("[batch")
        self.assertNotEqual(self.validate(base="unavailable").returncode, 0)

    def test_ambiguous_materialized_identity_still_fails(self):
        (self.root / "corpus/statements/other.json").write_text(json.dumps(
            {"id": "d8567b25-7f25-4881-9a3c-86f12624427a", "label": "Known statement", "paraphrase": "Other"}))
        (self.root / "explorations/map.toml").write_text(
            '[[node]]\nid="Known statement"\nnew=true\ntext="Design"\n')
        self.commit()
        self.assertNotEqual(self.validate().returncode, 0)


def workflow_shell(step_name):
    """Execute the actual workflow shell without adding a YAML dependency to CI tests."""
    workflow = (REPO / ".github/workflows/ci.yml").read_text()
    step = workflow.split(f"- name: {step_name}\n", 1)[1]
    lines = step.split("        run: |\n", 1)[1].splitlines()
    script = []
    for line in lines:
        if line and not line.startswith("          "):
            break
        script.append(line[10:])
    return "\n".join(script)


class ComparatorAggregateTest(unittest.TestCase):
    def test_source_checks_never_acquire_live_witnesses_in_ci(self):
        workflow = (REPO / ".github/workflows/ci.yml").read_text()
        for line in workflow.splitlines():
            self.assertNotRegex(line, r"source_evidence\.py\s+(verify|materialize|raw-witness|web-hashes)\b")
        attribution = workflow_shell("Check attribution of new or changed stating claims")
        self.assertIn("attribution-check --base HEAD^1", attribution)
        self.assertNotIn("--materialize", attribution)
        self.assertIn("run: target/release/truth check\n", workflow)
        self.assertIn("python3 -m unittest discover", workflow)

    def gate(self, **changes):
        environment = {"PLAN": "success", "LIBRARY": "skipped", "SHARDS": "skipped", "MODE": "subset",
                       "COUNT": "0", "EXPECT_LIBRARY": "false", "EXPECT_REPORT": "false", "EXPLORER": "false",
                       "REUSE": "skipped", "PENDING": "", "REUSED": "", "SAME_TREE": "false"}
        environment.update(changes)
        result = subprocess.run(["bash", "-euo", "pipefail", "-c", workflow_shell("Check comparator jobs")],
                                env={**os.environ, **environment}, capture_output=True, text=True)
        return result.returncode

    def test_unaffected_and_running_branches(self):
        self.assertEqual(self.gate(), 0)
        self.assertEqual(self.gate(LIBRARY="success", EXPECT_LIBRARY="true", EXPECT_REPORT="true", EXPLORER="true"), 0)
        self.assertEqual(self.gate(LIBRARY="success", EXPECT_LIBRARY="true", EXPECT_REPORT="true",
                                   SHARDS="success", COUNT="3", MODE="full", **self.reuse(3, 0)), 0)
        self.assertEqual(self.gate(COUNT="3", SHARDS="success", **self.reuse(1, 2)), 0)
        self.assertEqual(self.gate(COUNT="3", SHARDS="skipped", **self.reuse(0, 3)), 0)

    @staticmethod
    def reuse(pending, reused, result="success"):
        return {"REUSE": result, "PENDING": str(pending), "REUSED": str(reused)}

    def test_reuse_accounts_for_every_selected_result(self):
        for change in (self.reuse(1, 1), self.reuse(3, 1), self.reuse(3, 0, "failure"), self.reuse(3, 0, "skipped"),
                       self.reuse("", ""), self.reuse("", 3), self.reuse(3, "")):
            with self.subTest(change=change):
                self.assertEqual(self.gate(COUNT="3", SHARDS="success", **self.reuse(3, 0)), 0)
                self.assertNotEqual(self.gate(COUNT="3", SHARDS="success", **change), 0)
        # Pending results need successful shards; a full run never passes on reuse alone.
        for shards in ("skipped", "failure", "cancelled"):
            self.assertNotEqual(self.gate(COUNT="3", SHARDS=shards, **self.reuse(1, 2)), 0)
        self.assertNotEqual(self.gate(COUNT="3", SHARDS="skipped", MODE="full", LIBRARY="success", EXPECT_LIBRARY="true",
                                      EXPECT_REPORT="true", **self.reuse(0, 3)), 0)

    def test_failures_cancellations_and_unexpected_skips_block(self):
        for change in ({"PLAN": "failure"}, {"PLAN": "skipped"}, {"COUNT": ""}, {"MODE": ""},
                       {"LIBRARY": "failure"}, {"LIBRARY": "cancelled"}, {"EXPECT_LIBRARY": ""},
                       {"EXPECT_LIBRARY": "true"}, {"COUNT": "1"}, {"SHARDS": "failure"},
                       {"SHARDS": "cancelled"}, {"MODE": "full"}, {"EXPLORER": "true"},
                       {"EXPECT_REPORT": "true"}):
            with self.subTest(change=change):
                self.assertNotEqual(self.gate(**change), 0)
        self.assertNotEqual(self.gate(EXPECT_LIBRARY="true", LIBRARY="failure", COUNT="1", SHARDS="success",
                                     **self.reuse(1, 0)), 0)
        self.assertNotEqual(self.gate(EXPECT_LIBRARY="true", LIBRARY="success", EXPECT_REPORT=""), 0)
        self.assertNotEqual(self.gate(EXPLORER=""), 0)
        self.assertNotEqual(self.gate(EXPECT_LIBRARY="true", LIBRARY="success", COUNT="1", SHARDS="success",
                                     MODE="full", EXPECT_REPORT="false", **self.reuse(1, 0)), 0)

    def test_full_main_run_may_leave_out_only_the_reports_and_only_after_the_same_pass(self):
        run = dict(LIBRARY="success", EXPECT_LIBRARY="true", SHARDS="success", COUNT="3", MODE="full",
                   SAME_TREE="true", **self.reuse(1, 2))
        self.assertEqual(self.gate(**run), 0)
        for change in ({"SAME_TREE": "false"}, {"SAME_TREE": ""}, {"SHARDS": "skipped"}, {"SHARDS": "failure"},
                       {"LIBRARY": "skipped"}, {"LIBRARY": "failure"}, {"REUSE": "failure"}, {"EXPLORER": "true"},
                       {"EXPECT_LIBRARY": "false", "LIBRARY": "skipped"}):
            with self.subTest(change=change):
                self.assertNotEqual(self.gate(**{**run, **change}), 0)

    def outputs(self, step, **environment):
        """The outputs a workflow step writes, run with the workflow's own shell text."""
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / "output"
            file.touch()
            subprocess.run(["bash", "-e", "-c", workflow_shell(step)], check=True, capture_output=True,
                           env={**os.environ, "GITHUB_OUTPUT": str(file), **environment})
            return dict(line.split("=", 1) for line in file.read_text().splitlines())

    def test_only_a_push_with_a_hit_leaves_jobs_out(self):
        plan = {"EXPLORER": "true", "EXPLORER_TESTS": "true", "REPORT": "true", "COMPARATOR_LIBRARY": "true"}
        full = {"same_tree": "false", "explorer": "true", "explorer_tests": "true", "report": "true",
                "comparator_library": "true"}
        step = "Leave out what that run already did"
        for event, hit in (("push", "false"), ("push", ""), ("pull_request", "true"), ("schedule", "true"),
                           ("workflow_dispatch", "true")):
            with self.subTest(event=event, hit=hit):
                self.assertEqual(self.outputs(step, EVENT=event, HIT=hit, LIBRARY_CHANGED="true", **plan), full)
        for library in ("true", "false"):
            self.assertEqual(self.outputs(step, EVENT="push", HIT="true", LIBRARY_CHANGED=library, **plan),
                             {"same_tree": "true", "explorer": "false", "explorer_tests": "false", "report": "false",
                              "comparator_library": library})

    def test_only_a_complete_pull_request_run_is_stored(self):
        run = {"KEY": "passed-tree-x", "RESULTS": "success skipped success", "CORPUS": "success",
               "EXPLORER": "true", "EXPLORER_TESTS": "true", "TESTS": "success",
               "BROWSER_ROOT": "success", "BROWSER_PAGES": "success"}

        def complete(**changes):
            return self.outputs("Check that this pull request ran everything its plan selected",
                                **{**run, **changes})["complete"]

        self.assertEqual(complete(), "true")
        self.assertEqual(complete(EXPLORER="false", BROWSER_ROOT="skipped", BROWSER_PAGES="skipped"), "true")
        self.assertEqual(complete(EXPLORER_TESTS="false", TESTS="skipped"), "true")
        for change in ({"KEY": ""}, {"RESULTS": ""}, {"RESULTS": "success failure"}, {"RESULTS": "cancelled success"},
                       *({job: result} for job in ("CORPUS", "TESTS", "BROWSER_ROOT", "BROWSER_PAGES")
                         for result in ("skipped", "failure", "cancelled", "")),
                       {"EXPLORER": "false"}, {"EXPLORER": ""}, {"EXPLORER_TESTS": "false"}, {"EXPLORER_TESTS": ""}):
            with self.subTest(change=change):
                self.assertEqual(complete(**change), "false")

    def test_main_never_leaves_out_comparator_nanoda_or_the_cli_job(self):
        """What a pull request selects more narrowly than main must not depend on its pass."""
        workflow = (REPO / ".github/workflows/ci.yml").read_text()
        jobs = dict(re.findall(r"^  ([a-z-]+):\n((?:(?:    .*)?\n)+)", workflow.split("\njobs:\n", 1)[1], re.M))
        conditions = {name: (re.search(r"^    if: (.*)$", body, re.M) or [None, ""])[1] for name, body in jobs.items()}
        self.assertEqual([name for name, text in conditions.items() if "same_tree" in text], ["corpus-and-lean"])
        library = jobs["comparator-library"]
        self.assertEqual(re.findall(r".*same_tree.*", library),
                         ["          save: ${{ needs.comparator-plan.outputs.same_tree }}"])
        self.assertEqual(conditions["truth-cli"], "needs.comparator-plan.outputs.truth_cli == 'true'")
        for output in ("mode", "count", "library_changed", "truth_cli", "lean"):
            self.assertIn(f"      {output}: ${{{{ steps.select.outputs.{output} }}}}\n", jobs["comparator-plan"])
        # The aggregate is the last job, so the pass is stored before the pull request can merge.
        needed = set(re.findall(r"^      - ([a-z-]+)$", jobs["comparator"], re.M))
        self.assertEqual(needed, set(jobs) - {"comparator"})

    def test_a_pull_request_and_main_agree_on_what_a_pass_covers(self):
        """The key holds these outputs; if they differed by event, main would never skip."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            Fixture(root)
            for paths in (["TruthCore/Base.lean"], ["results/RESULT-A/comparator.json"], ["docs/a.md"],
                          ["truth/src/main.rs"], ["apps/corpus-explorer/a.ts"], [".github/workflows/ci.yml"], ["new"]):
                plans = [ar.impact_plan(root, paths, main=main)["checks"] for main in (False, True)]
                for name in ("lean", "explorer_tests", "explorer", "report"):
                    self.assertEqual(plans[0][name], plans[1][name], (paths, name))

    def test_nanoda_full_mode_calls_full_verifier_even_with_empty_module_file(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            verifier = root / "scripts/verify-library.sh"
            verifier.write_text('#!/bin/sh\nprintf "%s\\n" "$*" > "$RUNNER_TEMP/arguments"\n')
            verifier.chmod(0o755)
            (root / "nanoda-modules.txt").write_text("")
            for scope, expected in (("full", ""), ("scoped", f"--modules {root}/nanoda-modules.txt")):
                result = subprocess.run(["bash", "-e", "-c", workflow_shell(
                    "Verify TruthCore declarations and their dependencies with NanoDa")], cwd=root,
                    env={**os.environ, "SCOPE": scope, "RUNNER_TEMP": str(root)}, capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual((root / "arguments").read_text().strip(), expected)

    def test_cargo_cache_never_bypasses_verification_or_writes_from_a_pr(self):
        workflow = (REPO / ".github/workflows/ci.yml").read_text()
        job = workflow.split("  truth-cli:\n", 1)[1].split("  corpus-and-lean:\n", 1)[0]
        verify = job.split("- name: Verify Rust corpus CLI\n", 1)[1].split("      - name:", 1)[0]
        self.assertNotIn("if:", verify)
        for command in ("cargo fmt --all --check", "cargo clippy --locked -p truth --all-targets -- -D warnings",
                        "cargo test --locked -p truth"):
            self.assertIn(command, verify)
        save = job.split("- name: Save Cargo downloads and workspace build output\n", 1)[1]
        self.assertIn("github.ref == 'refs/heads/main' && github.event_name != 'pull_request'", save)
        self.assertIn("steps.cargo-cache.outputs.cache-primary-key", save)
        self.assertIn("rustc -vV; cargo -vV", job)
        self.assertIn("runner.arch", job)
        self.assertNotIn("verifier", job)
        metadata = workflow.split("- name: Validate changed batch specs", 1)[1].split("      - name:", 1)[0]
        self.assertNotIn("if:", metadata)
        self.assertIn("check-research-metadata", metadata)

    def test_offline_source_checks_do_not_require_pdf_extraction(self):
        workflow = (REPO / ".github/workflows/ci.yml").read_text()
        corpus = workflow.split("  corpus-and-lean:\n", 1)[1].split("\n  corpus-explorer:", 1)[0]
        tests = corpus.split("- name: Test corpus tooling and media-span and web-snapshot evidence offline\n", 1)[1].split("      - name:", 1)[0]
        self.assertNotIn("Install PDF source extraction", corpus)
        self.assertNotIn("apt-get", corpus)
        self.assertIn("target/release/truth check", corpus)
        self.assertIn("python3 scripts/bundle_audit.py", corpus)
        self.assertIn("python3 -m unittest discover -s scripts -p 'test_*.py'", tests)
        self.assertNotIn("if:", tests)
        pdf_tests = REPO / "scripts/pdf_source_tests/test_pdf_source_evidence.py"
        self.assertTrue(pdf_tests.is_file())
        # A directory without __init__.py is excluded from unittest discovery at scripts/.
        self.assertFalse((pdf_tests.parent / "__init__.py").exists())
        self.assertFalse((REPO / "scripts/test_pdf_source_evidence.py").exists())

    def test_workflow_gates_keep_stable_checks_and_live_browser_dependency(self):
        workflow = (REPO / ".github/workflows/ci.yml").read_text()
        for job in ("corpus-explorer-browser-root", "corpus-explorer-browser-pages"):
            block = workflow.split(f"  {job}:\n", 1)[1].split("\n  #", 1)[0]
            self.assertIn("needs: [comparator-plan, comparator-library]", block)
            self.assertIn("if: needs.comparator-plan.outputs.explorer == 'true'", block)
        self.assertIn("if: needs.comparator-plan.outputs.comparator_library == 'true'", workflow)
        self.assertIn("if: needs.comparator-plan.outputs.explorer_tests == 'true'", workflow)
        truth_cli = workflow.split("  truth-cli:\n", 1)[1].split("    steps:", 1)[0]
        self.assertIn("needs: comparator-plan", truth_cli)
        self.assertIn("if: needs.comparator-plan.outputs.truth_cli == 'true'", truth_cli)
        self.assertIn("truth_cli: ${{ steps.select.outputs.truth_cli }}", workflow)
        binding = workflow.split("- name: Bind argument records to result theorem types\n")[1].split("run:")[0]
        self.assertIn("if: needs.comparator-plan.outputs.lean == 'true'", binding)


class ExplorerInputsTest(unittest.TestCase):
    def test_data_only_changes_do_not_run_the_explorer(self):
        self.assertEqual(
            ar.explorer_inputs_changed(
                [
                    "corpus/statements/STMT-X.json",
                    "corpus/results/RESULT-X.json",
                    "TruthCore/Results/X/Solution.lean",
                    "TruthCore/Imports/Results.lean",
                    "results/RESULT-X/comparator.json",
                    "docs/decisions/x.md",
                    "scripts/verify-result.sh",
                    "scripts/test_scaffold_result.py",
                ]
            ),
            [],
        )

    def test_explorer_code_changes_run_the_explorer(self):
        changed = [
            "apps/corpus-explorer/src/lib/corpus.ts",
            "apps/corpus-explorer/tests/worldview.browser.test.ts",
            "bun.lock",
            "scripts/corpus_ids.py",
            "scripts/bundle_audit.py",
            "scripts/expression_contracts.py",
            "scripts/contracts/classical-attributes.json",
            "docs/notes/classical-attributes-migration.json",
            "docs/notes/classical-attributes-all-migration.json",
            "docs/notes/naming-first-mover-migration.json",
            ".github/workflows/ci.yml",
        ]
        self.assertEqual(ar.explorer_inputs_changed(changed), sorted(changed))

    def test_patterns_cover_every_script_the_explorer_reads(self):
        """Every scripts/ file the build or a browser test names, and the Python those import,
        is an input. Unit tests (`src/**/*.test.ts`) run in the unconditional explorer job."""
        app = REPO / "apps" / "corpus-explorer"
        sources = [*app.glob("src/**/*.ts"), *app.glob("src/**/*.tsx")]
        referenced = {
            match
            for path in [*(p for p in sources if not p.name.endswith(".test.ts")), *app.glob("tests/*.ts")]
            for match in SCRIPT_REFERENCE.findall(path.read_text(encoding="utf-8"))
            if (REPO / match).is_file()
        }
        # The explorer reads the corpus through the Rust CLI; it still names the identity module.
        self.assertIn("scripts/corpus_ids.py", referenced)
        pending = [path for path in referenced if path.endswith(".py")]
        while pending:
            text = (REPO / pending.pop()).read_text(encoding="utf-8")
            for groups in PY_IMPORT.findall(text):
                module = f"scripts/{groups[0] or groups[1]}.py"
                if (REPO / module).is_file() and module not in referenced:
                    referenced.add(module)
                    pending.append(module)
        self.assertEqual(sorted(referenced - set(ar.explorer_inputs_changed(referenced))), [])

    def test_cli_explorer_against_git_diff(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            git = ["git", "-C", tmp, "-c", "user.name=t", "-c", "user.email=t@example.com"]
            subprocess.run([*git, "init", "-q"], check=True)
            (root / "corpus").mkdir()
            (root / "corpus/a.json").write_text("{}\n")
            subprocess.run([*git, "add", "-A"], check=True)
            subprocess.run([*git, "commit", "-qm", "base"], check=True)

            def explorer():
                return subprocess.run(
                    [sys.executable, str(SCRIPT), "--root", tmp, "explorer", "--base", "HEAD~1"],
                    check=True,
                    capture_output=True,
                    text=True,
                ).stdout.strip()

            (root / "corpus/a.json").write_text('{"changed": true}\n')
            subprocess.run([*git, "commit", "-qam", "data"], check=True)
            self.assertEqual(explorer(), "false")
            (root / "package.json").write_text("{}\n")
            subprocess.run([*git, "add", "-A"], check=True)
            subprocess.run([*git, "commit", "-qm", "code"], check=True)
            self.assertEqual(explorer(), "true")


if __name__ == "__main__":
    unittest.main()
