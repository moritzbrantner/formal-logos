"""`scripts/BindTypes.lean` tagged-binder instantiations (#2239) against Lean.

A fixture module checks argument indices past implicit and instance binders,
eta, compound lambdas, applied and bound variables, projections, aliases and
partial application against a golden file (`--update` rewrites it). A
regression on the real corpus checks 777646a5's `God` binder (index 6) filled
with `Signature.IsGod` in result d1753206.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from lean_test_support import requires_built

ROOT = Path(__file__).resolve().parents[1]
NS = 'TruthCore.InstantiationFixture.'
GOLDEN = ROOT / 'scripts/fixtures/BindTypesInstantiations.golden.json'
RUN = ['python3', 'scripts/worker_env.py', '--', 'lake', 'env', 'lean']
HAS_LAKE = shutil.which('lake') or (Path.home() / '.elan/bin/lake').exists()


def export(request: dict, lean_path: str | None = None) -> list:
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / 'request.json'
        path.write_text(json.dumps(request))
        env = dict(os.environ)
        if lean_path:
            env['LEAN_PATH'] = lean_path + os.pathsep + env.get('LEAN_PATH', '')
        completed = subprocess.run(RUN + ['--run', 'scripts/BindTypes.lean', str(path)], cwd=ROOT,
                                   env=env, capture_output=True, text=True)
    if completed.returncode:
        raise AssertionError(completed.stdout + completed.stderr)
    return json.loads(completed.stdout)


def fixture_view() -> dict:
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        compiled = subprocess.run(RUN + [f'--root={ROOT / "scripts/fixtures"}', '-o',
                                         str(directory / 'BindTypesInstantiations.olean'),
                                         'scripts/fixtures/BindTypesInstantiations.lean'],
                                  cwd=ROOT, capture_output=True, text=True)
        if compiled.returncode:
            raise AssertionError(compiled.stdout + compiled.stderr)
        out = export({'modules': ['BindTypesInstantiations'], 'theorems': [NS + 'uses'],
                      'tagged_parameters': [[NS + 'Tagged', 'God'], [NS + 'Tagged', 'Rel'],
                                            [NS + 'Frame', 'pred'], [NS + 'Missing', 'X']]},
                     lean_path=str(directory))
    described, echo = out[0], out[-1]
    items = {binder['name']: binder['instantiations'] for binder in described['binders']}
    items['⊢'] = described['result']['instantiations']
    return {'instantiations': items, 'echo': echo}


@unittest.skipUnless(HAS_LAKE, 'Lean integration requires lake')
class FixtureInstantiationsTest(unittest.TestCase):
    def test_matches_golden(self):
        view = fixture_view()
        self.assertEqual(view, json.loads(GOLDEN.read_text()))

    def test_golden_covers_the_cases(self):
        view = json.loads(GOLDEN.read_text())
        items = view['instantiations']
        def god(name):
            return [i['filler'] for i in items[name] if i['parameter'] == 'God']
        # Index 3 past {B} {R} [Inhabited B]; Rel at 4.
        self.assertIn([NS + 'Tagged', 'God', 3], view['echo']['tagged_resolved'])
        self.assertIn([NS + 'Tagged', 'Rel', 4], view['echo']['tagged_resolved'])
        self.assertEqual(god('hConstant'), [{'constant': NS + 'isGod', 'applied': 0}])
        self.assertEqual(god('hEta'), [{'constant': NS + 'isGod', 'applied': 0}])
        self.assertEqual(god('hLambda'), [{'other': True}])
        self.assertEqual(god('hVariable'), [{'variable': 0, 'name': 'G', 'applied': 0}])
        self.assertEqual(god('hApplied'), [{'variable': 2, 'name': 'Rel2', 'applied': 1}])
        self.assertEqual(god('hBound'), [{'bound': True}])
        self.assertEqual(god('hProjection'), [{'constant': NS + 'Frame.pred', 'applied': 2,
                                              'projection_of': NS + 'Frame', 'field': 'pred',
                                              'extra_arguments': 0}])
        self.assertEqual(god('hAppliedProjection')[0]['extra_arguments'], 1)
        self.assertEqual(god('hAlias'), [{'constant': NS + 'isGodAlias', 'applied': 0,
                                         'alias_of': NS + 'isGod'}])
        # Partially applied: God present, Rel (index 4) missing; nothing without God.
        self.assertEqual([i['parameter'] for i in items['hPartial']], ['God'])
        self.assertEqual(items['hNone'], [])
        self.assertEqual({tuple(u[:2]) for u in view['echo']['tagged_unresolved']},
                         {(NS + 'Frame', 'pred'), (NS + 'Missing', 'X')})


@unittest.skipUnless(HAS_LAKE, 'Lean integration requires lake')
@requires_built('TruthCore.Results.Case.Catholicism.StagesOneTwo.Solution')
class CorpusRegressionTest(unittest.TestCase):
    def test_777646a5_god_is_filled_with_signature_is_god(self):
        reading = 'TruthCore.Latin.Aquinas.SummaTheologiae.CreatedAgentIsAppliedToActByGodReading'
        out = export({'modules': ['TruthCore.Results.Case.Catholicism.StagesOneTwo.Solution'],
                      'theorems': ['TruthCore.Results.Case.Catholicism.StagesOneTwo.uniqueClassicalGodExists'],
                      'tagged_parameters': [[reading, 'God']]})
        self.assertIn([reading, 'God', 6], out[-1]['tagged_resolved'])
        fills = [i['filler'] for binder in out[0]['binders'] for i in binder['instantiations']]
        self.assertEqual(fills, [{'constant': 'TruthCore.Case.Catholicism.Signature.IsGod', 'applied': 1,
                                  'projection_of': 'TruthCore.Case.Catholicism.Signature', 'field': 'IsGod',
                                  'extra_arguments': 0}])


if __name__ == '__main__':
    if '--update' in sys.argv:
        GOLDEN.write_text(json.dumps(fixture_view(), indent=1, ensure_ascii=False, sort_keys=True) + '\n')
        print(f'wrote {GOLDEN.relative_to(ROOT)}')
    else:
        unittest.main()
