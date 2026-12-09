"""`scripts/SenseInclusions.lean` fillings of neutral markers (#2380) against Lean.

A fixture module marks binder `S` of `JointTrue` and fills it in six
theorems: with a theorem variable, with a project definition that reaches
no sense, with an inline set that applies the other sense `NecessaryAt` (the
hostile filling of #2380), with a definition whose value reaches it, with a
variable bound inside the type, and through a partial application. The
exporter must report a variable, the reaches of each filler and the partial
filling; `truth` then counts the marker only without the hostile ones
(`senses::inclusions::judge`, unit-tested in Rust).
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
NS = 'TruthCore.NeutralFixture.'
RUN = ['python3', 'scripts/worker_env.py', '--', 'lake', 'env', 'lean']
HAS_LAKE = shutil.which('lake') or (Path.home() / '.elan/bin/lake').exists()
THEOREMS = ['viaVariable', 'viaFreeFiller', 'viaHostileFiller', 'viaDefinition', 'viaBound',
            'viaPartial']


def export() -> list:
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        compiled = subprocess.run(RUN + [f'--root={ROOT / "scripts/fixtures"}', '-o',
                                         str(directory / 'SenseInclusionsNeutral.olean'),
                                         'scripts/fixtures/SenseInclusionsNeutral.lean'],
                                  cwd=ROOT, capture_output=True, text=True)
        if compiled.returncode:
            raise AssertionError(compiled.stdout + compiled.stderr)
        request = directory / 'request.json'
        request.write_text(json.dumps({
            'root_module': 'SenseInclusionsNeutral',
            'sense_constants': [NS + 'JointTrue', NS + 'NecessaryAt'],
            'records': [],
            'neutral': [{'declaration': NS + 'JointTrue', 'parameter': 'S',
                         'theorems': [NS + name for name in THEOREMS] + [NS + 'missing']},
                        {'declaration': NS + 'JointTrue', 'parameter': 'X', 'theorems': []}],
        }))
        env = dict(os.environ)
        env['LEAN_PATH'] = str(directory) + os.pathsep + env.get('LEAN_PATH', '')
        completed = subprocess.run(RUN + ['--run', 'scripts/SenseInclusions.lean', str(request)],
                                   cwd=ROOT, env=env, capture_output=True, text=True)
    if completed.returncode:
        raise AssertionError(completed.stdout + completed.stderr)
    return json.loads(completed.stdout)


@unittest.skipUnless(HAS_LAKE, 'Lean integration requires lake')
class NeutralFillingsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        out = export()
        items = [item for item in out if 'neutral_declaration' in item]
        cls.marked = next(item for item in items if item['parameter'] == 'S')
        cls.unknown = next(item for item in items if item['parameter'] == 'X')
        cls.by_theorem = {theorem['theorem'].removeprefix(NS): theorem
                          for theorem in cls.marked['theorems']}

    def fillings(self, name):
        return self.by_theorem[name]['fillings']

    def test_binder_and_own_reach(self):
        self.assertEqual(self.marked['index'], 1)
        # The declaration is itself a sense: its own type reaches it, not NecessaryAt.
        self.assertEqual(self.marked['own'], [NS + 'JointTrue'])
        self.assertIn(NS + 'viaVariable', self.marked['unfolded'])

    def test_variable_filler(self):
        # Both the hypothesis and the conclusion apply JointTrue to S.
        self.assertEqual(self.fillings('viaVariable'), [{'filler': 'S', 'variable': True}] * 2)

    def test_sense_free_filler(self):
        self.assertEqual(self.fillings('viaFreeFiller'),
                         [{'filler': NS + 'Members n', 'reaches': []}])

    def test_hostile_filler_reaches_the_other_sense(self):
        [filling] = self.fillings('viaHostileFiller')
        self.assertEqual(filling['reaches'], [NS + 'NecessaryAt'])
        self.assertNotIn('variable', filling)
        [through] = self.fillings('viaDefinition')
        self.assertEqual(through, {'filler': NS + 'NecessarySet w', 'reaches': [NS + 'NecessaryAt']})

    def test_bound_and_partial_fillings(self):
        self.assertEqual(self.fillings('viaBound'), [{'filler': 'T', 'reaches': []}])
        self.assertEqual(self.fillings('viaPartial'), [{'partial': True}])

    def test_unknown_theorem_and_binder(self):
        self.assertEqual(self.by_theorem['missing'], {'theorem': NS + 'missing', 'found': False})
        self.assertEqual(self.unknown['blocked'], "not a binder of the declaration's type")


if __name__ == '__main__':
    unittest.main()
