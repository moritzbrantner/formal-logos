"""One-time worker preflight and literal command passthrough, without real tools."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import worker_env


class WorkerEnvironmentTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.cache = self.root / 'cache with spaces'
        self.pin = 'leanprover/lean4:v4.35.0'
        (self.root / 'lean-toolchain').write_text(self.pin + '\n')
        exporter = self.cache / 'lean4export/lean-toolchain'
        exporter.parent.mkdir(parents=True)
        exporter.write_text(self.pin + '\n')
        for name in worker_env.BINARIES:
            path = self.cache / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text('#!/bin/sh\nexit 0\n')
            path.chmod(0o700)
        self.inherited = {'HOME': str(self.root / 'home'), 'PATH': '/fixture/bin'}
        self.env = {**self.inherited, 'TRUTH_CORE_VERIFIER_HOME': str(self.cache)}

    def test_explicit_environment_precedes_local_config(self):
        with patch.object(worker_env, 'git') as git:
            env = worker_env.environment(self.root, self.env)
        git.assert_not_called()
        self.assertEqual(env['TRUTH_CORE_VERIFIER_HOME'], str(self.cache))
        self.assertEqual(env['PATH'], str(self.root / 'home/.elan/bin') + ':/fixture/bin')
        self.assertEqual(self.env['PATH'], '/fixture/bin')

    def test_local_config_precedes_default(self):
        with patch.object(worker_env, 'git', return_value=str(self.cache)) as git:
            env = worker_env.environment(self.root, self.inherited)
        git.assert_called_once_with(self.root, 'config', '--local', '--get',
                                    'truthcore.verifierHome', optional=True)
        self.assertEqual(env['TRUTH_CORE_VERIFIER_HOME'], str(self.cache))

    def test_default_and_empty_environment_override(self):
        with patch.object(worker_env, 'git', return_value=''):
            env = worker_env.environment(self.root, {**self.inherited,
                                                   'TRUTH_CORE_VERIFIER_HOME': ''})
        self.assertEqual(env['TRUTH_CORE_VERIFIER_HOME'],
                         str(self.root / 'home/.cache/truth-core-verifier'))

    def test_check_reports_exact_workspace_head_and_pin(self):
        with patch.object(worker_env, 'git', return_value='fixture-head'), \
                patch.object(worker_env.subprocess, 'check_output') as version:
            report = worker_env.check_environment(self.root, self.env)
        version.assert_not_called()
        self.assertEqual(report, {'workspace': str(self.root), 'head': 'fixture-head',
                                  'toolchain': self.pin, 'verifier_home': str(self.cache)})

    def test_rejects_mismatched_exporter(self):
        (self.cache / 'lean4export/lean-toolchain').write_text('leanprover/lean4:v4.34.0\n')
        with self.assertRaisesRegex(ValueError, 'differs from repository'):
            worker_env.check_environment(self.root, self.env)

    def test_rejects_missing_exporter_pin(self):
        (self.cache / 'lean4export/lean-toolchain').unlink()
        with self.assertRaises(FileNotFoundError):
            worker_env.check_environment(self.root, self.env)

    def test_requires_all_four_executable_files(self):
        for name in worker_env.BINARIES:
            with self.subTest(name=name):
                path = self.cache / name
                path.chmod(0o600)
                with self.assertRaisesRegex(ValueError, 'missing executable'):
                    worker_env.check_environment(self.root, self.env)
                path.chmod(0o700)
        (self.cache / worker_env.BINARIES[0]).unlink()
        with self.assertRaisesRegex(ValueError, 'missing executable'):
            worker_env.check_environment(self.root, self.env)

    def test_optional_lean_version_matches_release(self):
        with patch.object(worker_env, 'git', return_value='fixture-head'), \
                patch.object(worker_env.subprocess, 'check_output',
                             return_value='Lean (version 4.35.0, fixture)\n') as version:
            worker_env.check_environment(self.root, self.env, lean_version=True)
        version.assert_called_once_with(['elan', 'run', self.pin, 'lean', '--version'],
                                         cwd=self.root, env=self.env, text=True, timeout=10)
        with patch.object(worker_env.subprocess, 'check_output',
                          return_value='Lean (version 4.34.0, fixture)\n'):
            with self.assertRaisesRegex(ValueError, 'does not match'):
                worker_env.check_environment(self.root, self.env, lean_version=True)

    def test_command_preserves_literal_arguments_cwd_environment_and_status(self):
        missing_cache = self.root / 'not bootstrapped'
        env = {**os.environ, **self.inherited, 'TRUTH_CORE_VERIFIER_HOME': str(missing_cache)}
        arguments = ['--check', 'a b', '$HOME; $(false)', '`false`', "quote'\"", 'line\nbreak']
        code = ('import json,os,sys; print(json.dumps(dict(args=sys.argv[1:], '
                'cwd=os.getcwd(), cache=os.environ["TRUTH_CORE_VERIFIER_HOME"], '
                'path=os.environ["PATH"]))); sys.exit(23)')
        result = subprocess.run([sys.executable, str(Path(worker_env.__file__).resolve()),
                                 '--', sys.executable, '-c', code, *arguments],
                                cwd=self.root, env=env, text=True, capture_output=True)
        self.assertEqual(result.returncode, 23, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report['args'], arguments)
        self.assertEqual(report['cwd'], str(self.root))
        self.assertEqual(report['cache'], str(missing_cache))
        self.assertEqual(report['path'], str(self.root / 'home/.elan/bin') + ':/fixture/bin')
        self.assertFalse(missing_cache.exists())  # No preflight, bootstrap or downloads.


class VerifierHomeScriptTests(unittest.TestCase):
    """#2176: the verifier scripts resolve the home as worker_env does."""

    def test_verify_result_honours_local_git_config(self):
        scripts = Path(__file__).resolve().parent
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / 'repo'
            (root / 'scripts').mkdir(parents=True)
            for name in ('verify-result.sh', 'worker_env.py'):
                (root / 'scripts' / name).write_bytes((scripts / name).read_bytes())
            (root / 'scripts/result_configs.py').write_text(
                'import pathlib, sys\npath = pathlib.Path(sys.argv[0]).parent / "config.json"\n'
                'path.write_text("{}")\nprint(path)\n')
            (root / 'scripts/corpus_records.py').write_text('def permitted_axioms_error(config):\n    return None\n')
            home = Path(directory) / 'configured verifier'
            subprocess.run(['git', 'init', '-q', str(root)], check=True)
            subprocess.run(['git', '-C', str(root), 'config', '--local', 'truthcore.verifierHome', str(home)],
                           check=True)
            env = {key: value for key, value in os.environ.items() if key != 'TRUTH_CORE_VERIFIER_HOME'}
            env['HOME'] = str(Path(directory) / 'home')
            printed = subprocess.run([sys.executable, str(root / 'scripts/worker_env.py'), '--verifier-home'],
                                     env=env, capture_output=True, text=True, check=True)
            self.assertEqual(printed.stdout.strip(), str(home))
            run = subprocess.run(['bash', str(root / 'scripts/verify-result.sh'), 'RESULT'],
                                 env=env, capture_output=True, text=True)
            self.assertEqual(run.returncode, 2, run.stderr)
            self.assertIn(f'missing verifier binary: {home}/rust-target', run.stderr)

    def test_scripts_share_the_resolution(self):
        scripts = Path(__file__).resolve().parent
        for name in ('verify-result.sh', 'verify-library.sh', 'bootstrap-verifier.sh'):
            text = (scripts / name).read_text()
            self.assertIn('WORK="$(python3 "$ROOT/scripts/worker_env.py" --verifier-home)"', text, name)
            self.assertNotIn('TRUTH_CORE_VERIFIER_HOME:-', text, name)


if __name__ == '__main__':
    unittest.main()
