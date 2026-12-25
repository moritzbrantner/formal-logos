#!/usr/bin/env python3
"""Reuse a Comparator verification only for byte-identical inputs.

A ledger is a list of keys, one per line. A key is written only after verify-result.sh
accepted the result in this repository's CI, and it is the SHA-256 of everything that
verification read:

* the checker: the four verifier binaries as built (comparator, lean4export, landrun,
  NanoDa), `verifier/**`, every script on the verification path, the pins, and the actions
  that install the toolchain;
* the environment: `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` (which fix Lean,
  Mathlib and every other package), the architecture and the runner image's OS release;
* the result: its ID, its config path and the config's bytes;
* the source of the Challenge, the Solution and every `TruthCore` module either can reach.

A result without a complete key is never reused: when a reachable module does not exist or
reads files, processes or the environment while Lean elaborates it, or when a verifier binary
or an environment file is missing. An unknown or damaged ledger line matches nothing.

`plan` splits selected results into pending and reused ones, and always leaves a random sample
of a full selection pending, so that each such run still exercises the checker and re-verifies
reused results. `--fresh` reuses nothing. `merge` prints ledgers as one, newest first.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import random
import re
import sys
from pathlib import Path
from typing import Iterable

import affected_results
import result_configs
import worker_env

ROOT = Path(__file__).resolve().parent.parent
SCHEMA = "comparator-ledger-1"
ENVIRONMENT_FILES = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
CHECKER_DIRECTORIES = ("verifier", ".github/actions/lean-setup", ".github/actions/release-setup",
                       ".github/actions/verifier-setup")
KEY_RE = re.compile(r"[0-9a-f]{64}")
# Deliberately wider than affected_results.IMPORT_RE: any `import X` anywhere in the file, also
# in a comment or after `module` on one line. A module named without need only widens the key.
IMPORT_ANYWHERE_RE = re.compile(r"\bimport\s+(?:all\s+)?([\w.«»'!?]+)")
# What an elaboration needs to reach an input that no source digest covers (files, processes,
# environment, time, random numbers). Naming the IO namespace or a file type at all is enough.
UNTRACKED_INPUT_RE = re.compile(r"\b(?:IO|BaseIO|EIO|FilePath|include_str|include_bytes|extern|implemented_by)\b")
# One full selection keeps this many results pending even when all of them could be reused.
FULL_SAMPLE = 60
# Bounds the ledger to a few MB; a dropped key only means that a result is verified again.
MAX_KEYS = 40000


class NoKey(Exception):
    """The inputs of a verification cannot be listed completely."""


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def checker_files(root: Path) -> list[Path]:
    files = [root / name for name in (*affected_results.VERIFICATION_PATH_SCRIPTS, *ENVIRONMENT_FILES)]
    for directory in CHECKER_DIRECTORIES:
        found = [path for path in (root / directory).rglob("*") if path.is_file()
                 and not {"target", "__pycache__"} & set(path.relative_to(root).parts)]
        if not found:
            raise NoKey(f"no files under {directory}")
        files.extend(found)
    return sorted(files)


def checker_digest(root: Path, verifier_home: Path) -> str:
    """Digest of the checker and its environment; NoKey when any part is missing."""
    parts = [SCHEMA, platform.system(), platform.machine(), os.environ.get("ImageOS", "")]
    try:
        parts += [f"{path.relative_to(root).as_posix()} {digest(path.read_bytes())}" for path in checker_files(root)]
        parts += [f"{name} {digest((verifier_home / name).read_bytes())}" for name in worker_env.BINARIES]
    except OSError as exc:
        raise NoKey(f"checker input unreadable: {exc}") from exc
    return digest("\n".join(parts).encode())


class Sources:
    """Digests and imports of the TruthCore modules, read once each."""

    def __init__(self, root: Path):
        self.root = root
        self._modules: dict[str, tuple[str, tuple[str, ...]]] = {}

    def module(self, name: str) -> tuple[str, tuple[str, ...]]:
        if name not in self._modules:
            try:
                data = affected_results.module_path(self.root, name).read_bytes()
            except OSError as exc:
                raise NoKey(f"cannot read module {name}") from exc
            text = data.decode("utf-8")
            if UNTRACKED_INPUT_RE.search(text):
                raise NoKey(f"{name} may read untracked inputs while it is elaborated")
            named = {match.replace("«", "").replace("»", "").rstrip(".")
                     for match in IMPORT_ANYWHERE_RE.findall(text)}
            declared = affected_results.module_imports(self.root, name)
            imports = {module.replace("«", "").replace("»", "") for module in declared
                       if module.split(".")[0] == "TruthCore"}
            # Prose can name a module that does not exist; a real import of one fails the build.
            imports |= {module for module in named if module.split(".")[0] == "TruthCore"
                        and affected_results.module_path(self.root, module).is_file()}
            self._modules[name] = digest(data), tuple(sorted(imports))
        return self._modules[name]

    def closure(self, names: Iterable[str]) -> list[str]:
        seen: set[str] = set()
        stack = list(names)
        while stack:
            name = stack.pop()
            if name not in seen:
                seen.add(name)
                stack.extend(self.module(name)[1])
        return [f"{name} {self.module(name)[0]}" for name in sorted(seen)]


def result_keys(root: Path, result_ids: list[str], verifier_home: Path) -> dict[str, str]:
    """Map each result whose inputs can be listed completely to its key."""
    configs = result_configs.resolve_configs(root, result_ids)
    try:
        checker = checker_digest(root, verifier_home)
    except NoKey as exc:
        print(f"no verification can be reused or recorded: {exc}", file=sys.stderr)
        return {}
    sources = Sources(root)
    keys = {}
    for result_id, path in zip(result_ids, configs, strict=True):
        data = path.read_bytes()
        try:
            modules = sources.closure(affected_results.result_modules(json.loads(data)))
        except NoKey as exc:
            print(f"{result_id} is always verified afresh: {exc}", file=sys.stderr)
            continue
        keys[result_id] = digest("\n".join(
            (checker, result_id, path.relative_to(root).as_posix(), digest(data), *modules)).encode())
    return keys


def read_ledgers(paths: Iterable[Path]) -> list[str]:
    """Every well-formed key of the files (or of the files under the directories), first seen first."""
    keys: dict[str, None] = {}
    for path in paths:
        for file in sorted(path.rglob("*")) if path.is_dir() else [path]:
            if file.is_file():
                for line in file.read_text(encoding="utf-8", errors="replace").splitlines():
                    if KEY_RE.fullmatch(line):
                        keys.setdefault(line)
    return list(keys)


def split(result_ids: list[str], keys: dict[str, str], ledger: set[str], sample: int,
          rng: random.Random) -> tuple[list[str], list[str]]:
    """Return (pending, reused); at least `sample` results are pending when that many exist."""
    reused = [r for r in result_ids if keys.get(r) in ledger]
    missing = sample - (len(result_ids) - len(reused))
    if missing > 0:
        again = set(rng.sample(reused, min(missing, len(reused))))
        reused = [r for r in reused if r not in again]
    kept = set(reused)
    return [r for r in result_ids if r not in kept], reused


def command_plan(args: argparse.Namespace) -> int:
    root = Path(args.root)
    ids = [line.strip() for line in Path(args.results_file).read_text().splitlines() if line.strip()]
    keys = {} if args.fresh else result_keys(root, ids, worker_env_home(root))
    ledger = set() if args.fresh else set(read_ledgers(map(Path, args.ledger)))
    full = args.mode == "full"
    pending, reused = split(ids, keys, ledger, FULL_SAMPLE if full else 0, random.Random())
    shards = affected_results.shard_count(root, pending)
    Path(args.pending).write_text("".join(f"{r}\n" for r in pending), encoding="utf-8")
    Path(args.reused).write_text("".join(f"{keys[r]}\n" for r in reused), encoding="utf-8")
    line = (f"{len(ids)} selected results: {len(pending)} to verify in {shards} shard(s), "
            f"{len(reused)} already verified with identical inputs")
    print(line)
    affected_results.write_github_output({"pending": str(len(pending)), "reused": str(len(reused)),
                                          "shards": json.dumps(list(range(shards))), "shard_count": str(shards)})
    if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(summary, "a", encoding="utf-8") as handle:
            handle.write(f"### Comparator reuse\n\n{line}.\n")
    return 0


def worker_env_home(root: Path) -> Path:
    return Path(worker_env.environment(root, os.environ)["TRUTH_CORE_VERIFIER_HOME"])


def command_merge(args: argparse.Namespace) -> int:
    for key in read_ledgers(map(Path, args.ledgers))[:MAX_KEYS]:
        print(key)
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", default=str(ROOT))
    sub = parser.add_subparsers(dest="command", required=True)
    plan = sub.add_parser("plan", help="split selected results into pending and reused ones")
    plan.add_argument("--results-file", required=True)
    plan.add_argument("--mode", choices=("full", "subset"), required=True)
    plan.add_argument("--ledger", action="append", default=[], help="ledger file or directory (repeatable)")
    plan.add_argument("--fresh", action="store_true", help="reuse nothing")
    plan.add_argument("--pending", required=True, help="write the result IDs to verify here")
    plan.add_argument("--reused", required=True, help="write the reused keys here")
    plan.set_defaults(func=command_plan)
    merge = sub.add_parser("merge", help="print the keys of several ledgers, the first ones first")
    merge.add_argument("ledgers", nargs="+")
    merge.set_defaults(func=command_merge)
    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
