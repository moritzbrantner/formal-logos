#!/usr/bin/env python3
"""Freeze of the floor vocabulary (docs/corpus-model.md, "Freeze of the floor vocabulary").

What the base revision declares under TruthCore/Floor, and what its records say
about those declarations, may not change or disappear unless the change is
listed in corpus/floor-amendments.json. Additions are free.

    python3 scripts/floor_freeze.py check --base <REV>   # CI and preflight
    python3 scripts/floor_freeze.py list                 # the frozen entries of the working tree

Frozen entries:

- `lean:<name>`: every declaration in a Lean file under TruthCore/Floor (at any
  depth) that is not a theorem (structure, def, abbrev, inductive, class, instance, opaque, axiom),
  as source text with its doc comment and attributes, after the `variable`,
  `universe` and `set_option` lines above it in the file. A structure is one
  entry, so a new field is a change.
- `definition:<uuid>` and `statement:<uuid>`: every definition or statement
  record whose `lean_declaration` is under `TruthCore.Floor.`, by the fields in
  RECORD_FIELDS. Other fields (notes, links, connection plans) stay free.

An amendment is appended, never edited or removed:

    {"target": "lean:TruthCore.Floor.Contingent", "from": "<sha256>", "to": "<sha256 or null>",
     "date": "2026-12-15", "reason": "...", "review": "docs/reviews/pr-NNNN.md"}

`to` is null for a removal. `review` names the committed review of the PR that
makes the change. The check fails on a changed entry without a new amendment,
and on a new amendment that matches no change.

The comparison is of text. It does not see a change of meaning that comes from
outside TruthCore/Floor (an older module an adapter fills from, an `open` line,
Mathlib), and a passing check says nothing about whether a declaration means
what its doc comment says.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Callable

ROOT = Path(__file__).resolve().parents[1]
FLOOR_DIR = "TruthCore/Floor"
FLOOR_PREFIX = "TruthCore.Floor."
AMENDMENTS = "corpus/floor-amendments.json"
RECORD_DIRS = {"definition": "corpus/definitions", "statement": "corpus/statements"}
RECORD_FIELDS = {
    "definition": ("label", "term", "definition", "basis", "lean_declaration"),
    "statement": ("label", "paraphrase", "lean_declaration"),
}
AMENDMENT_KEYS = {"target", "from", "to", "date", "reason", "review"}

ATTRIBUTES = r"(?:@\[[^\]]*\]\s*)*"
MODIFIERS = r"(?:(?:private|protected|noncomputable|public|unsafe|partial|nonrec|meta)\s+)*"
FROZEN_KINDS = ("structure", "def", "abbrev", "inductive", "class", "instance", "opaque", "axiom")
FREE_KINDS = ("theorem", "lemma", "example")
DECLARATION = re.compile(
    rf"^{ATTRIBUTES}{MODIFIERS}(?:class\s+)?({'|'.join(FROZEN_KINDS + FREE_KINDS)})\b\s*(.*)$")
CONTEXT = re.compile(rf"^{ATTRIBUTES}{MODIFIERS}(variable|universe|set_option)\b")
SCOPE = re.compile(rf"^{ATTRIBUTES}{MODIFIERS}(namespace|section|end)\b\s*(\S*)")
OTHER_COMMAND = re.compile(rf"^{ATTRIBUTES}{MODIFIERS}(module|import|open|export|attribute|mutual)\b")
ATTRIBUTE_ONLY = re.compile(r"^(?:@\[[^\]]*\]\s*)+$")
CONTINUATION = ("|", "where", "deriving", "termination_by", "decreasing_by", ")", "}", "]", "⟩", ":=")
NAME = re.compile(r"^[^\s:({\[⦃]+")


class FreezeError(Exception):
    """The floor files cannot be read as expected; the check fails closed."""


def sha(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def clean(lines: list[str]) -> str:
    out = [line.rstrip() for line in lines]
    while out and not out[-1]:
        out.pop()
    return "\n".join(out)


def lean_entries(path: str, source: str) -> dict[str, str]:
    """`lean:<name>` -> digest for every frozen declaration of one Lean file."""
    entries: dict[str, str] = {}
    scopes: list[tuple[str, str]] = []
    context: list[str] = []
    pending: list[str] = []          # doc comment and attribute lines waiting for their declaration
    block: list[str] | None = None   # lines of the open declaration or context command
    block_key: str | None = None     # None for a free declaration, "" for a context command
    depth = 0                        # nesting of block comments
    doc_open = False                 # the open block comment is a doc comment

    def close() -> None:
        nonlocal block, block_key
        if block is None:
            return
        text = clean(block)
        if block_key == "":
            context.append(text)
        elif block_key is not None:
            if block_key in entries:
                raise FreezeError(f"{path}: {block_key} is declared twice")
            entries[block_key] = sha("\n".join(context) + "\n---\n" + text)
        block, block_key = None, None

    for number, line in enumerate(source.splitlines(), 1):
        was_in_comment = depth > 0
        top = not was_in_comment and line[:1] not in ("", " ", "\t")
        starts_doc = top and line.startswith("/--")
        starts_comment = top and (line.startswith("/-") or line.startswith("--"))
        if not line.lstrip().startswith("--") or was_in_comment:
            for token in re.findall(r"/-|-/", line):
                depth += 1 if token == "/-" else -1
            if depth < 0:
                raise FreezeError(f"{path}:{number}: comment closed that was not opened")
        if was_in_comment:
            (pending if doc_open else []).append(line) if block is None else block.append(line)
            if depth == 0:
                doc_open = False
            continue
        if not top:
            if block is not None:
                block.append(line)
            elif line.strip() and pending:
                raise FreezeError(f"{path}:{number}: indented line after a doc comment, before a declaration")
            continue
        if starts_comment:
            close()
            pending = [line] if starts_doc else []
            doc_open = starts_doc and depth > 0
            continue
        if ATTRIBUTE_ONLY.match(line):
            close()
            pending.append(line)
            continue
        declaration = DECLARATION.match(line)
        if declaration:
            close()
            kind, rest = declaration.group(1), declaration.group(2)
            name = NAME.match(rest)
            label = name.group(0) if name else f"{kind} {rest.strip()}"
            if label.startswith("_root_."):
                full = label[len("_root_."):]
            else:
                full = ".".join([s[1] for s in scopes if s[0] == "namespace"] + [label])
            block = pending + [line]
            block_key = f"lean:{full}" if kind in FROZEN_KINDS else None
            pending = []
            continue
        if CONTEXT.match(line):
            close()
            block, block_key, pending = pending + [line], "", []
            continue
        scope = SCOPE.match(line)
        if scope:
            close()
            pending = []
            if scope.group(1) == "end":
                if not scopes:
                    raise FreezeError(f"{path}:{number}: `end` without an open namespace or section")
                scopes.pop()
            else:
                scopes.append((scope.group(1), scope.group(2)))
            continue
        if OTHER_COMMAND.match(line):
            close()
            pending = []
            continue
        if block is not None and block_key != "" and line.startswith(CONTINUATION):
            block.append(line)
            continue
        raise FreezeError(
            f"{path}:{number}: top-level line the freeze check does not know: {line.strip()[:60]!r}. "
            "Teach scripts/floor_freeze.py the construct; do not work around it.")
    if depth:
        raise FreezeError(f"{path}: a block comment is not closed")
    close()
    return entries


def record_entry(kind: str, record: dict) -> tuple[str, str] | None:
    declaration = record.get("lean_declaration")
    if not isinstance(declaration, str) or not declaration.startswith(FLOOR_PREFIX):
        return None
    frozen = {field: record.get(field) for field in RECORD_FIELDS[kind]}
    return f"{kind}:{record.get('id')}", sha(json.dumps(frozen, sort_keys=True, ensure_ascii=False))


class Tree:
    """Read access to the working tree, or to one revision through git."""

    def __init__(self, root: Path, rev: str | None = None):
        self.root, self.rev = root, rev

    def _git(self, *args: str, ok: tuple[int, ...] = (0,)) -> str:
        done = subprocess.run(["git", *args], cwd=self.root, capture_output=True, text=True)
        if done.returncode not in ok:
            raise FreezeError(f"git {' '.join(args)}: {done.stderr.strip()}")
        return done.stdout

    def files(self, directory: str, suffix: str) -> list[str]:
        """Files below the directory, at any depth."""
        if self.rev is None:
            base = self.root / directory
            return sorted(str(p.relative_to(self.root)) for p in base.rglob(f"*{suffix}")) if base.is_dir() else []
        listed = self._git("ls-tree", "-r", "--name-only", f"{self.rev}", f"{directory}/").splitlines()
        return sorted(name for name in listed if name.endswith(suffix))

    def mentioning(self, directory: str, needle: str) -> list[str]:
        """Files of the directory that contain the needle."""
        if self.rev is None:
            return [name for name in self.files(directory, ".json")
                    if needle in (self.root / name).read_text(encoding="utf-8")]
        out = self._git("grep", "-l", "-F", needle, self.rev, "--", directory, ok=(0, 1))
        return sorted(line.split(":", 1)[1] for line in out.splitlines())

    def read(self, path: str) -> str | None:
        if self.rev is None:
            target = self.root / path
            return target.read_text(encoding="utf-8") if target.is_file() else None
        done = subprocess.run(["git", "show", f"{self.rev}:{path}"], cwd=self.root, capture_output=True, text=True)
        return done.stdout if done.returncode == 0 else None

    def exists(self, path: str) -> bool:
        return self.read(path) is not None


def frozen_entries(tree: Tree) -> dict[str, str]:
    entries: dict[str, str] = {}
    for path in tree.files(FLOOR_DIR, ".lean"):
        for key, digest in lean_entries(path, tree.read(path) or "").items():
            if key in entries:
                raise FreezeError(f"{path}: {key} is declared in two files")
            entries[key] = digest
    for kind, directory in RECORD_DIRS.items():
        for path in tree.mentioning(directory, FLOOR_PREFIX):
            try:
                record = json.loads(tree.read(path) or "")
            except json.JSONDecodeError as error:
                raise FreezeError(f"{path}: not JSON ({error})") from error
            entry = record_entry(kind, record) if isinstance(record, dict) else None
            if entry:
                entries[entry[0]] = entry[1]
    return entries


def amendments(tree: Tree) -> list[dict]:
    text = tree.read(AMENDMENTS)
    if text is None:
        return []
    try:
        data = json.loads(text)
    except json.JSONDecodeError as error:
        raise FreezeError(f"{AMENDMENTS}: not JSON ({error})") from error
    if not isinstance(data, list) or not all(isinstance(item, dict) for item in data):
        raise FreezeError(f"{AMENDMENTS}: expected a list of objects")
    return data


def check(root: Path, base: str, out: Callable[[str], None] = print) -> bool:
    """True when nothing frozen at the base changed without a new amendment."""
    old_tree, new_tree = Tree(root, base), Tree(root)
    old, new = frozen_entries(old_tree), frozen_entries(new_tree)
    old_amendments, new_amendments = amendments(old_tree), amendments(new_tree)
    problems: list[str] = []

    if new_amendments[:len(old_amendments)] != old_amendments:
        problems.append(f"{AMENDMENTS}: an earlier amendment was edited, reordered or removed; the list only grows")
    added = new_amendments[len(old_amendments):]
    by_change: dict[tuple, dict] = {}
    for item in added:
        target = item.get("target")
        where = f"{AMENDMENTS}: amendment of {target}"
        if set(item) != AMENDMENT_KEYS:
            problems.append(f"{where}: needs exactly the keys {', '.join(sorted(AMENDMENT_KEYS))}")
            continue
        if not (isinstance(item["reason"], str) and item["reason"].strip()):
            problems.append(f"{where}: `reason` is empty")
        if not (isinstance(item["date"], str) and re.fullmatch(r"\d{4}-\d{2}-\d{2}", item["date"])):
            problems.append(f"{where}: `date` is not YYYY-MM-DD")
        review = item["review"]
        if not (isinstance(review, str) and re.fullmatch(r"docs/reviews/pr-\d+\.md", review)):
            problems.append(f"{where}: `review` must name a file docs/reviews/pr-NNNN.md")
        elif not new_tree.exists(review):
            problems.append(f"{where}: the review file {review} does not exist")
        by_change[(target, item["from"], item["to"])] = item

    changes = [(key, digest, new.get(key)) for key, digest in sorted(old.items()) if new.get(key) != digest]
    for change in changes:
        if by_change.pop(change, None) is None:
            key, before, after = change
            what = "was removed" if after is None else "changed"
            template = {"target": key, "from": before, "to": after, "date": "YYYY-MM-DD",
                        "reason": "why the frozen entry had to change", "review": "docs/reviews/pr-NNNN.md"}
            problems.append(f"{key} {what} since {base} and no new amendment lists it. If the change is "
                            f"intended, append to {AMENDMENTS}:\n    {json.dumps(template, ensure_ascii=False)}")
    for target, before, after in by_change:
        problems.append(f"{AMENDMENTS}: the new amendment of {target} matches no change since {base}")

    for problem in problems:
        out(f"fail: floor freeze: {problem}")
    out(f"floor freeze: {len(old)} entries frozen at the base, {len(new) - len(set(old) & set(new))} new, "
        f"{len(changes)} changed or removed, {len(added)} new amendment(s)")
    return not problems


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="command", required=True)
    checker = sub.add_parser("check", help="fail when a frozen entry changed without an amendment")
    checker.add_argument("--base", required=True, help="revision to compare the working tree with")
    sub.add_parser("list", help="print the frozen entries of the working tree with their digests")
    args = parser.parse_args(argv)
    try:
        if args.command == "list":
            for key, digest in sorted(frozen_entries(Tree(ROOT)).items()):
                print(f"{digest}  {key}")
            return 0
        return 0 if check(ROOT, args.base) else 1
    except FreezeError as error:
        print(f"fail: floor freeze: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
