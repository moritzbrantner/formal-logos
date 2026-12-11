#!/usr/bin/env python3
"""Ratchet for the label clean-up list (issue #1233, section C).

docs/notes/label-cleanup.json lists the labels the uuid migration made
mechanically and with a compromise (truncated, numbered duplicate, id words,
route from the old id, or a term without its sense tag). The list may only
shrink:

    python3 scripts/label_cleanup.py check --base <REV>   # CI: no entry added
    python3 scripts/label_cleanup.py passing              # entries to remove
    python3 scripts/label_cleanup.py prune                # remove them, regenerate the .md

An entry passes once its record's label was rewritten (it differs from the
recorded mechanical label) and the label has no untagged linked-sense term, or
once the record is gone. `truth check` warns about each passing entry so it
is removed; its `untagged-sense` entries are the allowlist of the sense-tag rule.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from corpus_ids import SenseIndex, iter_records  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
CLEANUP = "docs/notes/label-cleanup.json"
CLEANUP_MD = "docs/notes/label-cleanup.md"


def load(root: Path = ROOT) -> list[dict[str, Any]]:
    path = root / CLEANUP
    return json.loads(path.read_text(encoding="utf-8")) if path.is_file() else []


def passing(root: Path = ROOT, entries: list[dict[str, Any]] | None = None) -> list[tuple[dict[str, Any], str]]:
    """(entry, reason) for every entry that no longer needs to be listed."""
    entries = load(root) if entries is None else entries
    records: dict[str, tuple[str, dict[str, Any]]] = {}
    by_kind: dict[str, dict[str, dict[str, Any]]] = {}
    for kind, _, record in iter_records(root):
        if isinstance(record.get("id"), str):
            records[record["id"]] = (kind, record)
            by_kind.setdefault(kind, {})[record["id"]] = record
    senses = SenseIndex(by_kind.get("definition", {}), by_kind.get("disambiguation", {}),
                        by_kind.get("statement", {}), by_kind.get("argument", {}))
    out = []
    for entry in entries:
        found = records.get(entry["id"])
        if found is None:
            out.append((entry, "the record no longer exists"))
            continue
        kind, record = found
        label = record.get("label", "")
        untagged = senses.untagged(kind, label, record)
        rewritten = label != entry.get("label")
        only_sense = set(entry.get("flags", [])) <= {"untagged-sense"}
        if not untagged and (rewritten or only_sense):
            out.append((entry, "label rewritten" if rewritten else "sense tags complete"))
    return out


def base_entries(base: str, root: Path = ROOT) -> list[dict[str, Any]] | None:
    completed = subprocess.run(["git", "-C", str(root), "show", f"{base}:{CLEANUP}"],
                               capture_output=True, text=True)
    if completed.returncode != 0:
        return None
    return json.loads(completed.stdout)


def added_entries(base: str, root: Path = ROOT) -> list[dict[str, Any]]:
    """Entries present now but not at `base` (none when base predates the list)."""
    before = base_entries(base, root)
    if before is None:
        return []
    known = {(entry["id"], tuple(entry.get("flags", []))) for entry in before}
    old_flags = {entry["id"]: set(entry.get("flags", [])) for entry in before}
    return [entry for entry in load(root)
            if (entry["id"], tuple(entry.get("flags", []))) not in known
            and not set(entry.get("flags", [])) <= old_flags.get(entry["id"], set())]


CLEANUP_FLAGS = {
    "truncated": "the prose was cut to fit the 100-character limit",
    "duplicate": "numbered to stay unique within its kind",
    "ids-replaced": "readable-id tokens in the prose were replaced by their words",
    "from-legacy-id": "part of the label (an argument's route, or a fallback) came from the old id",
    "fallback": "no prose to derive a label from",
    "untagged-sense": "a term with several linked senses (or an undeterminable sense) is untagged",
}


def cleanup_markdown(entries: list[dict[str, Any]], generated: int | None) -> str:
    from collections import Counter
    flags = Counter(flag for entry in entries for flag in entry["flags"])
    kinds = Counter(entry["kind"] for entry in entries if entry["flags"])
    lines = [
        "# Label clean-up (uuid migration)",
        "",
        "The uuid migration (`scripts/migrate_uuid.py`, docs/notes/uuid-migration.md) derived a",
        "display label for every record from its prose. Labels are mechanical: each was made by",
        "`scripts/uuid_labels.py`, not written by a person. This list names the labels whose",
        "derivation needed a compromise, so they can be fixed in follow-ups. The machine-readable",
        "list is `docs/notes/label-cleanup.json` (`kind`, `id`, `legacy_id`, `label`, `flags`).",
        "",
        "`truth check` treats its `untagged-sense` entries as the allowlist for the sense-tag",
        "rule: they are warnings, while a new record with an untagged linked-sense term is an error.",
        "Editing a label is safe: ids never change, and the label only has to stay unique within",
        "its kind, free of id-like text and at most 100 characters. The list may only shrink",
        "(#1233): CI runs `python3 scripts/label_cleanup.py check --base <base>`. After fixing",
        "labels, `python3 scripts/label_cleanup.py prune` removes the entries that now pass.",
        "",
        (f"Labels generated in the migration: {generated}; flagged: {len(entries)}." if generated is not None
         else f"Flagged labels remaining: {len(entries)}."),
        "",
        "| flag | count | meaning |",
        "| --- | ---: | --- |",
    ]
    for flag, meaning in CLEANUP_FLAGS.items():
        lines.append(f"| `{flag}` | {flags.get(flag, 0)} | {meaning} |")
    lines += ["", "Flagged labels per kind:", ""]
    for kind, count in sorted(kinds.items()):
        lines.append(f"- {kind}: {count}")
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    check = sub.add_parser("check", help="fail if an entry was added since BASE")
    check.add_argument("--base", required=True)
    sub.add_parser("passing", help="list entries that pass and should be removed")
    sub.add_parser("prune", help="remove passing entries and regenerate docs/notes/label-cleanup.md")
    args = parser.parse_args(argv)
    if args.command == "prune":
        done = {entry["id"] for entry, _ in passing()}
        kept = [entry for entry in load() if entry["id"] not in done]
        (ROOT / CLEANUP).write_text(json.dumps(kept, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
        (ROOT / CLEANUP_MD).write_text(cleanup_markdown(kept, None), encoding="utf-8")
        print(f"removed {len(done)} passing entries; {len(kept)} remain")
        return 0
    if args.command == "passing":
        for entry, reason in passing():
            print(f"{entry['kind']} {entry['id']} ({reason}): remove from {CLEANUP}")
        return 0
    added = added_entries(args.base)
    for entry in added:
        print(f"label clean-up list grew: {entry['kind']} {entry['id']} {entry.get('label')!r} "
              f"{entry.get('flags')}; fix the label instead of listing it")
    done = passing()
    for entry, reason in done:
        print(f"note: {entry['kind']} {entry['id']} passes ({reason}); remove it from {CLEANUP}")
    print(f"label clean-up list: {len(load())} entries; {len(added)} added since {args.base}; "
          f"{len(done)} passing")
    return 1 if added else 0


if __name__ == "__main__":
    raise SystemExit(main())
