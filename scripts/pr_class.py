#!/usr/bin/env python3
"""Which review a pull request needs, read off its diff (AGENTS.md, "Which pull requests need the independent challenge").

    python3 scripts/pr_class.py --base <REV>            # print the class and the reasons
    python3 scripts/pr_class.py --base <REV> --pr <N>   # CI: also require the committed review

Classes:

- `meaning`: the diff touches what something means or how it is judged: a
  sense, definition, statement, relation, source claim, bridge, verdict, the
  method, the floor vocabulary, a research note, any other corpus file that
  is not generated, an existing Lean file, a new
  Lean file outside TruthCore/Results, a new Lean file under it that declares
  something other than a theorem, or an existing argument, result or
  Challenge. It needs the independent semantic challenge, committed as
  docs/reviews/pr-<N>.md in the same pull request; with `--pr` the check fails
  without that file.
- `consequence`: the diff only adds verified results over statements that
  already exist (new Solution and Challenge files that state theorems only,
  argument, inference and result records without a sense bridge, Comparator
  configurations, specs, attempts) and regenerates generated files. It may
  merge on green CI.
- `other`: anything else (tooling, pages, documentation of procedures). This
  check asks nothing of it.

The class is decided by paths, by three fields of new argument records and by
the declaration keywords of new result files. It is no finding that a
consequence pull request is useful, and none that a meaning pull request or
its review is sound.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# Any change under these is a change of meaning or of judgment.
MEANING = [
    (r"corpus/(definitions|disambiguations|lexicon)/", "a sense, definition or lexicon entry"),
    (r"corpus/statements/", "a statement"),
    (r"corpus/relations/", "a relation between records"),
    (r"corpus/(claims|passages|sources|candidates|models)/", "a source, claim, candidate or model record"),
    (r"corpus/[^/]*allowlist[^/]*\.json$", "an allowlist"),
    (r"corpus/floor-amendments\.json$", "an amendment of the floor vocabulary"),
    (r"TruthCore/Floor/", "the floor vocabulary"),
    (r"docs/investigation\.json$", "the board: questions, verdicts or the floor of meaning"),
    (r"docs/calibration\.json$", "the calibration set"),
    (r"docs/(method|roadmap)\.md$", "the method"),
    (r"docs/notes/", "a research note"),
]
# Additions under these are new consequences; a change to an existing file is not.
ADD_ONLY = [
    r"TruthCore/Results/.*\.lean$",
    r"results/",
    r"corpus/(arguments|inferences|results)/",
]
# These may be added or changed freely by a consequence pull request.
FREE = [
    r"corpus/attempts/",
    r"specs/",
    r"explorations/",
    r"TruthCore\.lean$",
    r"TruthCore/Imports/",
    r"corpus/(definition-status|sense-inclusions)\.json$",
    r"docs/handoff\.md$",
    r"docs/reviews/",
]
BRIDGE_FIELDS = ("sense_bridges", "sense_mixing_control", "superseded")
# A line of a new result file that declares something other than a theorem.
# It also matches such a word at the start of a line of a comment; that errs
# towards `meaning`.
DECLARES = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected|unsafe|partial)\s+)*"
    r"(def|structure|inductive|class|abbrev|opaque|axiom|instance)\b", re.M)


def matches(patterns, path: str) -> bool:
    return any(re.match(pattern, path) for pattern in patterns)


def classify(changes: list[tuple[str, str]], read=lambda path: None) -> tuple[str, list[str]]:
    """The class of a diff given as (status, path) pairs; `read` returns a changed file's text."""
    meaning: list[str] = []
    other: list[str] = []
    for status, path in changes:
        reason = next((why for pattern, why in MEANING if re.match(pattern, path)), None)
        if reason:
            meaning.append(f"{path}: {reason}")
        elif matches(ADD_ONLY, path):
            if status != "A":
                meaning.append(f"{path}: an existing argument, result, proof or Challenge is changed or removed")
            elif path.startswith("corpus/arguments/"):
                try:
                    record = json.loads(read(path) or "{}")
                except json.JSONDecodeError:
                    record = {}
                used = [field for field in BRIDGE_FIELDS if record.get(field)]
                if used:
                    meaning.append(f"{path}: the new argument sets {', '.join(used)}")
            elif path.endswith(".lean"):
                found = sorted({match.group(1) for match in DECLARES.finditer(read(path) or "")})
                if found:
                    meaning.append(f"{path}: the new result file declares more than theorems ({', '.join(found)})")
        elif matches(FREE, path):
            continue
        elif path.startswith("corpus/"):
            meaning.append(f"{path}: a corpus file of a kind this check does not list")
        elif re.match(r"TruthCore/.*\.lean$", path):
            meaning.append(f"{path}: a Lean file outside TruthCore/Results is {'added' if status == 'A' else 'changed or removed'}")
        else:
            other.append(path)
    if meaning:
        return "meaning", meaning
    if other:
        return "other", [f"{path}: not part of a result" for path in other]
    return "consequence", []


def diff(base: str) -> list[tuple[str, str]]:
    out = subprocess.run(["git", "diff", "--name-status", "--no-renames", base], cwd=ROOT,
                         capture_output=True, text=True, check=True).stdout
    untracked = subprocess.run(["git", "ls-files", "--others", "--exclude-standard"], cwd=ROOT,
                               capture_output=True, text=True, check=True).stdout
    changes = [tuple(line.split("\t", 1)) for line in out.splitlines() if line]
    return [(status[0], path) for status, path in changes] + [("A", path) for path in untracked.splitlines()]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--base", required=True, help="revision to compare the working tree with")
    parser.add_argument("--pr", type=int, help="the pull request number; a meaning pull request then needs docs/reviews/pr-<N>.md")
    args = parser.parse_args(argv)
    read = lambda path: (ROOT / path).read_text(encoding="utf-8") if (ROOT / path).is_file() else None
    kind, reasons = classify(diff(args.base), read)
    print(f"pull request class: {kind}")
    for reason in reasons[:40]:
        print(f"  {reason}")
    if len(reasons) > 40:
        print(f"  and {len(reasons) - 40} more")
    if kind == "meaning" and args.pr is not None:
        review = f"docs/reviews/pr-{args.pr}.md"
        if not (ROOT / review).is_file():
            print(f"fail: this pull request changes meaning or judgment and {review} is missing: "
                  "commit the independent semantic challenge before merge (AGENTS.md, Committed reviews)")
            return 1
        print(f"  the committed review {review} is present; whether it is sound is not checked here")
    return 0


if __name__ == "__main__":
    sys.exit(main())
