#!/usr/bin/env python3
"""Gates for the TruthLogic library (docs/decisions/2026-12-10-03-truthlogic-library.md).

TruthLogic is a second `lean_lib` in `lakefile.toml`: the general logic modules, kept
in place under their `TruthCore.*` names and built, gated and reviewed like Mathlib.
Its member list (the `globs` of that `lean_lib`) is the single source of membership.

    python3 scripts/logic_library.py check    offline purity and tier gate (preflight, CI)
    python3 scripts/logic_library.py axioms   axiom tiers of the built declarations (needs
                                              `lake build TruthLogic`; CI and preflight)
    python3 scripts/logic_library.py list     print the member modules, one per line

`check` fails when
  * the lakefile does not declare TruthLogic after TruthCore with `roots = []` (Lake
    resolves a module to the last library that claims it; declared first, the build fails),
  * a member is missing, is a Results, Challenge or aggregator module, or is listed twice,
  * a member imports anything but Mathlib, Init, Std, Batteries or another member
    (purity: the library never imports case vocabulary, Results or Solutions),
  * a member of the Mathlib-free tier (`MATHLIB_FREE_TIER`) imports anything but Init,
    Std or another Mathlib-free member, so its import closure stays free of Mathlib.
    Results whose closure is Mathlib-free must stay zero-axiom (docs/axiom-policy.md);
    a Mathlib import there would let every dependent permit the classical three,
  * a member imports a test module (`TEST_MODULES`; tests import the library, never the
    other way round).

`axioms` elaborates a generated Lean file that imports every member and runs
`collectAxioms` on each constant the member module defines. A member whose import
closure has no Mathlib or Duper (the axiom policy's test, `imports_mathlib`) must be
axiom-free, since a result that uses it without Mathlib must stay zero-axiom; every
other member, and a test module, may use at most `propext`, `Classical.choice` and
`Quot.sound`. The equality lemmas Lean generates for constructors (`….injEq`, which use
`propext`) are exempt; a declaration that uses one still shows the axiom in its own audit.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tempfile
import tomllib
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = "TruthLogic"
HOST = "TruthCore"

# The Mathlib-free, zero-axiom tier. A member listed here may import only Init, Std and
# other members of this tier. Adding a module here is a tier decision (the decision record).
MATHLIB_FREE_TIER = (
    "TruthCore.Modal.FrameBoxCore",
    "TruthCore.Modal.Kripke",
    "TruthCore.Modal.Cube",
)

# Members that test the library: built and audited with it, imported by no member.
TEST_MODULES = ("TruthCore.Modal.Examples",)

# What any member may import besides other members.
EXTERNAL_ALLOWED = ("Mathlib", "Init", "Std", "Batteries")
# What a Mathlib-free member may import besides other Mathlib-free members.
TIER_ALLOWED = ("Init", "Std")
# Imports that make a closure "Mathlib" for the axiom policy (scripts/corpus_records.py).
MATHLIB_LIKE = ("Mathlib", "Duper")
# Member names the library never contains.
FORBIDDEN_MEMBER_PREFIXES = ("TruthCore.Results", "TruthCore.Imports")

CLASSICAL_AXIOMS = ("propext", "Classical.choice", "Quot.sound")

IMPORT_LINE = re.compile(r"^(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.*)$")


class LibraryError(Exception):
    pass


@dataclass(frozen=True)
class Library:
    members: tuple[str, ...]
    tier: tuple[str, ...]
    tests: tuple[str, ...] = ()


def module_file(root: Path, module: str) -> Path:
    return root / (module.replace(".", "/") + ".lean")


def under(module: str, prefixes: tuple[str, ...]) -> bool:
    return any(module == p or module.startswith(p + ".") for p in prefixes)


def header_imports(text: str) -> list[str]:
    """The modules a Lean file's header imports (`module`, `prelude` and comments skipped).

    The header ends at the first other command, so `import` inside a docstring or later
    text is never read."""
    imports: list[str] = []
    i, n = 0, len(text)
    while i < n:
        if text[i].isspace():
            i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j + 1
            continue
        if text.startswith("/-", i) and not text.startswith(("/--", "/-!"), i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            i = j
            continue
        end = text.find("\n", i)
        line = text[i : n if end < 0 else end].split("--", 1)[0].strip()
        if line in ("module", "prelude"):
            i = n if end < 0 else end + 1
            continue
        match = IMPORT_LINE.match(line)
        if not match:
            break
        imports.extend(match.group(1).split())
        i = n if end < 0 else end + 1
    return imports


def expand_glob(root: Path, glob: str) -> list[str]:
    """Lake glob syntax: `A.B` one module, `A.B.*` its submodules, `A.B.+` both."""
    if glob.endswith((".*", ".+")):
        base = glob[:-2]
        found = sorted(
            ".".join(p.relative_to(root).with_suffix("").parts)
            for p in (root / base.replace(".", "/")).rglob("*.lean")
        )
        return ([base] if glob.endswith(".+") else []) + found
    return [glob]


def load(root: Path = ROOT) -> Library:
    """Read the TruthLogic member list from `lakefile.toml` and validate its declaration."""
    try:
        config = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as exc:
        raise LibraryError(f"lakefile.toml: cannot read: {exc}") from exc
    libs = config.get("lean_lib", [])
    names = [lib.get("name") for lib in libs]
    if LIBRARY not in names:
        raise LibraryError(f"lakefile.toml declares no lean_lib {LIBRARY!r}")
    if HOST not in names or names.index(LIBRARY) < names.index(HOST):
        raise LibraryError(
            f"lakefile.toml must declare {LIBRARY!r} after {HOST!r}: Lake resolves a module "
            "to the last library that claims it"
        )
    lib = libs[names.index(LIBRARY)]
    if lib.get("roots") != []:
        raise LibraryError(f"lean_lib {LIBRARY!r} must set roots = [] and list its members in globs")
    globs = lib.get("globs")
    if not isinstance(globs, list) or not globs or not all(isinstance(g, str) for g in globs):
        raise LibraryError(f"lean_lib {LIBRARY!r} needs a non-empty list of module globs")
    members: list[str] = []
    for glob in globs:
        members.extend(expand_glob(root, glob))
    return Library(tuple(members), MATHLIB_FREE_TIER, TEST_MODULES)


def problems(root: Path, library: Library) -> list[str]:
    """Every purity and tier violation, as messages; empty when the library is clean."""
    errors: list[str] = []
    members = set(library.members)
    tier = set(library.tier)
    seen: set[str] = set()
    for module in library.members:
        if module in seen:
            errors.append(f"{module}: listed twice in the {LIBRARY} globs")
        seen.add(module)
    for module in library.tier:
        if module not in members:
            errors.append(f"{module}: in the Mathlib-free tier but not a {LIBRARY} member")
    for module in library.tests:
        if module not in members:
            errors.append(f"{module}: a test module but not a {LIBRARY} member")
        if module in tier:
            errors.append(f"{module}: a test module cannot be in the Mathlib-free tier")
    for module in sorted(members):
        if under(module, FORBIDDEN_MEMBER_PREFIXES):
            errors.append(f"{module}: Results, Solutions and aggregators are never {LIBRARY} members")
            continue
        path = module_file(root, module)
        if not path.is_file():
            errors.append(f"{module}: no file {path.relative_to(root)}")
            continue
        if path.name == "Challenge.lean":
            errors.append(f"{module}: a Challenge is never a {LIBRARY} member")
            continue
        for imported in header_imports(path.read_text(encoding="utf-8")):
            if imported in library.tests:
                errors.append(f"{module} imports the test module {imported}")
            elif module in tier:
                if imported not in tier and not under(imported, TIER_ALLOWED):
                    errors.append(
                        f"{module} imports {imported}: the Mathlib-free tier imports only "
                        f"{', '.join(TIER_ALLOWED)} and other Mathlib-free members "
                        f"({', '.join(library.tier)})"
                    )
            elif imported not in members and not under(imported, EXTERNAL_ALLOWED):
                errors.append(
                    f"{module} imports {imported}: {LIBRARY} members import only "
                    f"{', '.join(EXTERNAL_ALLOWED)} and other members"
                )
    return errors


def uses_mathlib(root: Path, module: str) -> bool:
    """Whether `module` imports Mathlib or Duper, directly or through local modules
    (the axiom policy's test, as `imports_mathlib` in scripts/corpus_records.py)."""
    seen: set[str] = set()
    pending = [module]
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        if under(current, MATHLIB_LIKE):
            return True
        path = module_file(root, current)
        if current.startswith(HOST) and path.is_file():
            pending.extend(header_imports(path.read_text(encoding="utf-8")))
    return False


def axiom_free_members(root: Path, library: Library) -> tuple[str, ...]:
    """The members that must be axiom-free: the Mathlib-free tier and every other
    non-test member whose closure has no Mathlib or Duper."""
    return tuple(
        m for m in library.members
        if m in library.tier or (m not in library.tests and not uses_mathlib(root, m))
    )


def axiom_audit_source(library: Library, axiom_free: tuple[str, ...]) -> str:
    """A Lean file that fails to elaborate when a member constant exceeds its axiom tier."""
    strict = set(axiom_free)
    imports = "".join(f"import {m}\n" for m in library.members)
    rows = ",\n    ".join(
        f"(`{m}, {'true' if m in strict else 'false'})" for m in library.members
    )
    allowed = ", ".join(f"`{a}" for a in CLASSICAL_AXIOMS)
    return f"""{imports}
open Lean Elab Command

/-! Generated by scripts/logic_library.py axioms: the {LIBRARY} axiom tiers. -/

run_cmd do
  let env ← getEnv
  let members : Array (Name × Bool) := #[
    {rows}]
  let classical : Array Name := #[{allowed}]
  let mut errors : Array MessageData := #[]
  for (m, axiomFree) in members do
    let some idx := env.getModuleIdx? m | throwError "{LIBRARY} member {{m}} is not imported"
    let mut count : Nat := 0
    for (c, _) in env.constants.map₁.toList do
      if env.getModuleIdxFor? c == some idx && c.getString! != "injEq" then
        count := count + 1
        let axioms ← liftCoreM <| collectAxioms c
        let bad := if axiomFree then axioms else axioms.filter (!classical.contains ·)
        unless bad.isEmpty do
          errors := errors.push m!"{{c}} ({{m}}) uses {{bad.toList}}"
    logInfo m!"{{m}}: {{count}} constants, {{if axiomFree then "axiom-free" else "classical three at most"}}"
  unless errors.isEmpty do
    throwError m!"{LIBRARY} axiom tier violations:\\n{{MessageData.joinSep errors.toList "\\n"}}"
"""


def run_axioms(root: Path, library: Library) -> int:
    (root / ".cache").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root / ".cache", prefix="logic-library-") as tmp:
        source = Path(tmp) / "LogicLibraryAxioms.lean"
        source.write_text(axiom_audit_source(library, axiom_free_members(root, library)),
                          encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(source)], cwd=root, text=True,
                                capture_output=True)
    output = (result.stdout + result.stderr).replace(str(source), "LogicLibraryAxioms.lean")
    print(output, end="")
    if result.returncode != 0:
        print(f"{LIBRARY} axiom audit FAILED", file=sys.stderr)
    return result.returncode


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=("check", "axioms", "list"))
    parser.add_argument("--root", type=Path, default=ROOT, help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    root = args.root.resolve()
    try:
        library = load(root)
    except LibraryError as exc:
        print(f"logic_library: {exc}", file=sys.stderr)
        return 1
    if args.command == "list":
        print("\n".join(library.members))
        return 0
    if args.command == "axioms":
        return run_axioms(root, library)
    errors = problems(root, library)
    for error in errors:
        print(error, file=sys.stderr)
    if errors:
        print(f"{LIBRARY} purity/tier gate FAILED ({len(errors)} problem(s))", file=sys.stderr)
        return 1
    print(
        f"{LIBRARY}: {len(library.members)} members import only "
        f"{', '.join(EXTERNAL_ALLOWED)} and each other; the Mathlib-free tier "
        f"({', '.join(library.tier)}) imports only {', '.join(TIER_ALLOWED)} and itself"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
