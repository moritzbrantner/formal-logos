#!/usr/bin/env python3
"""Batch certification helper: one TOML spec -> all corpus records, and a frozen
Challenge generated from a Solution module (owner decision 2026-11-07).

    python3 scripts/argument_batch.py records SPEC.toml [--write] [--fix]
    python3 scripts/argument_batch.py records --check SPEC.toml...
    python3 scripts/argument_batch.py challenge SOLUTION.lean [THEOREM...] [--spec SPEC.toml] [--write]
    python3 scripts/argument_batch.py map MAP.toml [--mermaid]

`map` checks an exploration map (explorations/*.toml): the whole argument DAG
proposed for a target in one pass. Nodes are existing statement IDs or new
candidates (`new = true` with `text`); edges name premises, a conclusion, a kind
(`derivation`, `source`, `bridge`, `rival`) and a status (`mapped`,
`certified`, `rejected`). It reports unknown IDs, new nodes, and which edges are
already certified by an existing argument with the same conclusion.

`map --allow-materialized-nodes` validates committed designs after generation:
`new = true` may describe a statement that now exists, and edge handles may
use any unambiguous alias of a declared statement. It never creates records.

Identity (owner decision 2026-11-07): ids are opaque uuids. A spec names
records by handle: a uuid, or the legacy id (`STMT-…`) or label of an existing
record. A handle that names no record makes a new one with a uuid4 id and the
label `label = "..."` (default: the handle, which must then be a plain name
with no id-like text); a rerun finds it again by that label. New files are
`corpus/<kind>/<uuid>.json` and `results/<uuid>/comparator.json`. Existing
specs and exploration maps keep their legacy handles, which resolve.

`records` writes statements, inferences, arguments, results, comparator configs
and relations named by the spec. Missing `definition_ids` / `disambiguation_ids`
of an argument default to the union of those of its premises and conclusion
(existing corpus statements or statements of the same spec). It refuses to
overwrite an existing record with a different body. `--fix` then runs
`truth check` and adds every disambiguation the check reports as missing
from a spec argument, until the check passes or no such error remains.

`records --check` writes nothing and fails when regenerating any given spec
would change a file (CI runs it over `specs/*.toml`, #1484). A committed spec
is the source of its records: carry a later edit of a generated record into
the spec (pin uuid handles, `definitions`, `transcription`, `description`,
`comparator_theorems`, ...) rather than editing the JSON alone. The spec owns
an argument's `sense_bridges`, `senses` (`term_senses`), `definitions`,
`strong_version_needed`, `weakening`, `commitment_statement_ids` and
`sense_mixing_control`: an omitted key means none, so a value the record
carries beyond the spec fails `--check` and `--write` removes it (#2291).
An argument's `disambiguation_ids` stay record-owned once it exists, since
`--fix` adds them there; ids its spec lists in `disambiguations` are added to
them, never removed (#2308). A result is
found by its argument and theorem before its handle or label, and records that
differ only in JSON spelling (e.g. `\\u` escapes) count as unchanged.

`challenge` turns a Solution module into the ordinary (non-module) Challenge
file next to it: `public import` becomes `import`, `module` and
`@[expose] public section` are dropped, `open` lines and the namespace are kept,
only the named theorems are kept, and each keeps its exact signature with the
proof replaced by `sorry`. A name is the one written after `theorem` (every
declaration so written is kept) or a name qualified by enclosing namespaces,
fully or relative to an outer one, which selects that declaration only. Every other declaration of the Solution (helper
lemmas, sections, controls proofs not named) is omitted, with its doc comment.
`--spec` also keeps every `theorem` and `comparator_theorems` companion of the
spec, each resolved below `batch.results` as its Comparator config names it;
without it, a committed spec for the Solution that names a theorem left
out draws a warning (#2176).

The spec format:

    [batch]
    vocab = "TruthCore.Causality.Foo"           # prefix for relative `lean` names
    results = "TruthCore.Results.Causality.Foo"  # Challenge/Solution module prefix
    definitions = []                             # added to every argument
    disambiguations = []

    [[statement]]
    id = "..."                   # handle: uuid, legacy id or label; new: any handle
    label = "Act is PRIOR_1 to potency"   # required for a new record unless the handle is the label
    lean = "FooReading"          # relative to batch.vocab unless it starts with TruthCore.
    paraphrase = "..."
    definitions = ["DEF-..."]
    disambiguations = ["DISAMB-..."]
    # (optional) a statement outside the root's component records its plan
    # (docs/corpus-model.md, "Connection plans"; `truth connectivity --base`):
    [statement.connection_plan]
    target_statement_id = "STMT-..."   # statement handle, written as its uuid
    missing_bridge = "..."
    blocker = "..."

    [[argument]]
    id = "..."
    label = "Act is PRIOR_1 to potency, from the priority fork"
    theorem = "fooFromBar"       # in batch.results
    premises = ["STMT-..."]
    conclusion = "STMT-..."
    rule = "..."
    meaning = "..."              # also the result description, unless
    description = "..."          # (optional) gives the result its own
    comparator_theorems = []     # (optional) further theorems its Comparator config checks
    senses = {PRIOR = "PRIOR_1"} # term_senses: one sense per disambiguated term
                                 # (TERM_n label or sense uuid; written as uuids)

    # An argument that works with several senses of a term becomes one
    # argument per sense (owner direction 2026-11-07). Each case has its own
    # sense-specific statements and Lean theorem; the generator gives every
    # case a fresh uuid4 argument/result id with a human `label`, and reuses
    # it on later runs (matched by label and term_senses).
    [[argument]]
    label = "Act is prior from incorruptible facts"
    for_each_sense = {term = "PRIOR", senses = ["PRIOR_1", "PRIOR_3"]}
    rule = "..."
    meaning = "..."
    [argument.cases.PRIOR_1]
    theorem = "actPriorSimply"
    premises = ["STMT-..."]
    conclusion = "STMT-..."
    [argument.cases.PRIOR_3]
    theorem = "actPriorInSubstance"
    premises = ["STMT-..."]
    conclusion = "STMT-..."

    [[relation]]
    id = "..."
    label = "..."
    subject_kind = "argument"
    subject_id = "FOO-FROM-BAR"
    predicate = "refutes"
    object_kind = "statement"
    object_id = "STMT-..."
    note = "..."
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tomllib
import uuid
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from corpus_ids import Aliases, AmbiguousId, idlike_text, new_uuid  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "corpus"
UUID4 = re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}")


# Argument fields a spec argument owns (#2291). Regeneration writes what the
# spec states: an omitted key means none (no bridges, no term senses, ...)
# and is never kept from an earlier record.
SPEC_ARGUMENT_FIELDS = ("term_senses", "definition_ids", "strong_version_needed", "weakening",
                        "commitment_statement_ids", "sense_mixing_control", "sense_bridges")

# Corpus reads shared across specs by `records --check`, which writes nothing.
READ_CACHE: dict | None = None


def load_ids(kind: str) -> dict[str, tuple[Path, dict]]:
    if READ_CACHE is not None:
        if kind not in READ_CACHE:
            READ_CACHE[kind] = _load_ids(kind)
        return READ_CACHE[kind]
    return _load_ids(kind)


def _load_ids(kind: str) -> dict[str, tuple[Path, dict]]:
    out = {}
    for path in sorted((CORPUS / kind).glob("*.json")):
        record = json.loads(path.read_text())
        out[record["id"]] = (path, record)
    return out


def dump(path: Path, record: dict, write: bool, planned: list[str]) -> None:
    text = json.dumps(record, indent=2, ensure_ascii=False) + "\n"
    if path.exists():
        existing = json.loads(path.read_text())
        # The same content in another JSON spelling (e.g. \u escapes) is no change.
        if existing == record:
            return
        if existing.get("id") != record.get("id"):
            raise SystemExit(f"refusing to overwrite {path}: it holds {existing.get('id')}")
    planned.append(str(path.relative_to(ROOT)))
    if write:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


def sense_table() -> dict[str, dict[str, str]]:
    """term_label -> {label or uuid: uuid} from the disambiguations' active senses.

    A retired entry (#1376) keeps its uuid and label reserved but is no longer
    a sense of the term, so a spec cannot name it."""
    table: dict[str, dict[str, str]] = {}
    for _, (_, record) in load_ids("disambiguations").items():
        for sense in record.get("senses", []):
            if "retired" in sense:
                continue
            entry = table.setdefault(record["term_label"], {})
            entry[sense["label"]] = sense["id"]
            entry[sense["id"]] = sense["id"]
    return table


def resolve_senses(spec_senses: dict[str, str], table: dict[str, dict[str, str]], where: str) -> dict[str, str]:
    resolved = {}
    for term, sense in sorted(spec_senses.items()):
        if sense not in table.get(term, {}):
            raise SystemExit(f"{where}: {sense} is not a sense of {term}")
        resolved[term] = table[term][sense]
    return resolved


def expand_sense_forks(spec: dict, existing_arguments: dict[str, tuple[Path, dict]]) -> list[dict]:
    """One argument spec per sense for every `for_each_sense` argument."""
    table = sense_table()
    expanded = []
    for a in spec.get("argument", []):
        fork = a.get("for_each_sense")
        if fork is None:
            expanded.append({**a, "term_senses": resolve_senses(a.get("senses", {}), table, a["id"])})
            continue
        where = a.get("label", "for_each_sense argument")
        if "id" in a or not a.get("label"):
            raise SystemExit(f"{where}: a for_each_sense argument has a label and no id (each sense gets a uuid)")
        cases = a.get("cases", {})
        if sorted(cases) != sorted(fork["senses"]) or len(fork["senses"]) < 2:
            raise SystemExit(f"{where}: give one [argument.cases.<SENSE>] per sense in for_each_sense")
        for label in fork["senses"]:
            case = {**{k: v for k, v in a.items() if k not in ("for_each_sense", "cases")}, **cases[label]}
            term_senses = resolve_senses({**a.get("senses", {}), fork["term"]: label}, table, where)
            case["label"] = f"{a['label']} [{label}]"
            case["term_senses"] = term_senses
            match = [aid for aid, (_, record) in existing_arguments.items()
                     if record.get("label") == case["label"] and record.get("term_senses") == term_senses]
            case["id"] = case.get("id") or (match[0] if match else str(uuid.uuid4()))
            if match:
                case["inference_id"] = existing_arguments[match[0]][1]["inference_ids"][0]
            expanded.append(case)
    return expanded


def lean_name(batch: dict, name: str) -> str:
    return name if name.startswith("TruthCore.") else f"{batch['vocab']}.{name}"


class Handles:
    """Spec handles -> uuids (uuid identity, owner decision 2026-11-07).

    A spec names records by handle: a uuid, the legacy id or label of an
    existing record, or a new handle. A new record gets a uuid4 and the label
    `label` (default: the handle), and a rerun finds it again by that label,
    so `records --write` is idempotent without writing ids back into the spec.
    Readable handles are never ids."""

    def __init__(self) -> None:
        if READ_CACHE is None:
            self.aliases = Aliases.load(ROOT)
        else:
            if "_aliases" not in READ_CACHE:
                READ_CACHE["_aliases"] = Aliases.load(ROOT)
            self.aliases = READ_CACHE["_aliases"]
        self.minted: dict[tuple[str, str], str] = {}

    def existing(self, kind: str, *tokens: str | None) -> str | None:
        for token in tokens:
            if token:
                try:
                    found = self.aliases.resolve(token, (kind,))
                except AmbiguousId as exc:
                    raise SystemExit(str(exc)) from exc
                if found:
                    return found
        return None

    def get(self, kind: str, handle: str, label: str | None = None) -> str:
        key = (kind, handle)
        if key not in self.minted:
            found = self.existing(kind, handle, label)
            if found is None and idlike_text(label or handle):
                raise SystemExit(f"new {kind} {handle!r} needs a label: a plain name with no id-like text "
                                 "(set `label` in the spec)")
            self.minted[key] = found or new_uuid()
        return self.minted[key]

    def ref(self, kind: str, handle: str) -> str:
        """A reference: a handle of this spec, else an existing record."""
        if (kind, handle) in self.minted:
            return self.minted[(kind, handle)]
        found = self.existing(kind, handle)
        if found is None:
            raise SystemExit(f"unknown {kind} {handle}")
        return found


def record_path(existing: dict[str, tuple[Path, dict]], directory: str, record_id: str) -> Path:
    return existing.get(record_id, (CORPUS / directory / f"{record_id}.json",))[0]


def identity(record_id: str, label: str, existing: dict[str, tuple[Path, dict]],
             spec_label: str | None = None) -> dict:
    """id, label and (for a migrated record) legacy_id.

    An explicit `label` of the spec (`spec_label`) wins over the stored one, so
    a corrected spec label reaches an existing record (#2176); without one the
    record keeps its label, and a new record takes `label`."""
    old = existing.get(record_id, (None, {}))[1]
    out = {"id": record_id, "label": spec_label or old.get("label", label)}
    if "legacy_id" in old:
        out["legacy_id"] = old["legacy_id"]
    return out


def build_records(spec: dict, write: bool) -> list[str]:
    batch = spec["batch"]
    planned: list[str] = []
    existing = {kind: load_ids(kind) for kind in ("statements", "arguments", "inferences", "results", "relations")}
    handles = Handles()
    expanded = expand_sense_forks(spec, existing["arguments"])
    for s in spec.get("statement", []):
        handles.get("statement", s["id"], s.get("label"))
    for a in expanded:
        handles.get("argument", a["id"], a.get("label"))
    spec_statements = {handles.ref("statement", s["id"]): s for s in spec.get("statement", [])}

    def refs(kind: str, handles_: list[str]) -> list[str]:
        resolved = [handles.ref(kind, handle) for handle in handles_]
        if kind in ("definition", "disambiguation"):
            # #2282: a legacy id and its uuid name one record; list it once, first spelling's place.
            return list(dict.fromkeys(resolved))
        return resolved

    for s in spec.get("statement", []):
        sid = handles.ref("statement", s["id"])
        record = {**identity(sid, s.get("label") or s["id"], existing["statements"], s.get("label")),
                  "paraphrase": s["paraphrase"]}
        if "lean" in s:
            record["lean_declaration"] = lean_name(batch, s["lean"])
        if s.get("definitions"):
            record["definition_ids"] = refs("definition", s["definitions"])
        if s.get("disambiguations"):
            record["disambiguation_ids"] = refs("disambiguation", s["disambiguations"])
        if "connection_plan" in s:
            # docs/corpus-model.md, "Connection plans": the target is a statement handle.
            plan = s["connection_plan"]
            fields = {"target_statement_id", "missing_bridge", "blocker"}
            if set(plan) != fields:
                raise SystemExit(f"statement {s['id']}: connection_plan needs exactly the fields "
                                 f"{', '.join(sorted(fields))}; it has {', '.join(sorted(plan))}")
            record["connection_plan"] = {
                "target_statement_id": handles.ref("statement", plan["target_statement_id"]),
                "missing_bridge": plan["missing_bridge"],
                "blocker": plan["blocker"],
            }
        dump(record_path(existing["statements"], "statements", sid), record, write, planned)

    def senses(statement_id: str, key: str) -> list[str]:
        if statement_id in spec_statements:
            kind = key[:-1]
            return refs(kind, spec_statements[statement_id].get(key, []))
        if statement_id in existing["statements"]:
            return existing["statements"][statement_id][1].get(f"{key[:-1]}_ids", [])
        raise SystemExit(f"unknown statement {statement_id}")

    table = sense_table()
    for a in expanded:
        aid = handles.ref("argument", a["id"])
        stored_label = existing["arguments"].get(aid, (None, {}))[1].get("label")
        label = a.get("label") or stored_label or a["id"]
        premises = refs("statement", a["premises"])
        conclusion = handles.ref("statement", a["conclusion"])
        ids = premises + [conclusion]
        # Sorted by legacy id, else uuid (corpus_ids.order_key), as before the migration.
        definitions = (refs("definition", a["definitions"]) if a.get("definitions") else sorted(
            {d for i in ids for d in senses(i, "definitions")} | set(refs("definition", batch.get("definitions", []))),
            key=handles.aliases.legacy))
        disambiguations = (refs("disambiguation", a["disambiguations"]) if a.get("disambiguations") else sorted(
            {d for i in ids for d in senses(i, "disambiguations")}
            | set(refs("disambiguation", batch.get("disambiguations", []))), key=handles.aliases.legacy))
        old_argument = existing["arguments"].get(aid, (None, {}))[1]
        iid = (old_argument.get("inference_ids") or [None])[0] or handles.get("inference", f"{label} (inference)",
                                                                               f"{label} (inference)")
        # The inference label follows a corrected argument label when it was
        # derived from the stored one; a hand-given inference label stays.
        stored_inference = existing["inferences"].get(iid, (None, {}))[1].get("label")
        inference_label = (f"{label} (inference)" if a.get("label") and stored_inference == f"{stored_label} (inference)"
                           else None)
        inference = {**identity(iid, f"{label} (inference)", existing["inferences"], inference_label),
                     "input_statement_ids": premises, "output_statement_id": conclusion, "rule": a["rule"],
                     "meaning": a["meaning"], "assumption_statement_ids": [], "discharged_statement_ids": []}
        argument = {**identity(aid, label, existing["arguments"], a.get("label")), "premise_statement_ids": premises,
                    "conclusion_statement_id": conclusion, "inference_ids": [iid], "meaning": a["meaning"]}
        if a["term_senses"]:
            argument["term_senses"] = a["term_senses"]
        if definitions:
            argument["definition_ids"] = definitions
        if disambiguations:
            argument["disambiguation_ids"] = disambiguations
        if "strong_version_needed" in a:
            argument["strong_version_needed"] = {handles.ref("statement", key): value
                                                 for key, value in a["strong_version_needed"].items()}
        if "weakening" in a:
            argument["weakening"] = a["weakening"]
        if "commitment_statement_ids" in a:
            argument["commitment_statement_ids"] = refs("statement", a["commitment_statement_ids"])
        if "sense_mixing_control" in a:
            argument["sense_mixing_control"] = a["sense_mixing_control"]
        if "sense_bridges" in a:
            argument["sense_bridges"] = [
                {**bridge, "statement_id": handles.ref("statement", bridge["statement_id"]), **{end: resolve_senses({bridge["term"]: bridge[end]}, table, a["id"])[bridge["term"]]
                              for end in ("from", "to")}}
                for bridge in a["sense_bridges"]]
        if aid in existing["arguments"]:
            # The spec owns SPEC_ARGUMENT_FIELDS: a stale record value of one the
            # spec omits is dropped, so `--check` reports it (#2291). Other
            # record fields, and `disambiguation_ids` (which `--fix` adds to the
            # record), are kept.
            kept = {k: v for k, v in old_argument.items() if k not in SPEC_ARGUMENT_FIELDS or k in argument}
            argument = {**kept, **{k: v for k, v in argument.items() if k not in ("disambiguation_ids",)}}
            # Ids the spec lists explicitly on the argument are added after the
            # record's own, so a spec can link a disambiguation to an existing
            # argument and `--check` reports a missing one (#2308).
            if a.get("disambiguations"):
                stored = list(argument.get("disambiguation_ids", []))
                added = [d for d in refs("disambiguation", a["disambiguations"]) if d not in stored]
                if added:
                    argument["disambiguation_ids"] = stored + added
        # A result is bound to its argument and theorem: find it there first, so a
        # relabelled result or argument is not minted again (#1484).
        theorem = f"{batch['results']}.{a['theorem']}"
        bound = [rid for rid, (_, record) in existing["results"].items()
                 if record.get("argument_id") == aid and record.get("theorem") == theorem]
        if bound:
            handles.minted[("result", a["id"])] = bound[0]  # relations may name the result by this handle
        rid = handles.get("result", a["id"], label)
        result_identity = identity(rid, label, existing["results"])
        comparator = f"results/{result_identity.get('legacy_id', rid)}/comparator.json"
        result = {**result_identity, "argument_id": aid, "challenge_module": f"{batch['results']}.Challenge",
                  "solution_module": f"{batch['results']}.Solution", "theorem": theorem,
                  "comparator_config": comparator, "status": "solution-present",
                  "description": a.get("description", a["meaning"])}
        if a.get("label"):
            result["label"] = a["label"]
        if "research_comparisons" in a:
            result["research_comparisons"] = [
                {**cell, "target_statement_id": handles.ref("statement", cell["target_statement_id"]),
                 "rival_statement_id": handles.ref("statement", cell["rival_statement_id"]),
                 "sense_definition_id": handles.ref("definition", cell["sense_definition_id"])}
                for cell in a["research_comparisons"]]
        if "transcription" in a:
            result["transcription"] = a["transcription"]
        if "restates_conclusion" in a:
            # #2190: the checked marker of a result whose premises restate its
            # conclusion over free parameters (fully qualified Lean names).
            marker = dict(a["restates_conclusion"])
            if "unrestated_premise_ids" in marker:
                marker["unrestated_premise_ids"] = [
                    handles.ref("statement", sid) for sid in marker["unrestated_premise_ids"]]
            result["restates_conclusion"] = marker
        dump(record_path(existing["inferences"], "inferences", iid), inference, write, planned)
        dump(record_path(existing["arguments"], "arguments", aid), argument, write, planned)
        dump(record_path(existing["results"], "results", rid), result, write, planned)
        dump(ROOT / comparator, {"challenge_module": result["challenge_module"],
                                 "solution_module": result["solution_module"],
                                 "theorem_names": [result["theorem"]] + [
                                     f"{batch['results']}.{name}" for name in a.get("comparator_theorems", [])],
                                 "permitted_axioms": a.get("axioms", []),
                                 "enable_nanoda": True}, write, planned)

    for r in spec.get("relation", []):
        rel_id = handles.get("relation", r["id"], r.get("label"))
        record = {**identity(rel_id, r.get("label") or r["id"], existing["relations"], r.get("label")),
                  "subject_kind": r["subject_kind"], "subject_id": handles.ref(r["subject_kind"], r["subject_id"]),
                  "predicate": r["predicate"], "object_kind": r["object_kind"],
                  "object_id": handles.ref(r["object_kind"], r["object_id"])}
        for key in ("verification_result_id", "strictness_result_id"):
            if key in r:
                record[key] = handles.ref("result", r[key])
        if r["predicate"] == "strength_comparison":
            # Certified strength comparison (#1598): the registration fields
            # `truth strength-comparisons` reads, handles resolved.
            record["comparison_spec"] = lean_name(batch, r["comparison_spec"])
            record["delta_statement_id"] = handles.ref("statement", r["delta_statement_id"])
            record["background_statement_ids"] = refs("statement", r.get("background_statement_ids", []))
            record["evidence_result_ids"] = {role: handles.ref("result", rid)
                                             for role, rid in sorted(r["evidence_result_ids"].items())}
            if "separator" in r:
                record["separator"] = {"setting": lean_name(batch, r["separator"]["setting"]),
                                       "result_id": handles.ref("result", r["separator"]["result_id"])}
            record["statement_parameter_indices"] = r["statement_parameter_indices"]
        if "note" in r:
            record["note"] = r["note"]
        dump(record_path(existing["relations"], "relations", rel_id), record, write, planned)
    return planned


def check_specs(paths: list[Path]) -> int:
    """`records --check`: every committed spec regenerates its records unchanged (#1484)."""
    global READ_CACHE
    READ_CACHE = {}
    drifted = 0
    for path in paths:
        planned = build_records(tomllib.loads(path.read_text()), False)
        if planned:
            drifted += 1
            print(f"{path}: regenerating would write {len(planned)} files")
            for name in planned:
                print(f"  {name}")
    print(f"{len(paths) - drifted} of {len(paths)} specs regenerate unchanged")
    if drifted:
        print("Reconcile the spec with its records (pin uuids, carry hand edits into the spec); "
              "`records SPEC` without --write shows what would change.")
    return 1 if drifted else 0


MISSING = re.compile(r"corpus error: (\S+): .*does not link ([0-9a-f-]{36})")


def truth_binary() -> str:
    """The Rust `truth` CLI (truth/README.md): `TRUTH_CLI` names a prebuilt
    binary; otherwise the release binary is built (a no-op when fresh)."""
    binary = os.environ.get("TRUTH_CLI")
    if not binary:
        subprocess.run(["cargo", "build", "--locked", "--release", "--quiet", "-p", "truth"], cwd=ROOT, check=True)
        binary = str(ROOT / "target" / "release" / "truth")
    return binary


def fix_disambiguations(spec: dict) -> int:
    handles = Handles()
    ours = set()
    for a in spec.get("argument", []):
        found = handles.existing("argument", a["id"], a.get("label"))
        if found:
            path = load_ids("arguments")[found][0]
            ours.add(str(path.relative_to(ROOT)))
    for _ in range(50):
        check = subprocess.run([truth_binary(), "--root", str(ROOT), "check"],
                               cwd=ROOT, capture_output=True, text=True)
        errors = [line for line in (check.stdout + check.stderr).splitlines() if line.startswith("corpus error")]
        fixable = [m for m in map(MISSING.match, errors) if m and m.group(1) in ours]
        if not fixable:
            print("\n".join(errors) if errors else "corpus check: ok")
            return 1 if errors else 0
        path = ROOT / fixable[0].group(1)
        record = json.loads(path.read_text())
        record.setdefault("disambiguation_ids", []).append(fixable[0].group(2))
        path.write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n")
        print(f"added {fixable[0].group(2)} to {fixable[0].group(1)}")
    return 1


DECL = re.compile(r"^(?:private\s+|protected\s+)?(theorem|lemma|def|abbrev|instance|structure|inductive)\s+(\S+)")


def full_name(namespaces: list[str], name: str) -> str:
    """The declared name of `name`, written inside `namespaces` (outermost
    first): Lean prefixes the enclosing namespaces unless it is `_root_.`."""
    if name.startswith("_root_."):
        return name[len("_root_."):]
    return ".".join([*namespaces, name])


def names_declaration(requested: str, written: str, declared: str) -> bool:
    """Whether a requested theorem name denotes a declaration written as
    `written` and declared as `declared`: the name written after `theorem`
    (bare names, as Challenges have always been generated), the declared name,
    or a dotted suffix of it (a name relative to an enclosing namespace, as a
    spec's `theorem` is relative to `batch.results`)."""
    return requested in (written, declared) or declared.endswith("." + requested)


def declared_theorems(solution: str) -> list[tuple[str, str]]:
    """The `(written, declared)` names of the Solution's top-level theorems and
    lemmas, read as `challenge_text` reads them (doc comments skipped whole)."""
    lines = solution.splitlines()
    found: list[tuple[str, str]] = []
    namespaces: list[str] = []
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith(("/-!", "/--")):
            j = i
            while j < len(lines) and "-/" not in lines[j][3 if j == i else 0:]:
                j += 1
            i = j + 1
            continue
        m = DECL.match(line)
        if m and m.group(1) in ("theorem", "lemma"):
            found.append((m.group(2), full_name(namespaces, m.group(2))))
        elif line.startswith("namespace "):
            namespaces.append(line.split()[1])
        elif line.startswith("end ") and namespaces and line.split()[1] == namespaces[-1]:
            namespaces.pop()
        i += 1
    return found


def challenge_text(solution: str, theorems: list[str]) -> str:
    lines = solution.splitlines()
    header, body = [], []
    for line in lines:
        if line.strip() in ("module", "@[expose] public section"):
            continue
        if line.startswith("public import "):
            header.append("import " + line[len("public import "):])
        elif line.startswith("import "):
            header.append(line)
        else:
            body.append(line)
    out, i, kept = [], 0, set()
    namespaces: list[str] = []
    doc: tuple[int, int] | None = None  # out[start:end] is the last top-level doc comment
    while i < len(body):
        line = body[i]
        if line.startswith(("/-!", "/--")):
            # module docstring or doc comment: copy verbatim up to its closing -/
            j = i
            while j < len(body) and "-/" not in body[j][3 if j == i else 0:]:
                j += 1
            if line.startswith("/--"):
                doc = (len(out), len(out) + len(body[i:j + 1]))
            out.extend(body[i:j + 1])
            i = j + 1
            continue
        m = DECL.match(line)
        if m:
            j = i + 1
            while j < len(body) and (body[j].startswith((" ", "\t")) or body[j] == ""):
                if body[j] == "" and j + 1 < len(body) and not body[j + 1].startswith((" ", "\t")):
                    break
                j += 1
            block = body[i:j]
            # drop a preceding doc comment unless the declaration is kept
            declared = full_name(namespaces, m.group(2))
            matched = [name for name in theorems if names_declaration(name, m.group(2), declared)]
            if m.group(1) in ("theorem", "lemma") and matched:
                text = "\n".join(block)
                head = text.split(":=", 1)[0].rstrip()
                out.append(f"{head} := by\n  sorry")
                kept.update(matched)
            else:
                # remove the doc comment attached to an omitted declaration,
                # however many lines it spans (#2176)
                if doc is not None and doc[1] == len(out):
                    del out[doc[0]:]
                    doc = None
            i = j
            continue
        if line.startswith("namespace "):
            namespaces.append(line.split()[1])
        elif line.startswith("end ") and namespaces and line.split()[1] == namespaces[-1]:
            namespaces.pop()
        elif line.startswith(("section", "end ", "variable")):
            i += 1
            continue
        out.append(line)
        i += 1
    missing = set(theorems) - kept
    if missing:
        raise SystemExit(f"theorems not found in the Solution: {sorted(missing)}")
    text = "\n".join(header) + "\n\n" + "\n".join(out).strip() + "\n"
    return re.sub(r"\n{3,}", "\n\n", text)


def spec_theorems(spec: dict) -> list[str]:
    """Every theorem a spec's Comparator configs name: each argument's (or
    sense case's) `theorem` and its `comparator_theorems` companions."""
    names: list[str] = []
    for a in spec.get("argument", []):
        for case in [a, *a.get("cases", {}).values()]:
            for name in [case.get("theorem"), *case.get("comparator_theorems", [])]:
                if name and name not in names:
                    names.append(name)
    return names


def solution_module(solution: Path) -> str | None:
    try:
        return ".".join(solution.resolve().relative_to(ROOT).with_suffix("").parts)
    except ValueError:  # outside the repository: no committed spec names it
        return None


def specs_for(module: str) -> list[Path]:
    """Committed specs whose `batch.results` Solution is `module`."""
    return [path for path in sorted((ROOT / "specs").glob("*.toml"))
            if f"{tomllib.loads(path.read_text()).get('batch', {}).get('results')}.Solution" == module]


def challenge_theorems(solution: Path, named: list[str], spec_path: Path | None) -> list[str]:
    """The theorems a Challenge keeps: those named, plus (#2176) every theorem
    and Comparator companion of `--spec`. Without `--spec`, a committed spec for
    this Solution whose theorems are not all named draws a warning, since the
    Comparator config would name a theorem the Challenge lacks."""
    module = solution_module(solution)
    if spec_path is not None:
        spec = tomllib.loads(spec_path.read_text())
        if f"{spec['batch']['results']}.Solution" != module:
            raise SystemExit(f"{spec_path}: batch.results is {spec['batch']['results']}, not the module of {solution}")
        # A spec's names are relative to `batch.results`, as its Comparator
        # configs name them; qualified, they match only that declaration.
        qualified = [f"{spec['batch']['results']}.{name}" for name in spec_theorems(spec)]
        return named + [name for name in qualified if name not in named]
    declarations = declared_theorems(solution.read_text())

    def covered(name: str) -> bool:
        """Whether a declaration the spec name denotes is also named here."""
        return any(names_declaration(name, written, declared)
                   and any(names_declaration(n, written, declared) for n in named)
                   for written, declared in declarations)

    for path in specs_for(module):
        spec = tomllib.loads(path.read_text())
        missing = [name for name in spec_theorems(spec)
                   if name not in named and not covered(f"{spec['batch']['results']}.{name}")]
        if missing:
            print(f"warning: {path.relative_to(ROOT)} names {', '.join(missing)} for this Solution's Comparator "
                  f"configs but they were not named here; pass --spec {path.relative_to(ROOT)} to keep them",
                  file=sys.stderr)
    return named


def check_map(path: Path, mermaid: bool, *, allow_materialized_nodes: bool = False) -> int:
    data = tomllib.loads(path.read_text())
    handles = Handles()
    arguments = [record for _, record in load_ids("arguments").values()]
    nodes = {n["id"]: n for n in data.get("node", [])}
    resolved: dict[str, str] = {}
    problems = []
    for node_id, node in nodes.items():
        found = handles.existing("statement", node_id)
        if node.get("new"):
            if not node.get("text"):
                problems.append(f"new node {node_id} has no text")
            if found:
                if allow_materialized_nodes:
                    # In committed maps, `new` records the design's provenance;
                    # generated statements may already have materialized the node.
                    resolved[node_id] = found
                else:
                    problems.append(f"new node {node_id} already exists as statement {handles.aliases.show(found)}")
        elif found is None:
            problems.append(f"unknown statement {node_id} (mark it new = true with text)")
        else:
            resolved[node_id] = found
    concluded = {}
    for argument in arguments:
        concluded.setdefault(argument["conclusion_statement_id"], []).append(argument)

    def show(node_id: str) -> str:
        return handles.aliases.show(resolved[node_id]) if node_id in resolved else node_id

    lines = [f"exploration map {path.name}: target {data.get('target')}, "
             f"{len(nodes)} nodes ({sum(1 for n in nodes.values() if n.get('new'))} new), "
             f"{len(data.get('edge', []))} edges"]
    declared_statements = frozenset(resolved.values())
    for edge in data.get("edge", []):
        for node_id in edge["premises"] + [edge["conclusion"]]:
            if node_id not in nodes:
                found = handles.existing("statement", node_id) if allow_materialized_nodes else None
                if found is not None and found in declared_statements:
                    resolved[node_id] = found
                else:
                    problems.append(f"edge to {edge['conclusion']} uses undeclared node {node_id}")
        premises = {resolved.get(node_id, node_id) for node_id in edge["premises"]}
        certified = [handles.aliases.show(a["id"]) for a in concluded.get(resolved.get(edge["conclusion"], ""), [])
                     if set(a["premise_statement_ids"]) == premises]
        lines.append(f"  [{edge.get('kind', 'derivation')}/{edge.get('status', 'mapped')}] "
                     f"{' + '.join(map(show, edge['premises']))} -> {show(edge['conclusion'])}"
                     + (f"  (certified by {', '.join(certified)})" if certified else ""))
    print("\n".join(lines))
    if mermaid:
        print("graph TD")
        for edge in data.get("edge", []):
            for premise in edge["premises"]:
                print(f"  {premise.replace('-', '_')} --> {edge['conclusion'].replace('-', '_')}")
    for problem in problems:
        print(f"problem: {problem}")
    return 1 if problems else 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    records = sub.add_parser("records")
    records.add_argument("spec", nargs="+")
    records.add_argument("--write", action="store_true")
    records.add_argument("--fix", action="store_true")
    records.add_argument("--check", action="store_true",
                         help="write nothing; fail if regenerating any given spec would change a file")
    challenge = sub.add_parser("challenge")
    challenge.add_argument("solution")
    challenge.add_argument("theorems", nargs="*")
    challenge.add_argument("--spec", type=Path,
                           help="also keep every theorem and comparator_theorems companion of this spec")
    challenge.add_argument("--write", action="store_true")
    exploration = sub.add_parser("map")
    exploration.add_argument("map")
    exploration.add_argument("--mermaid", action="store_true")
    exploration.add_argument("--allow-materialized-nodes", action="store_true",
                             help="read new=true as design provenance and match declared statement aliases by identity")
    args = parser.parse_args()
    if args.command == "map":
        return check_map(Path(args.map), args.mermaid, allow_materialized_nodes=args.allow_materialized_nodes)
    if args.command == "records" and args.check:
        if args.write or args.fix:
            parser.error("--check does not write")
        return check_specs([Path(spec) for spec in args.spec])
    if args.command == "records":
        if len(args.spec) != 1:
            parser.error("records writes one spec at a time; --check takes several")
        spec = tomllib.loads(Path(args.spec[0]).read_text())
        planned = build_records(spec, args.write)
        print(("wrote" if args.write else "would write") + f" {len(planned)} files")
        for path in planned:
            print(f"  {path}")
        if args.write and args.fix:
            return fix_disambiguations(spec)
        return 0
    solution = Path(args.solution).resolve()
    theorems = challenge_theorems(solution, args.theorems, args.spec)
    if not theorems:
        parser.error("challenge needs theorem names or --spec")
    text = challenge_text(solution.read_text(), theorems)
    target = solution.with_name("Challenge.lean")
    if args.write:
        target.write_text(text)
        print(f"wrote {target.relative_to(ROOT)}")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
