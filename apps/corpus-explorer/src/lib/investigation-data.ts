import { readFileSync } from "node:fs";
import path from "node:path";

import type { Calibration } from "./calibration";
import { getCorpus } from "./corpus";
import { type Facts, type Investigation, type RecordIndex, type RecordRef, resolveRecord } from "./investigation";
import { leanIndex } from "./lean-source";

const root = path.resolve(process.cwd(), "../..");

export function getInvestigation(): Investigation {
  return JSON.parse(readFileSync(path.join(root, "docs/investigation.json"), "utf8"));
}

export function getCalibration(): Calibration {
  return JSON.parse(readFileSync(path.join(root, "docs/calibration.json"), "utf8"));
}

export function getMethodText() {
  return readFileSync(path.join(root, "docs/method.md"), "utf8");
}

export function getRecordIndex(): RecordIndex {
  const corpus = getCorpus();
  return {
    statements: corpus.statements.map((record) => ({ id: record.id, label: record.label ?? record.paraphrase })),
    results: corpus.results.map((record) => ({ id: record.id, label: record.theorem ?? record.id })),
    definitions: corpus.definitions.map((record) => ({ id: record.id, label: record.label ?? record.term })),
    disambiguations: corpus.disambiguations.map((record) => ({ id: record.id, label: record.term })),
  };
}

type Inclusions = { records: Record<string, { reached: string[]; unfolded: string[] }> };

/** The corpus links, the Lean declarations and Lean's own report of what each statement's type uses. */
export function getFacts(): Facts {
  const corpus = getCorpus();
  const lean = leanIndex();
  const inclusions: Inclusions = JSON.parse(readFileSync(path.join(root, "corpus/sense-inclusions.json"), "utf8"));
  const equivalents = new Map<string, string[]>();
  for (const relation of corpus.relations) {
    if (relation.predicate !== "logically_equivalent_to" || relation.subject_kind !== "statement" || relation.object_kind !== "statement") continue;
    equivalents.set(relation.subject_id, [...(equivalents.get(relation.subject_id) ?? []), relation.object_id]);
    equivalents.set(relation.object_id, [...(equivalents.get(relation.object_id) ?? []), relation.subject_id]);
  }
  return {
    definitions: corpus.definitions.map((record) => ({ id: record.id, lean_declaration: record.lean_declaration })),
    statements: corpus.statements.map((record) => ({
      id: record.id, definition_ids: record.definition_ids ?? [], lean_declaration: record.lean_declaration,
    })),
    senses: corpus.disambiguations.flatMap((record) => (record.senses ?? [])
      .filter((sense) => !sense.retired)
      .map((sense) => ({
        definition_id: sense.definition_id,
        label: sense.label,
        lean_declaration: sense.lean_declaration,
        tagged: (sense.lean_parameters ?? []).map((tag) => tag.declaration),
      }))),
    hasLean: (name) => lean.has(name),
    uses: (declaration) => {
      const entry = inclusions.records[declaration];
      return entry && [...entry.reached, ...entry.unfolded];
    },
    equivalents: (id) => equivalents.get(id) ?? [],
  };
}

/** Resolved references for the short ids, dropping any that do not resolve (the test fails on those). */
export function resolveAll(index: RecordIndex, prefixes: string[]): RecordRef[] {
  return prefixes.map((prefix) => resolveRecord(index, prefix)).filter((ref): ref is RecordRef => typeof ref !== "string");
}
