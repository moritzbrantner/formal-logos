import { readFileSync } from "node:fs";
import path from "node:path";

import { getCorpus } from "./corpus";
import { type Investigation, type RecordIndex, type RecordRef, resolveRecord } from "./investigation";

const root = path.resolve(process.cwd(), "../..");

export function getInvestigation(): Investigation {
  return JSON.parse(readFileSync(path.join(root, "docs/investigation.json"), "utf8"));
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

/** Resolved references for the short ids, dropping any that do not resolve (the test fails on those). */
export function resolveAll(index: RecordIndex, prefixes: string[]): RecordRef[] {
  return prefixes.map((prefix) => resolveRecord(index, prefix)).filter((ref): ref is RecordRef => typeof ref !== "string");
}
