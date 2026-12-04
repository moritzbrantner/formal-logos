import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";

import { excerpt } from "./excerpt";
import type { FinderEntry } from "./record-finder";
import { findDefinition, usesOfTerm, type Corpus, type CorpusArgument, type CorpusDefinition, type CorpusDisambiguation } from "./corpus";

/**
 * Senses, their uses and the lexicon for the term pages (#2364): which TERM_n
 * sense of which disambiguation a definition is, which arguments select or
 * bridge each sense, which legacy allowlist entries still mix senses of a term,
 * and the lexicon entries that name definitions or disambiguations.
 * Read-only views of the corpus records; `truth check` and the sense ratchets
 * remain the authority on whether those records are valid.
 */

const corpusDirectory = path.resolve(process.cwd(), "../..", "corpus");

export type CorpusSense = NonNullable<CorpusDisambiguation["senses"]>[number];

export type LexiconEntry = {
  id: string;
  label: string;
  lemma: string;
  class: string;
  forms?: string[];
  gloss?: string;
  category?: string;
  note?: string;
  technical_separation?: string;
  definition_ids?: string[];
  disambiguation_ids?: string[];
};

type SenseAllowlist = {
  arguments: Record<string, Record<string, string[]>>;
  senses_without_lean_declaration: string[];
};

export type SenseBridge = { argumentId: string; term: string; from: string; to: string; statementId?: string };

export type AllowlistEntry = { argumentId: string; term: string; senseIds: string[] };

export type TermIndex = {
  lexicon: LexiconEntry[];
  /** Sense uuid → the disambiguation listing it and the entry itself. */
  senses: Map<string, { disambiguation: CorpusDisambiguation; sense: CorpusSense }>;
  /** Definition id → the senses it is (active or retired) in every disambiguation. */
  sensesByDefinition: Map<string, Array<{ disambiguation: CorpusDisambiguation; sense: CorpusSense }>>;
  /** Term label → arguments selecting a sense of it through `term_senses`. */
  selections: Map<string, Array<{ argument: CorpusArgument; senseId: string }>>;
  bridges: Map<string, SenseBridge[]>;
  allowlist: Map<string, AllowlistEntry[]>;
  sensesWithoutLeanDeclaration: Set<string>;
  lexiconByDefinition: Map<string, LexiconEntry[]>;
  lexiconByDisambiguation: Map<string, LexiconEntry[]>;
};

function readLexicon(): LexiconEntry[] {
  const directory = path.join(corpusDirectory, "lexicon");
  if (!existsSync(directory)) return [];
  return readdirSync(directory)
    .filter((file) => file.endsWith(".json"))
    .sort()
    .map((file) => JSON.parse(readFileSync(path.join(directory, file), "utf8")) as LexiconEntry)
    .sort((left, right) => left.lemma.localeCompare(right.lemma) || left.class.localeCompare(right.class));
}

function readAllowlist(): SenseAllowlist {
  const file = path.join(corpusDirectory, "sense-index-allowlist.json");
  if (!existsSync(file)) return { arguments: {}, senses_without_lean_declaration: [] };
  return JSON.parse(readFileSync(file, "utf8")) as SenseAllowlist;
}

function push<K, V>(map: Map<K, V[]>, key: K, value: V) {
  const entries = map.get(key);
  if (entries) entries.push(value);
  else map.set(key, [value]);
}

const indexes = new WeakMap<Corpus, TermIndex>();

export function termIndex(corpus: Corpus): TermIndex {
  let index = indexes.get(corpus);
  if (index) return index;
  const lexicon = readLexicon();
  const allowlist = readAllowlist();
  index = {
    lexicon,
    senses: new Map(),
    sensesByDefinition: new Map(),
    selections: new Map(),
    bridges: new Map(),
    allowlist: new Map(),
    sensesWithoutLeanDeclaration: new Set(allowlist.senses_without_lean_declaration),
    lexiconByDefinition: new Map(),
    lexiconByDisambiguation: new Map(),
  };
  for (const disambiguation of corpus.disambiguations) {
    for (const sense of (disambiguation.senses ?? []) as CorpusSense[]) {
      if (!index.senses.has(sense.id)) index.senses.set(sense.id, { disambiguation, sense });
      push(index.sensesByDefinition, sense.definition_id, { disambiguation, sense });
    }
  }
  for (const argument of corpus.arguments) {
    for (const [term, senseId] of Object.entries(argument.term_senses ?? {})) {
      push(index.selections, term, { argument, senseId });
    }
    for (const bridge of argument.sense_bridges ?? []) {
      push(index.bridges, bridge.term, { argumentId: argument.id, term: bridge.term, from: bridge.from, to: bridge.to, statementId: bridge.statement_id });
    }
  }
  for (const [argumentId, terms] of Object.entries(allowlist.arguments)) {
    for (const [term, senseIds] of Object.entries(terms)) push(index.allowlist, term, { argumentId, term, senseIds });
  }
  for (const entry of lexicon) {
    for (const id of entry.definition_ids ?? []) push(index.lexiconByDefinition, id, entry);
    for (const id of entry.disambiguation_ids ?? []) push(index.lexiconByDisambiguation, id, entry);
  }
  indexes.set(corpus, index);
  return index;
}

export function findDisambiguation(corpus: Corpus, id: string) {
  return corpus.disambiguations.find((entry) => entry.id === id);
}

export function findLexiconEntry(corpus: Corpus, id: string) {
  return termIndex(corpus).lexicon.find((entry) => entry.id === id);
}

export type SenseView = {
  sense: CorpusSense;
  definition?: CorpusDefinition;
  retired: boolean;
  withoutLeanDeclaration: boolean;
  /** Arguments selecting this sense of the term through `term_senses`. */
  selectedBy: CorpusArgument[];
  /** Records linking this sense's definition through `definition_ids`. */
  uses: ReturnType<typeof usesOfTerm>;
};

/** Everything the disambiguation page shows: each sense with its uses, and the term's bridges and allowlist entries. */
export function disambiguationView(corpus: Corpus, disambiguation: CorpusDisambiguation) {
  const index = termIndex(corpus);
  const term = disambiguation.term_label;
  const selections = term ? index.selections.get(term) ?? [] : [];
  const senses: SenseView[] = ((disambiguation.senses ?? []) as CorpusSense[]).map((sense) => ({
    sense,
    definition: findDefinition(corpus, sense.definition_id),
    retired: Boolean(sense.retired),
    withoutLeanDeclaration: index.sensesWithoutLeanDeclaration.has(sense.id),
    selectedBy: selections.filter((entry) => entry.senseId === sense.id).map((entry) => entry.argument),
    uses: usesOfTerm(corpus, "definition_ids", sense.definition_id),
  }));
  const own = new Set(senses.map((entry) => entry.sense.id));
  // A term label names one sense family; keep only bridges and entries about this record's senses.
  const bridges = (term ? index.bridges.get(term) ?? [] : []).filter((bridge) => own.has(bridge.from) || own.has(bridge.to));
  const allowlist = (term ? index.allowlist.get(term) ?? [] : []).filter((entry) => entry.senseIds.some((id) => own.has(id)));
  return { senses, bridges, allowlist, lexicon: index.lexiconByDisambiguation.get(disambiguation.id) ?? [] };
}

/** The senses a definition is, with their disambiguations. */
export function sensesOfDefinition(corpus: Corpus, definitionId: string) {
  return termIndex(corpus).sensesByDefinition.get(definitionId) ?? [];
}

/** The sense record of a sense uuid, with its disambiguation. */
export function senseById(corpus: Corpus, senseId: string) {
  return termIndex(corpus).senses.get(senseId);
}

export function lexiconForDefinition(corpus: Corpus, definitionId: string) {
  return termIndex(corpus).lexiconByDefinition.get(definitionId) ?? [];
}


/** Index rows for /definitions: term, basis, sense labels and an excerpt. */
export function definitionFinderEntries(corpus: Corpus): FinderEntry[] {
  return [...corpus.definitions]
    .sort((left, right) => left.term.localeCompare(right.term))
    .map((definition) => {
      const senses = sensesOfDefinition(corpus, definition.id);
      return {
        id: definition.id,
        title: definition.term,
        badges: [definition.basis, ...senses.map(({ sense }) => sense.label + (sense.retired ? " (retired)" : ""))],
        text: excerpt(definition.definition),
        search: [definition.label, definition.legacy_id, definition.id, definition.lean_declaration].filter(Boolean).join(" "),
        facets: {
          basis: definition.basis,
          sense: senses.length ? (senses.every(({ sense }) => sense.retired) ? "retired sense" : "sense of a disambiguated term") : "not a registered sense",
          lean: definition.lean_declaration ? "has a Lean declaration" : "no Lean declaration",
        },
      };
    });
}

/** Index rows for /disambiguations: term, term label, sense labels and an excerpt of the resolution. */
export function disambiguationFinderEntries(corpus: Corpus): FinderEntry[] {
  const index = termIndex(corpus);
  return [...corpus.disambiguations]
    .sort((left, right) => left.term.localeCompare(right.term) || (left.label ?? "").localeCompare(right.label ?? ""))
    .map((disambiguation) => {
      const senses = disambiguation.senses ?? [];
      const allowlisted = disambiguation.term_label ? (index.allowlist.get(disambiguation.term_label) ?? []).length > 0 : false;
      return {
        id: disambiguation.id,
        title: disambiguation.label ?? disambiguation.term,
        badges: [disambiguation.term_label ?? disambiguation.term, `${senses.filter((sense) => !sense.retired).length} senses`],
        text: excerpt(disambiguation.resolution),
        search: [disambiguation.term, disambiguation.legacy_id, disambiguation.id, ...senses.map((sense) => `${sense.label} ${sense.id} ${sense.lean_declaration ?? ""}`)].filter(Boolean).join(" "),
        facets: {
          retired: senses.some((sense) => sense.retired) ? "has retired senses" : "no retired sense",
          allowlist: allowlisted ? "legacy allowlist entries" : "no allowlist entry",
        },
      };
    });
}

/** Index rows for /lexicon: lemma, class and gloss. */
export function lexiconFinderEntries(corpus: Corpus): FinderEntry[] {
  return termIndex(corpus).lexicon.map((entry) => ({
    id: entry.id,
    title: entry.lemma,
    badges: [entry.class, ...(entry.category ? [entry.category] : [])],
    text: excerpt(entry.gloss ?? entry.note),
    search: [entry.label, ...(entry.forms ?? [])].join(" "),
    facets: {
      class: entry.class,
      linked: entry.definition_ids?.length || entry.disambiguation_ids?.length ? "linked to definitions or senses" : "no linked definition",
    },
  }));
}
