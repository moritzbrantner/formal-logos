import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";

import { shortId, type CorpusKind, type RecordIdentity } from "./corpus-ids";

export { legacyUuid, recordLabel, recordSecondaryId, shortId } from "./corpus-ids";

export type CorpusSource = {
  id: string;
  /** Display name (unique per kind); the id is an opaque uuid. */
  label?: string;
  /** Former readable id of a migrated record, kept as an alias. */
  legacy_id?: string;
  kind: "primary_text" | "media_recording";
  author: string;
  work: string;
  citation_system: string;
  work_urn: string;
  edition_urns?: string[];
  reference_edition_urn?: string;
  catalog_url: string;
  youtube_id?: string;
  channel?: string;
  upload_date?: string;
  notes: string;
};

export type CorpusSourceSnapshot = {
  kind?: "text_witness";
  source_id: string;
  edition_urn: string;
  language: string;
  repository: string;
  revision: string;
  path: string;
  git_blob_sha: string;
  source_url: string;
  license: string;
};

type CorpusPassageSlice = {
  id: string;
  /** Display name (unique per kind); the id is an opaque uuid. */
  label?: string;
  /** Former readable id of a migrated record, kept as an alias. */
  legacy_id?: string;
  locator: string;
  claim_locator_prefixes: string[];
  cts_path?: Array<{ subtype: string; n: string }>;
  tei_xml_id?: string;
};

/** A timed transcript span pinned by hash to a youtube-corpus export; no text is stored. */
export type CorpusMediaSnapshot = {
  kind: "media_span";
  source_id: string;
  youtube_id: string;
  transcript_source: "caption_manual" | "caption_auto" | "asr";
  language: string;
  producer: string;
  producer_revision: string;
  export_schema: string;
  source_url: string;
  license: string;
};

type CorpusMediaSpanSlice = CorpusPassageSlice & {
  start_seconds: number;
  end_seconds: number;
  segment_count: number;
  span_sha256: string;
  speaker?: string;
  speaker_attribution?: string;
};

/** A web page pinned by the SHA-256 of its response bytes; no page text is stored. */
export type CorpusWebSnapshot = {
  kind: "web_snapshot";
  source_id: string;
  source_url: string;
  retrieved_at: string;
  sha256: string;
  encoding: string;
  language: string;
  license: string;
  translation?: { translator: string; year: number | string; edition: string };
  wayback_url?: string;
  wayback_sha256?: string;
};

type CorpusWebSnapshotSlice = CorpusPassageSlice & {
  text_sha256: string;
  incipit?: string;
} & (
  | { html_selector: Record<string, unknown>; pdf_pages?: never }
  | { pdf_pages: { first: number; last: number }; html_selector?: never }
);

type CorpusPassageManifest =
  | { snapshot: CorpusSourceSnapshot; passages: CorpusPassageSlice[]; notes?: string }
  | { snapshot: CorpusMediaSnapshot; passages: CorpusMediaSpanSlice[]; notes?: string }
  | { snapshot: CorpusWebSnapshot; passages: CorpusWebSnapshotSlice[]; notes?: string }
  | {
      snapshot: Partial<CorpusBibliographicPassage> & { kind: "bibliographic_span" };
      passages: Array<Partial<CorpusBibliographicPassage> & CorpusPassageSlice>;
      notes?: string;
    };

/**
 * A copyrighted edition cited by page or section, with no pinned bytes (#378).
 * Bibliographic fields may sit on the snapshot or on each passage.
 */
export type CorpusBibliographicPassage = CorpusPassageSlice & {
  kind: "bibliographic_span";
  source_id: string;
  author: string;
  title: string;
  year: number;
  language: string;
  why_bibliographic: string;
  publisher?: string;
  journal?: string;
  edition?: string;
  isbn?: string;
  doi?: string;
  pages?: string;
  section?: string;
  quotation?: string;
  translation?: { translator: string; year: number | string; edition: string };
  notes?: string;
};

export type CorpusTextPassage = CorpusSourceSnapshot &
  CorpusPassageSlice & {
    notes?: string;
  };

export type CorpusMediaPassage = CorpusMediaSnapshot &
  CorpusMediaSpanSlice & {
    notes?: string;
  };

export type CorpusWebPassage = CorpusWebSnapshot &
  CorpusWebSnapshotSlice & {
    notes?: string;
  };

export type CorpusPassage =
  | CorpusTextPassage
  | CorpusMediaPassage
  | CorpusWebPassage
  | CorpusBibliographicPassage;

export function isBibliographicPassage(passage: CorpusPassage): passage is CorpusBibliographicPassage {
  return passage.kind === "bibliographic_span";
}

export function isMediaPassage(passage: CorpusPassage): passage is CorpusMediaPassage {
  return passage.kind === "media_span";
}

export function isWebPassage(passage: CorpusPassage): passage is CorpusWebPassage {
  return passage.kind === "web_snapshot";
}

export type CorpusStatement = {
  id: string;
  /** Display name (unique per kind); the id is an opaque uuid. */
  label?: string;
  /** Former readable id of a migrated record, kept as an alias. */
  legacy_id?: string;
  paraphrase: string;
  lean_declaration?: string;
  /** Optional premise-program marking (#156): sourced justification for self-evidence. */
  self_evident?: { justification_ids: string[] };
} & TermLinks;

/** Links from a statement, claim or argument to the senses of the terms it uses (#204). */
export type TermLinks = {
  definition_ids?: string[];
  disambiguation_ids?: string[];
};

/** One sense of a term: sourced from claims, or explicitly stipulative with a note. */
export type CorpusDefinition = {
  id: string;
  /** Display name (unique per kind); the id is an opaque uuid. */
  label?: string;
  /** Former readable id of a migrated record, kept as an alias. */
  legacy_id?: string;
  term: string;
  definition: string;
  basis: "sourced" | "stipulative";
  claim_ids?: string[];
  lean_declaration?: string;
  note?: string;
};

/** Two or more senses of one term, and which sense each use takes. */
export type CorpusDisambiguation = {
  id: string;
  /** Display name (unique per kind); the id is an opaque uuid. */
  label?: string;
  /** Former readable id of a migrated record, kept as an alias. */
  legacy_id?: string;
  term: string;
  sense_definition_ids: string[];
  senses?: Array<{
    id: string; label: string; definition_id: string; lean_declaration?: string;
    /** Authored parameter-level tags (#1784): binders that express this sense. */
    lean_parameters?: Array<{ declaration: string; parameter: string; arguments?: string[] }>;
    /** A retired entry (#1376) keeps its uuid and label but is no longer a sense of the term. */
    retired?: { category: string; reason: string; reference?: string };
    duplicate_of?: string;
  }>;
  /** Stable term label of the sense family (TERM in TERM_n). */
  term_label?: string;
  resolution: string;
  coverage_statement_id?: string;
  exclusivity_statement_id?: string;
  fork_result_ids?: string[];
};

type RawCorpusClaim = TermLinks & {
  id: string;
  /** Display name (unique per kind); the id is an opaque uuid. */
  label?: string;
  /** Former readable id of a migrated record, kept as an alias. */
  legacy_id?: string;
  statement_id: string;
  source_id: string;
  locator: string;
  interpretation_group?: string;
  interpretation_of?: string;
  interpretation: string;
  /** Present on claims read from a translated web snapshot. */
  basis?: "translation";
  /**
   * Present on claims cited from a bibliographic span (#378) or read from a
   * permanently unavailable web snapshot: either way not byte-verified.
   */
  witness?: "bibliographic" | "unavailable";
  status: "formalized";
};

export type CorpusClaim = RawCorpusClaim & {
  statement: CorpusStatement;
  passage: CorpusPassage;
  paraphrase: string;
  lean_declaration?: string;
};

export type CorpusInference = {
  id: string;
  /** Display name (unique per kind); the id is an opaque uuid. */
  label?: string;
  /** Former readable id of a migrated record, kept as an alias. */
  legacy_id?: string;
  input_statement_ids: string[];
  output_statement_id: string;
  rule: string;
  meaning: string;
  assumption_statement_ids: string[];
  discharged_statement_ids: string[];
};

export type CorpusArgument = TermLinks & {
  id: string;
  /** Display name (unique per kind); the id is an opaque uuid. */
  label?: string;
  /** Former readable id of a migrated record, kept as an alias. */
  legacy_id?: string;
  premise_statement_ids: string[];
  /** Statements a consistency argument shows jointly satisfiable (it may then have no premises). */
  commitment_statement_ids?: string[];
  conclusion_statement_id: string;
  inference_ids: string[];
  meaning: string;
  /** The one sense each term label takes in this argument (#1233): term label → sense uuid. */
  term_senses?: Record<string, string>;
  /** Declared passages between two senses of a term, each through a bridge premise. */
  sense_bridges?: Array<{ term: string; from: string; to: string; statement_id?: string }>;
  /** Marks an argument that mixes senses on purpose, as a control. */
  sense_mixing_control?: boolean;
  superseded?: { by: string; reason: string; reference: string };
};

export type ResearchComparisonCell = {
  target_statement_id: string; rival_statement_id: string; sense_definition_id: string;
  outcome: "excluded" | "model-witnessed" | "unresolved" | "untested";
  conditions: string; scope: string; coverage: string; exclusivity: string;
  next_step: string; witness?: string; gap?: string;
};

type RawCorpusResult = {
  research_comparisons?: ResearchComparisonCell[];
  id: string;
  /** Display name (unique per kind); the id is an opaque uuid. */
  label?: string;
  /** Former readable id of a migrated record, kept as an alias. */
  legacy_id?: string;
  argument_id: string;
  challenge_module: string;
  solution_module: string;
  theorem: string;
  comparator_config: string;
  status: "solution-present";
  /** Declared transcription kind (invariant 16, #391); closes nothing by rule (a). */
  transcription?: "opaque_atoms" | "single_application" | "assembly" | "instantiation";
  /** #2190: a verified lemma shows the premises restate the conclusion; closes only by rule (d). */
  restates_conclusion?: {
    lemma: string;
    note: string;
    unrestated_premise_ids?: string[];
    side_conditions?: Array<{ hypothesis: string; note: string; discharged_by?: string }>;
  };
  description?: string;
};

export type CorpusResult = RawCorpusResult & {
  argument: CorpusArgument;
  meaning: string;
};

export type CorpusRelation = {
  id: string;
  /** Display name (unique per kind); the id is an opaque uuid. */
  label?: string;
  /** Former readable id of a migrated record, kept as an alias. */
  legacy_id?: string;
  subject_kind: "source" | "statement" | "claim" | "inference" | "argument" | "result";
  subject_id: string;
  predicate: string;
  object_kind: "source" | "statement" | "claim" | "inference" | "argument";
  object_id: string;
  basis?: string;
  note?: string;
};

export type CorpusCandidate = {
  id: string;
  /** Display name (unique per kind); the id is an opaque uuid. */
  label?: string;
  /** Former readable id of a migrated record, kept as an alias. */
  legacy_id?: string;
  source_id: string;
  locator: string;
  priority: number;
  goal: string;
  reason: string;
  status: "candidate";
};

export type ComparatorConfig = {
  theorem_names?: string[];
  permitted_axioms: string[];
  enable_nanoda: boolean;
};

export type ClaimListEntry = {
  id: string;
  label?: string;
  sourceId: string;
  author: string;
  work: string;
  locator: string;
  paraphrase: string;
  status: CorpusClaim["status"];
  hasVerifiedArgument: boolean;
};

export type Corpus = {
  sources: CorpusSource[];
  passages: CorpusPassage[];
  statements: CorpusStatement[];
  claims: CorpusClaim[];
  inferences: CorpusInference[];
  arguments: CorpusArgument[];
  relations: CorpusRelation[];
  results: CorpusResult[];
  candidates: CorpusCandidate[];
  definitions: CorpusDefinition[];
  disambiguations: CorpusDisambiguation[];
};

type CorpusSnapshot = Corpus & { supersededResults: ReadonlyMap<string, CorpusResult> };

const corpusDirectory = path.resolve(process.cwd(), "../..", "corpus");
let cachedBuildCorpus: CorpusSnapshot | undefined;

function readRecords<Record>(directory: string): Record[] {
  if (!existsSync(directory)) {
    return [];
  }

  return readdirSync(directory)
    .filter((file) => file.endsWith(".json"))
    .sort()
    .map((file) => JSON.parse(readFileSync(path.join(directory, file), "utf8")));
}

function readPassages(): CorpusPassage[] {
  return readRecords<CorpusPassageManifest>(path.join(corpusDirectory, "passages")).flatMap(
    (manifest) =>
      manifest.passages.map(
        (passage) =>
          ({
            ...manifest.snapshot,
            ...passage,
            notes: manifest.notes,
          }) as CorpusPassage,
      ),
  );
}

function passageForRawClaim(passages: CorpusPassage[], claim: RawCorpusClaim) {
  const matches = passages.filter(
    (passage) =>
      passage.source_id === claim.source_id &&
      passage.claim_locator_prefixes.some((prefix) => claim.locator.startsWith(prefix)),
  );

  if (matches.length !== 1) {
    throw new Error(
      `Claim ${claim.id} must resolve to exactly one source passage; matched ${matches.length}`,
    );
  }

  return matches[0];
}

export function getCorpus(): CorpusSnapshot {
  // Static export renders thousands of pages in each worker. Its corpus inputs
  // are a build snapshot, while development and tests must see fresh files.
  if (process.env.NODE_ENV === "production") {
    if (cachedBuildCorpus) {
      return cachedBuildCorpus;
    }
  } else {
    cachedBuildCorpus = undefined;
  }

  const sources = readRecords<CorpusSource>(path.join(corpusDirectory, "sources"));
  const passages = readPassages();
  const statements = readRecords<CorpusStatement>(path.join(corpusDirectory, "statements"));
  const rawClaims = readRecords<RawCorpusClaim>(path.join(corpusDirectory, "claims"));
  const inferences = readRecords<CorpusInference>(path.join(corpusDirectory, "inferences"));
  const rawArguments = readRecords<CorpusArgument>(path.join(corpusDirectory, "arguments"));
  const relations = readRecords<CorpusRelation>(path.join(corpusDirectory, "relations"));
  const rawResults = readRecords<RawCorpusResult>(path.join(corpusDirectory, "results"));
  const candidates = readRecords<CorpusCandidate>(path.join(corpusDirectory, "candidates"));
  const definitions = readRecords<CorpusDefinition>(path.join(corpusDirectory, "definitions"));
  const disambiguations = readRecords<CorpusDisambiguation>(path.join(corpusDirectory, "disambiguations"));

  const statementById = new Map(statements.map((statement) => [statement.id, statement]));
  const argumentById = new Map(rawArguments.map((argument) => [argument.id, argument]));

  const claims = rawClaims.map((claim) => {
    const statement = statementById.get(claim.statement_id);
    if (!statement) {
      throw new Error(`Unknown statement ${claim.statement_id} for claim ${claim.id}`);
    }

    return {
      ...claim,
      statement,
      passage: passageForRawClaim(passages, claim),
      paraphrase: statement.paraphrase,
      lean_declaration: statement.lean_declaration,
    };
  });

  const supersededResults = new Map<string, CorpusResult>();
  const results = rawResults.flatMap((result) => {
    const argument = argumentById.get(result.argument_id);
    if (!argument) {
      throw new Error(`Unknown argument ${result.argument_id} for result ${result.id}`);
    }
    const expanded = { ...result, argument, meaning: argument.meaning };
    if (argument.superseded) {
      supersededResults.set(result.id, expanded);
      return [];
    }
    return [expanded];
  });

  const corpus = {
    sources,
    passages,
    statements,
    claims,
    inferences,
    arguments: rawArguments.filter((argument) => !argument.superseded),
    relations,
    results,
    candidates,
    definitions,
    disambiguations,
    supersededResults,
  };

  if (process.env.NODE_ENV === "production") {
    cachedBuildCorpus = corpus;
  }

  return corpus;
}

/** Keep the first match, as Array.find does even for an invalid duplicate id. */
function firstById<T extends { id: string }>(records: readonly T[]) {
  const index = new Map<string, T>();
  for (const record of records) {
    if (!index.has(record.id)) index.set(record.id, record);
  }
  return index;
}

/** Each bucket retains collection order, with one entry per matching record. */
function groupByLinks<T>(records: readonly T[], links: (record: T) => readonly string[]) {
  const index = new Map<string, T[]>();
  for (const record of records) {
    for (const key of new Set(links(record))) {
      const matches = index.get(key);
      if (matches) matches.push(record);
      else index.set(key, [record]);
    }
  }
  return index;
}

function termUses<T extends TermLinks>(records: readonly T[]) {
  return {
    definition_ids: groupByLinks(records, (record) => record.definition_ids ?? []),
    disambiguation_ids: groupByLinks(records, (record) => record.disambiguation_ids ?? []),
  };
}

function buildQueryIndexes(corpus: Corpus) {
  return {
    definitions: firstById(corpus.definitions),
    sources: firstById(corpus.sources),
    passages: firstById(corpus.passages),
    statements: firstById(corpus.statements),
    claims: firstById(corpus.claims),
    inferences: firstById(corpus.inferences),
    arguments: firstById(corpus.arguments),
    results: firstById(corpus.results),
    candidates: firstById(corpus.candidates),
    disambiguationsByDefinition: groupByLinks(corpus.disambiguations, (entry) => entry.sense_definition_ids),
    passagesBySource: groupByLinks(corpus.passages, (entry) => [entry.source_id]),
    claimsByStatement: groupByLinks(corpus.claims, (entry) => [entry.statement_id]),
    claimsBySource: groupByLinks(corpus.claims, (entry) => [entry.source_id]),
    argumentsByUsedStatement: groupByLinks(corpus.arguments, (entry) => [
      ...entry.premise_statement_ids,
      ...(entry.commitment_statement_ids ?? []),
    ]),
    argumentsByConclusion: groupByLinks(corpus.arguments, (entry) => [entry.conclusion_statement_id]),
    resultsByArgument: groupByLinks(corpus.results, (entry) => [entry.argument_id]),
    statementTerms: termUses(corpus.statements),
    claimTerms: termUses(corpus.claims),
    argumentTerms: termUses(corpus.arguments),
  };
}

// Like recordIndexes below, these indexes belong to an immutable corpus snapshot.
// getCorpus() supplies a new snapshot outside production; no index crosses it.
const queryIndexes = new WeakMap<Corpus, ReturnType<typeof buildQueryIndexes>>();

function queries(corpus: Corpus) {
  let index = queryIndexes.get(corpus);
  if (!index) {
    index = buildQueryIndexes(corpus);
    queryIndexes.set(corpus, index);
  }
  return index;
}

/** Filter helpers have always returned arrays that callers may sort or modify. */
function matches<T>(index: Map<string, T[]>, id: string): T[] {
  return index.get(id)?.slice() ?? [];
}

export function findDefinition(corpus: Corpus, definitionId: string) {
  return queries(corpus).definitions.get(definitionId);
}

/** The disambiguations that list this definition as one of their senses. */
export function disambiguationsForDefinition(corpus: Corpus, definitionId: string) {
  return matches(queries(corpus).disambiguationsByDefinition, definitionId);
}

export type Terms = { definitions: CorpusDefinition[]; disambiguations: CorpusDisambiguation[] };

/**
 * The senses the records use and the ambiguities they must be read against:
 * the linked definitions, the linked disambiguations, and every disambiguation
 * that has a linked definition as one of its senses. Deduplicated, in order.
 */
export function termsFor(corpus: Corpus, records: TermLinks[]): Terms {
  const definitionIds = [...new Set(records.flatMap((record) => record.definition_ids ?? []))];
  const disambiguationIds = new Set(records.flatMap((record) => record.disambiguation_ids ?? []));
  for (const definitionId of definitionIds) {
    for (const disambiguation of disambiguationsForDefinition(corpus, definitionId)) {
      disambiguationIds.add(disambiguation.id);
    }
  }
  return {
    definitions: definitionIds.flatMap((id) => findDefinition(corpus, id) ?? []),
    disambiguations: corpus.disambiguations.filter((disambiguation) => disambiguationIds.has(disambiguation.id)),
  };
}

/** Statements, claims and arguments that link a definition or disambiguation. */
export function usesOfTerm(corpus: Corpus, field: keyof TermLinks, id: string) {
  const index = queries(corpus);
  return {
    statements: matches(index.statementTerms[field], id),
    claims: matches(index.claimTerms[field], id),
    arguments: matches(index.argumentTerms[field], id),
  };
}

export function findSource(corpus: Corpus, sourceId: string) {
  return queries(corpus).sources.get(sourceId);
}

export function findPassage(corpus: Corpus, passageId: string) {
  return queries(corpus).passages.get(passageId);
}

export function findStatement(corpus: Corpus, statementId: string) {
  return queries(corpus).statements.get(statementId);
}

export function findClaim(corpus: Corpus, claimId: string) {
  return queries(corpus).claims.get(claimId);
}

export function findInference(corpus: Corpus, inferenceId: string) {
  return queries(corpus).inferences.get(inferenceId);
}

export function findArgument(corpus: Corpus, argumentId: string) {
  return queries(corpus).arguments.get(argumentId);
}

export function findResult(corpus: Corpus, resultId: string) {
  return queries(corpus).results.get(resultId);
}

export function passagesForSource(corpus: Corpus, sourceId: string) {
  return matches(queries(corpus).passagesBySource, sourceId);
}

export function claimsForStatement(corpus: Corpus, statementId: string) {
  return matches(queries(corpus).claimsByStatement, statementId);
}

export function argumentsUsingStatement(corpus: Corpus, statementId: string) {
  return matches(queries(corpus).argumentsByUsedStatement, statementId);
}

export function argumentsConcludingStatement(corpus: Corpus, statementId: string) {
  return matches(queries(corpus).argumentsByConclusion, statementId);
}

export function resultsForArgument(corpus: Corpus, argumentId: string) {
  return matches(queries(corpus).resultsByArgument, argumentId);
}

export function resultsForClaim(corpus: Corpus, claimId: string) {
  const claim = findClaim(corpus, claimId);
  if (!claim) {
    return [];
  }
  const argumentIds = new Set(
    argumentsUsingStatement(corpus, claim.statement_id).map((argument) => argument.id),
  );
  return corpus.results.filter((result) => argumentIds.has(result.argument_id));
}

export function claimsForSource(corpus: Corpus, sourceId: string) {
  return matches(queries(corpus).claimsBySource, sourceId);
}

export function claimsForResult(corpus: Corpus, resultOrId: CorpusResult | string) {
  const result = typeof resultOrId === "string" ? findResult(corpus, resultOrId) : resultOrId;
  if (!result) {
    return [];
  }
  const premiseIds = new Set([
    ...result.argument.premise_statement_ids,
    ...(result.argument.commitment_statement_ids ?? []),
  ]);
  return corpus.claims.filter((claim) => premiseIds.has(claim.statement_id));
}

export function statementsForArgument(corpus: Corpus, argumentId: string) {
  const argument = findArgument(corpus, argumentId);
  if (!argument) {
    return [];
  }
  const ids = [
    ...argument.premise_statement_ids,
    ...(argument.commitment_statement_ids ?? []),
    argument.conclusion_statement_id,
  ];
  return ids.flatMap((id) => {
    const statement = findStatement(corpus, id);
    return statement ? [statement] : [];
  });
}

export function inferencesForArgument(corpus: Corpus, argumentId: string) {
  const argument = findArgument(corpus, argumentId);
  if (!argument) {
    return [];
  }
  return argument.inference_ids.flatMap((id) => {
    const inference = findInference(corpus, id);
    return inference ? [inference] : [];
  });
}

export function claimListEntries(corpus: Corpus): ClaimListEntry[] {
  return corpus.claims
    .flatMap((claim) => {
      const source = findSource(corpus, claim.source_id);
      if (!source) {
        return [];
      }
      return [
        {
          id: claim.id,
          label: claim.label,
          sourceId: source.id,
          author: source.author,
          work: source.work,
          locator: claim.locator,
          paraphrase: claim.paraphrase,
          status: claim.status,
          hasVerifiedArgument: resultsForClaim(corpus, claim.id).length > 0,
        },
      ];
    })
    .sort(
      (left, right) =>
        left.author.localeCompare(right.author) ||
        left.work.localeCompare(right.work) ||
        left.locator.localeCompare(right.locator),
    );
}

export function alternativeClaims(corpus: Corpus, claim: CorpusClaim) {
  if (!claim.interpretation_group) {
    return [];
  }
  return corpus.claims.filter(
    (candidate) =>
      candidate.interpretation_group === claim.interpretation_group && candidate.id !== claim.id,
  );
}

export function comparatorForResult(result: CorpusResult): ComparatorConfig {
  return JSON.parse(
    readFileSync(path.resolve(corpusDirectory, "..", result.comparator_config), "utf8"),
  );
}

/** Identity of any corpus record: kind from its collection, never from its id. */
export type CorpusRecordRef = { id: string; kind: CorpusKind; label: string; legacy_id?: string };

const collectionKinds: ReadonlyArray<[keyof Corpus, CorpusKind]> = [
  ["sources", "source"],
  ["passages", "passage"],
  ["statements", "statement"],
  ["claims", "claim"],
  ["inferences", "inference"],
  ["arguments", "argument"],
  ["relations", "relation"],
  ["results", "result"],
  ["candidates", "candidate"],
  ["definitions", "definition"],
  ["disambiguations", "disambiguation"],
];
/** Record directories the reader does not load in full, indexed by identity only. */
const identityOnlyKinds: ReadonlyArray<[string, CorpusKind]> = [
  ["attempts", "attempt"],
  ["models", "model"],
  ["configurations", "configuration"],
];
const recordIndexes = new WeakMap<Corpus, Map<string, CorpusRecordRef>>();
const aliasIndexes = new WeakMap<Corpus, Map<string, string>>();

function identityOf(record: RecordIdentity, kind: CorpusKind): CorpusRecordRef {
  return { id: record.id, kind, label: record.label ?? record.id, legacy_id: record.legacy_id };
}

/** Every record by id, with its kind taken from the collection that holds it. */
export function recordIndex(corpus: Corpus | CorpusSnapshot): Map<string, CorpusRecordRef> {
  let index = recordIndexes.get(corpus);
  if (!index) {
    index = new Map();
    for (const [collection, kind] of collectionKinds) {
      for (const record of corpus[collection] as RecordIdentity[]) {
        if (!index.has(record.id)) index.set(record.id, identityOf(record, kind));
      }
      // Historical evidence still resolves by id and alias for direct links.
      if ("supersededResults" in corpus && (kind === "argument" || kind === "result")) {
        for (const result of corpus.supersededResults.values()) {
          const record = kind === "argument" ? result.argument : result;
          if (!index.has(record.id)) index.set(record.id, identityOf(record, kind));
        }
      }
    }
    for (const [directory, kind] of identityOnlyKinds) {
      for (const record of readRecords<RecordIdentity>(path.join(corpusDirectory, directory))) {
        if (typeof record?.id === "string" && !index.has(record.id)) index.set(record.id, identityOf(record, kind));
      }
    }
    recordIndexes.set(corpus, index);
  }
  return index;
}

export function recordRef(corpus: Corpus, id: string) {
  return recordIndex(corpus).get(id);
}

/** Display name of the record with this id: its label, else the id itself. */
export function displayName(corpus: Corpus, id: string) {
  return recordRef(corpus, id)?.label ?? id;
}

/** Secondary identifier text: legacy alias and short uuid, or the id when unknown. */
export function displayId(corpus: Corpus, id: string) {
  const ref = recordRef(corpus, id);
  if (!ref) return id;
  return ref.legacy_id ? `${ref.legacy_id} · ${shortId(ref.id)}` : shortId(ref.id);
}

/** Map from every id and legacy alias to the record id. Legacy aliases are unique per kind;
 * where two kinds share one (an argument and its result), the first collection wins
 * unless `kind` is given. */
export function resolveAlias(corpus: Corpus, token: string, kind?: CorpusKind): string | undefined {
  if (kind) {
    const ref = recordRef(corpus, token);
    if (ref?.kind === kind) return ref.id;
    for (const candidate of recordIndex(corpus).values()) {
      if (candidate.kind === kind && candidate.legacy_id === token) return candidate.id;
    }
    return undefined;
  }
  let aliases = aliasIndexes.get(corpus);
  if (!aliases) {
    aliases = new Map();
    for (const ref of recordIndex(corpus).values()) {
      aliases.set(ref.id, ref.id);
    }
    for (const ref of recordIndex(corpus).values()) {
      if (ref.legacy_id && !aliases.has(ref.legacy_id)) aliases.set(ref.legacy_id, ref.id);
    }
    aliasIndexes.set(corpus, aliases);
  }
  return aliases.get(token);
}

/** The explorer page of a record, when its kind has one. */
export function recordHref(ref: Pick<CorpusRecordRef, "id" | "kind">): string | undefined {
  switch (ref.kind) {
    case "statement": return `/statements/${ref.id}`;
    case "claim": return `/claims/${ref.id}`;
    case "result": return `/results/${ref.id}`;
    case "source": return `/sources/${ref.id}`;
    case "definition": return `/definitions/${ref.id}`;
    case "disambiguation": return `/disambiguations/${ref.id}`;
    case "attempt": return `/attempts/${ref.id}`;
    default: return undefined;
  }
}

let identitySnapshot: Corpus | undefined;
function identityCorpus() {
  // Labels and aliases only: one snapshot per process is enough for display.
  identitySnapshot ??= getCorpus();
  return identitySnapshot;
}

/** Display name (label) of any record id, for server components without a corpus in scope. */
export function nameOf(id: string) {
  return displayName(identityCorpus(), id);
}

/** Secondary identifier text (legacy alias · short uuid) of any record id. */
export function idOf(id: string) {
  return displayId(identityCorpus(), id);
}
