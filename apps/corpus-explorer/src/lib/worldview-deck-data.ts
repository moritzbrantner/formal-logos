import { buildArgumentForest, buildAssumptionTree, type ForestTreeModel } from "./argument-forest";
import type { CertifiedBeliefCore } from "./belief-conflicts";
import { disambiguationsForDefinition, findDefinition, findStatement, getCorpus, nameOf } from "./corpus";
import { DEFAULT_ROOT_STATEMENT_ID } from "./proposition-graph";
import { getPropositionGraph } from "./proposition-graph-data";
import { getDossiers } from "./premise-dossier";
import { getVerifiedConfigurations } from "./verified-configurations";
import { certifiedCores } from "@/app/atlas/atlas-model";
import { deckPool, isLogicPrinciple, visitorReadability } from "./worldview-deck";

/** A linked sense, quoted from its definition record; never paraphrased here. */
export type DeckTerm = {
  definitionId: string;
  term: string;
  /** Sense labels of this definition in the disambiguations that list it. */
  senseLabels: string[];
  definition: string;
};

export type DeckStatement = {
  id: string;
  label: string;
  paraphrase: string;
  statusLabel: string;
  terms: DeckTerm[];
  /** Recorded arguments concluding it (support options), with whether a Lean result checks them. */
  support: Array<{ argumentId: string; label: string; premiseCount: number; checked: boolean }>;
  totalSupport: number;
  /** Recorded rival or objection relations; research links, not entailments. */
  rivals: Array<{ id: string; predicate: string; paraphrase: string }>;
  totalRivals: number;
  /** Applicable checked routes that use it as a premise, not counting transcriptions. */
  usedBy: number;
  /** A premise dossier page exists for it. */
  hasDossier: boolean;
  leanDeclaration?: string;
};

/**
 * Compact client payload: statements by index, applicable arguments only
 * (a Lean result and ordinary premises), the deck pool and display names.
 * Card details ship separately as static JSON buckets (`/deck-data/`).
 */
export type DeckCore = {
  root: string;
  ids: string[];
  /** [argument id, conclusion index, premise indices, transcription only]. */
  args: Array<[string, number, number[], boolean]>;
  pool: number[];
  deferred: number[];
  /** Short display names (paraphrase, cut) for pool and consequence statements. */
  names: Record<string, string>;
  /** Bucket file number for each pool statement. */
  bucket: Record<string, number>;
  certifiedCores: CertifiedBeliefCore[];
  hasCertifiedEvidence: boolean;
};

export type DeckData = {
  root: string;
  model: ForestTreeModel;
  pool: string[];
  /** Pool cards ranked last within their tier: logic principles (#2220.Q8). */
  deferred: string[];
  statements: Record<string, DeckStatement>;
  certifiedCores: CertifiedBeliefCore[];
  hasCertifiedEvidence: boolean;
};

export const DECK_BUCKET_SIZE = 40;
const NAME_LIMIT = 220;
const SUPPORT_LIMIT = 4;
const RIVAL_LIMIT = 4;
const RIVAL_TEXT_LIMIT = 200;

const DEFINITION_LIMIT = 280;

let cached: DeckData | undefined;

/** Build-time projection for the deck; reuses the assumption tree and canonical records. */
export function getDeckData(): DeckData {
  if (cached) { return cached; }
  const graph = getPropositionGraph();
  const corpus = getCorpus();
  const model = buildAssumptionTree(graph);
  const forest = buildArgumentForest(graph, [], { exhaustive: true });
  const root = DEFAULT_ROOT_STATEMENT_ID;
  const reaches = new Set(graph.statements.filter((statement) => statement.reachesRoot).map((statement) => statement.id));
  // Readable premises only (#2220.Q7); held-back ones wait for visitor summaries (#2328).
  const pool = deckPool(model, reaches, root).filter((id) => {
    const record = findStatement(corpus, id);
    return Boolean(record) && visitorReadability(record!.paraphrase).readable;
  });
  const deferred = pool.filter((id) => isLogicPrinciple(findStatement(corpus, id)?.lean_declaration));

  const usedBy = new Map<string, number>();
  const concluding = new Map<string, string[]>();
  for (const argument of Object.values(model.arguments)) {
    concluding.set(argument.conclusion, [...(concluding.get(argument.conclusion) ?? []), argument.id]);
    if (!argument.resultIds.length || !argument.premises.length || argument.transcriptionOnly) { continue; }
    for (const premise of new Set(argument.premises)) { usedBy.set(premise, (usedBy.get(premise) ?? 0) + 1); }
  }
  // Cards, and every statement that can be shown as a consequence.
  const shown = new Set(pool);
  for (const argument of Object.values(model.arguments)) {
    if (argument.resultIds.length && argument.premises.length) { shown.add(argument.conclusion); }
  }
  const dossierIds = new Set(Object.keys(getDossiers()));
  const statements: Record<string, DeckStatement> = {};
  for (const id of [...shown].sort()) {
    const record = findStatement(corpus, id);
    const tree = model.statements[id];
    if (!record || !tree) { continue; }
    const terms = (record.definition_ids ?? []).flatMap((definitionId) => {
      const definition = findDefinition(corpus, definitionId);
      if (!definition) { return []; }
      const senseLabels = disambiguationsForDefinition(corpus, definitionId).flatMap((entry) =>
        (entry.senses ?? []).filter((sense) => sense.definition_id === definitionId).map((sense) => sense.label));
      const text = definition.definition.length > DEFINITION_LIMIT
        ? definition.definition.slice(0, DEFINITION_LIMIT - 1) + "…" : definition.definition;
      return [{ definitionId, term: definition.term, senseLabels, definition: text }];
    });
    const supportIds = concluding.get(id) ?? [];
    const support = supportIds.map((argumentId) => {
      const argument = model.arguments[argumentId];
      return { argumentId, label: nameOf(argumentId), premiseCount: argument.premises.length,
        checked: argument.resultIds.length > 0 };
    }).sort((a, b) => Number(b.checked) - Number(a.checked) || a.premiseCount - b.premiseCount || a.argumentId.localeCompare(b.argumentId));
    const full = forest.statements[id];
    statements[id] = {
      id,
      label: record.label ?? id,
      paraphrase: record.paraphrase,
      statusLabel: tree.statusLabel,
      terms,
      support: support.slice(0, SUPPORT_LIMIT),
      totalSupport: support.length,
      rivals: (full?.rivals ?? []).slice(0, RIVAL_LIMIT).map((rival) => ({ ...rival,
        paraphrase: rival.paraphrase.length > RIVAL_TEXT_LIMIT ? rival.paraphrase.slice(0, RIVAL_TEXT_LIMIT - 1) + "…" : rival.paraphrase })),
      totalRivals: full?.totalRivals ?? 0,
      usedBy: usedBy.get(id) ?? 0,
      hasDossier: dossierIds.has(id),
      leanDeclaration: record.lean_declaration,
    };
  }

  const verified = getVerifiedConfigurations();
  const cores = (verified?.cases ?? []).flatMap((configuration) => certifiedCores(configuration).map((core) => ({
    key: configuration.id + "::" + core.key,
    caseId: configuration.id,
    caseLabel: nameOf(configuration.id),
    resultLabels: Object.fromEntries(core.result_ids.map((resultId) => [resultId, nameOf(resultId)])),
    profile: `Profile ${configuration.semantics.id} · Logic ${configuration.semantics.logic} · Frame ${configuration.semantics.frame} · Domain ${configuration.semantics.domain} · Identity ${configuration.semantics.identity} · Vocabulary ${configuration.semantics.vocabulary}`,
    statementIds: core.statement_ids,
    resultIds: core.result_ids,
  })));
  cached = { root, model, pool, deferred, statements, certifiedCores: cores, hasCertifiedEvidence: Boolean(verified) };
  return cached;
}

/** The page payload; everything a card needs beyond its name is fetched per bucket. */
export function getDeckCore(): DeckCore {
  const data = getDeckData();
  const applicable = Object.values(data.model.arguments)
    .filter((argument) => argument.resultIds.length > 0 && argument.premises.length > 0)
    .sort((a, b) => a.id.localeCompare(b.id));
  const ids = [...new Set([...data.pool, ...applicable.flatMap((argument) => [argument.conclusion, ...argument.premises]),
    ...data.certifiedCores.flatMap((core) => core.statementIds)])].sort();
  const index = new Map(ids.map((id, position) => [id, position]));
  const names: Record<string, string> = {};
  for (const id of ids) {
    const text = data.statements[id]?.paraphrase;
    if (text) { names[id] = text.length > NAME_LIMIT ? text.slice(0, NAME_LIMIT - 1) + "…" : text; }
  }
  return {
    root: data.root,
    ids,
    args: applicable.map((argument) => [argument.id, index.get(argument.conclusion)!,
      argument.premises.map((premise) => index.get(premise)!), argument.transcriptionOnly]),
    pool: data.pool.map((id) => index.get(id)!),
    deferred: data.deferred.map((id) => index.get(id)!),
    names,
    bucket: Object.fromEntries(data.pool.map((id, position) => [id, Math.floor(position / DECK_BUCKET_SIZE)])),
    certifiedCores: data.certifiedCores,
    hasCertifiedEvidence: data.hasCertifiedEvidence,
  };
}

/** Card details of one bucket of the pool. */
export function getDeckBucket(bucket: number): Record<string, DeckStatement> {
  const data = getDeckData();
  const ids = data.pool.slice(bucket * DECK_BUCKET_SIZE, (bucket + 1) * DECK_BUCKET_SIZE);
  return Object.fromEntries(ids.flatMap((id) => data.statements[id] ? [[id, data.statements[id]]] : []));
}

export function deckBucketCount(): number {
  return Math.ceil(getDeckData().pool.length / DECK_BUCKET_SIZE);
}
