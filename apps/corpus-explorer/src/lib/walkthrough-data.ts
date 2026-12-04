import type { CertifiedBeliefCore } from "./belief-conflicts";
import { findArgument, getCorpus, nameOf } from "./corpus";
import { GOD_EXISTS } from "./current-case";
import { getFrontierReport } from "./site-state";
import { truthJson } from "./truth-cli";
import { bestStanding, statementStanding, topicOf, type ResultStanding, type StatementStanding } from "./walkthrough";
import { getDeckData, type DeckStatement } from "./worldview-deck-data";

/**
 * Build-time projection for the argument walkthrough (#2233). One shared JSON
 * file carries the catalogue and the scenario model; premise screens load
 * their details in buckets, like the deck's cards. Reuses the deck's
 * assumption tree and statement details; standings come from
 * `truth frontier` and `truth orphans --standings`.
 */
export type WalkthroughArgument = {
  id: string;
  label: string;
  /** Recorded meaning, cut for the catalogue. */
  meaning: string;
  conclusion: number;
  premises: number[];
  /** Every result is a transcription: Lean checks it, but it re-presents its premises. */
  transcriptionOnly: boolean;
  /** Best standing among its results (`truth orphans --standings`). */
  standing: StatementStanding;
  /** Result ids with their own standing, for the evidence links. */
  results: Array<[string, ResultStanding]>;
  /** Module area of its first result's Lean solution module. */
  topic: string;
};

export type WalkthroughCore = {
  root: string;
  /** The current research focus (AGENTS.md): God's existence. */
  focus: string;
  ids: string[];
  /** Short display names (paraphrase, cut). */
  names: string[];
  standings: StatementStanding[];
  /** Bucket file for each statement's premise-screen details; -1 when none is shipped. */
  buckets: number[];
  arguments: WalkthroughArgument[];
  certifiedCores: CertifiedBeliefCore[];
};

export const WALKTHROUGH_BUCKET_SIZE = 60;
const NAME_LIMIT = 220;
const MEANING_LIMIT = 360;

type StandingsReport = { root: string; results: Record<string, { argument_id: string; conclusion_statement_id: string; standing: ResultStanding }> };

let cached: { core: WalkthroughCore; details: string[] } | undefined;

function getResultStandings(root: string): StandingsReport {
  const report = truthJson(["orphans", "--standings", "--frontier-root", root]) as StandingsReport;
  if (!report || typeof report !== "object" || typeof report.results !== "object" || report.root !== root) {
    throw new Error("Invalid result standings report");
  }
  return report;
}

function build() {
  if (cached) { return cached; }
  const deck = getDeckData();
  const corpus = getCorpus();
  const report = getFrontierReport(deck.root);
  const standingsReport = getResultStandings(deck.root);
  const established = new Set(report.established_statements);
  const byConclusion = new Map<string, ResultStanding[]>();
  const byArgument = new Map<string, Array<[string, ResultStanding]>>();
  for (const [resultId, entry] of Object.entries(standingsReport.results)) {
    byConclusion.set(entry.conclusion_statement_id, [...(byConclusion.get(entry.conclusion_statement_id) ?? []), entry.standing]);
    byArgument.set(entry.argument_id, [...(byArgument.get(entry.argument_id) ?? []), [resultId, entry.standing]]);
  }
  const reaches = new Set(report.reaching_root_statements);
  // Catalogue: checked routes (a result and ordinary premises) whose conclusion
  // is on a route to the root; superseded arguments are history, not routes.
  const catalogued = Object.values(deck.model.arguments)
    .filter((argument) => argument.resultIds.length > 0 && argument.premises.length > 0 &&
      (reaches.has(argument.conclusion) || argument.conclusion === deck.root) &&
      (byArgument.get(argument.id) ?? []).some(([, standing]) => standing !== "superseded"))
    .sort((a, b) => a.id.localeCompare(b.id));
  // Certified-core members are included so every answer a conflict review can
  // offer to withdraw belongs to the page's mutable profile (as in the deck).
  const ids = [...new Set([...catalogued.flatMap((argument) => [argument.conclusion, ...argument.premises]),
    ...deck.certifiedCores.flatMap((entry) => entry.statementIds)])]
    .filter((id) => deck.model.statements[id]).sort();
  const index = new Map(ids.map((id, position) => [id, position]));
  const withDetails = ids.filter((id) => deck.statements[id]);
  const bucketOf = new Map(withDetails.map((id, position) => [id, Math.floor(position / WALKTHROUGH_BUCKET_SIZE)]));
  const cut = (text: string, limit: number) => text.length > limit ? text.slice(0, limit - 1) + "…" : text;
  const core: WalkthroughCore = {
    root: deck.root,
    focus: GOD_EXISTS,
    ids,
    names: ids.map((id) => cut(deck.statements[id]?.paraphrase ?? deck.model.statements[id]?.paraphrase ?? id, NAME_LIMIT)),
    standings: ids.map((id) => statementStanding(id, established, byConclusion)),
    buckets: ids.map((id) => bucketOf.get(id) ?? -1),
    arguments: catalogued.map((argument) => {
      const results = (byArgument.get(argument.id) ?? []).sort(([a], [b]) => a.localeCompare(b));
      const firstResult = corpus.results.find((result) => result.argument_id === argument.id);
      return {
        id: argument.id,
        label: findArgument(corpus, argument.id)?.label ?? nameOf(argument.id),
        meaning: cut(findArgument(corpus, argument.id)?.meaning ?? argument.meaning, MEANING_LIMIT),
        conclusion: index.get(argument.conclusion)!,
        premises: [...new Set(argument.premises)].map((premise) => index.get(premise)!),
        transcriptionOnly: argument.transcriptionOnly,
        standing: bestStanding(results.map(([, standing]) => standing)),
        results,
        topic: topicOf(firstResult?.solution_module),
      };
    }),
    certifiedCores: deck.certifiedCores,
  };
  const details = withDetails;
  cached = { core, details };
  return cached;
}

export function getWalkthroughCore(): WalkthroughCore {
  return build().core;
}

export function walkthroughBucketCount(): number {
  return Math.ceil(build().details.length / WALKTHROUGH_BUCKET_SIZE);
}

/** Premise-screen details of one bucket (the deck's statement shape). */
export function getWalkthroughBucket(bucket: number): Record<string, DeckStatement> {
  const statements = getDeckData().statements;
  const ids = build().details.slice(bucket * WALKTHROUGH_BUCKET_SIZE, (bucket + 1) * WALKTHROUGH_BUCKET_SIZE);
  return Object.fromEntries(ids.map((id) => [id, statements[id]]));
}
