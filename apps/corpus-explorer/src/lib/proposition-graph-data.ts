import { getCorpus, type Corpus } from "./corpus";
import { getFrontierReport } from "./site-state";
import { buildPropositionGraph, type PropositionGraph } from "./proposition-graph";

/** Build-time proposition graph (statements, arguments, results and the frontier report) for the deck and the answers page. */
export function getPropositionGraph(corpus: Corpus = getCorpus()): PropositionGraph {
  const report = getFrontierReport();
  return buildPropositionGraph({
    statements: corpus.statements,
    claims: corpus.claims.map((claim) => ({
      id: claim.id,
      label: claim.label,
      legacy_id: claim.legacy_id,
      statement_id: claim.statement_id,
      source_id: claim.source_id,
      locator: claim.locator,
      interpretation: claim.interpretation,
      interpretation_of: claim.interpretation_of,
      interpretation_group: claim.interpretation_group,
      passage_id: claim.passage.id,
    })),
    sources: corpus.sources,
    inferences: corpus.inferences,
    arguments: corpus.arguments,
    results: corpus.results,
    relations: corpus.relations,
  }, report);
}
